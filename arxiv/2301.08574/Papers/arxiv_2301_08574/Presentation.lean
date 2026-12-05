module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.RingQuot
public import Papers.arxiv_2301_08574.FreeAlgebraGrading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Tactic
import TauCeti.Algebra.RingQuot

/-!
# Defining Presentation and Gradings of `U_q(gl_{M|N})`

This module formalizes Section 3 of A. V. Razumov, *"On Poincaré-Birkhoff-Witt basis of quantum
general linear superalgebra"* (`arXiv:2301.08574v1`): the `q`-supercommutator `⟦X, Y⟧`, the
defining relations `(\ref{glra})`–`(\ref{glsre})`, the quotient algebra `UqGlMN ħ M N`, its
`Q`-grading and `ZMod 2`-supergrading, universal property (`lift`/`hom_ext`/`induction`), and the
Serre relation equivalences `(\ref{glsra})`–`(\ref{glsrcp})` ↔ `(\ref{imjgo})`–`(\ref{esep})`.

## Main declarations

- `cartanCoroot`: Cartan combination `d_i K_i - d_{i+1} K_{i+1}` for `i : Fin (M + N - 1)`.
- `qSupercommCoeff`, `qSupercommAt`: the `q`-supercommutator `⟦X, Y⟧` at `Q`-degrees `α, β`.
- `UqRel`, `UqGlMN`: defining relation inductive and quotient algebra `U_q(gl_{M|N})`.
- `eGen`, `fGen`, `kGen`, `lift`, `hom_ext`, `induction`: generators and universal property.
- `uqQGrade`, `uqSuperGrade`: induced `Q`-grading and `ZMod 2`-supergrading on `U_q(gl_{M|N})`.
- `serre_imjgo_iff`, `serre_eesm_e_iff`, `serre_esep_e_iff`: Serre relation equivalences.

## Source correspondence

- `arXiv.tex`, Section 3 (`\label{s:3}`, lines 160–231).

## Formalization Notes

- None in this module (see Section 3 line 186 print typo `X Y` for `Y X` in the final display).
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Cartan coroots and the `q`-supercommutator -/

/-- Cartan combination `h_i = d_i K_i - d_{i+1} K_{i+1}` in `k`. -/
noncomputable def cartanCoroot (M N : ℕ) (i : Fin (M + N - 1)) : Cartan M N :=
  (dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) : ℂ) • cartanUnit M N ⟨i.val, by omega⟩ -
    (dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) : ℂ) • cartanUnit M N ⟨i.val + 1, by omega⟩

theorem cartanCoroot_def (M N : ℕ) (i : Fin (M + N - 1)) :
    cartanCoroot M N i =
      (dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) : ℂ) • cartanUnit M N ⟨i.val, by omega⟩ -
        (dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) : ℂ) •
          cartanUnit M N ⟨i.val + 1, by omega⟩ := rfl

/-- Pairing any weight `β ∈ k^*` with `cartanCoroot M N i` equals `(β | α_i)`. -/
theorem apply_cartanCoroot (M N : ℕ) (β : Module.Dual ℂ (Cartan M N))
    (i : Fin (M + N - 1)) :
    β (cartanCoroot M N i) = bilinForm M N β (simpleRoot M N i) := by
  rw [cartanCoroot_def, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    bilinForm_apply]
  have hid : ∀ r : Fin (M + N),
      simpleRoot M N i (cartanUnit M N r) =
        (if r.val = i.val then 1 else 0) - (if r.val = i.val + 1 then 1 else 0) := by
    intro r
    rw [simpleRoot_apply, coe_cartanUnit, matUnit_apply, matUnit_apply]
    simp only [and_self, Fin.ext_iff]
  simp_rw [hid, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ r : Fin (M + N),
      if r.val = i.val then (dIdx M r : ℂ) * β (cartanUnit M N r) else 0) =
      (dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) : ℂ) *
        β (cartanUnit M N ⟨i.val, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp
    · intro r _ hr
      have hne : r.val ≠ i.val := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ r : Fin (M + N),
      if r.val = i.val + 1 then (dIdx M r : ℂ) * β (cartanUnit M N r) else 0) =
      (dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) : ℂ) *
        β (cartanUnit M N ⟨i.val + 1, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
    · simp
    · intro r _ hr
      have hne : r.val ≠ i.val + 1 := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum1 : (∑ r : Fin (M + N), (dIdx M r : ℂ) * β (cartanUnit M N r) *
      (if r.val = i.val then (1 : ℂ) else 0)) =
      ∑ r : Fin (M + N),
        if r.val = i.val then (dIdx M r : ℂ) * β (cartanUnit M N r) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  have hsum2 : (∑ r : Fin (M + N), (dIdx M r : ℂ) * β (cartanUnit M N r) *
      (if r.val = i.val + 1 then (1 : ℂ) else 0)) =
      ∑ r : Fin (M + N),
        if r.val = i.val + 1 then (dIdx M r : ℂ) * β (cartanUnit M N r) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  rw [hsum1, hsum2, h1, h2]

@[simp] theorem rootToWeight_cartanCoroot (M N : ℕ) (α : RootLattice M N)
    (i : Fin (M + N - 1)) :
    rootToWeight M N α (cartanCoroot M N i) =
      (rootBilin M N α (simpleLatticeRoot i) : ℂ) := by
  rw [apply_cartanCoroot, ← rootToWeight_simple, bilinForm_rootToWeight]

/-- Decidable instance for the strict partial order `rootLt` on the root lattice `Q`. -/
scoped instance instDecidableRootLt (M N : ℕ) (α β : RootLattice M N) :
    Decidable (rootLt M N α β) :=
  decidable_of_iff (α ≠ β ∧ ∀ k : Fin (M + N - 1), α k ≤ β k)
    (Eq.to_iff (rootLt_def M N α β)).symm

/-- Scalar coefficient in the `q`-supercommutator `⟦X, Y⟧ = X * Y - coeff • (Y * X)`. -/
noncomputable def qSupercommCoeff (ħ : ℂ) (M N : ℕ) (α β : RootLattice M N) : ℂ :=
  ((Superalgebra.koszulSign (rootParity M N α) (rootParity M N β) : ℤ) : ℂ) *
    if rootLt M N 0 α ∧ rootLt M N 0 β then qPow ħ (-(rootBilin M N α β : ℂ))
    else if rootLt M N α 0 ∧ rootLt M N β 0 then qPow ħ (rootBilin M N α β : ℂ)
    else 1

theorem qSupercommCoeff_def (ħ : ℂ) (M N : ℕ) (α β : RootLattice M N) :
    qSupercommCoeff ħ M N α β =
      ((Superalgebra.koszulSign (rootParity M N α) (rootParity M N β) : ℤ) : ℂ) *
        if rootLt M N 0 α ∧ rootLt M N 0 β then qPow ħ (-(rootBilin M N α β : ℂ))
        else if rootLt M N α 0 ∧ rootLt M N β 0 then qPow ħ (rootBilin M N α β : ℂ)
        else 1 := rfl

theorem qSupercommCoeff_pos_pos (ħ : ℂ) {M N : ℕ} {α β : RootLattice M N}
    (hα : rootLt M N 0 α) (hβ : rootLt M N 0 β) :
    qSupercommCoeff ħ M N α β =
      ((Superalgebra.koszulSign (rootParity M N α) (rootParity M N β) : ℤ) : ℂ) *
        qPow ħ (-(rootBilin M N α β : ℂ)) := by
  simp [qSupercommCoeff_def, hα, hβ]

theorem qSupercommCoeff_neg_neg (ħ : ℂ) {M N : ℕ} {α β : RootLattice M N}
    (hα : rootLt M N α 0) (hβ : rootLt M N β 0) :
    qSupercommCoeff ħ M N α β =
      ((Superalgebra.koszulSign (rootParity M N α) (rootParity M N β) : ℤ) : ℂ) *
        qPow ħ (rootBilin M N α β : ℂ) := by
  have hn : ¬ (rootLt M N 0 α ∧ rootLt M N 0 β) := fun ⟨h, _⟩ ↦ rootLt_pos_neg_false h hα
  simp [qSupercommCoeff_def, hn, hα, hβ]

theorem qSupercommCoeff_pos_neg (ħ : ℂ) {M N : ℕ} {α β : RootLattice M N}
    (hα : rootLt M N 0 α) (hβ : rootLt M N β 0) :
    qSupercommCoeff ħ M N α β =
      ((Superalgebra.koszulSign (rootParity M N α) (rootParity M N β) : ℤ) : ℂ) := by
  have hn1 : ¬ (rootLt M N 0 α ∧ rootLt M N 0 β) := fun ⟨_, h⟩ ↦ rootLt_pos_neg_false h hβ
  have hn2 : ¬ (rootLt M N α 0 ∧ rootLt M N β 0) := fun ⟨h, _⟩ ↦ rootLt_pos_neg_false hα h
  simp [qSupercommCoeff_def, hn1, hn2]

theorem qSupercommCoeff_neg_pos (ħ : ℂ) {M N : ℕ} {α β : RootLattice M N}
    (hα : rootLt M N α 0) (hβ : rootLt M N 0 β) :
    qSupercommCoeff ħ M N α β =
      ((Superalgebra.koszulSign (rootParity M N α) (rootParity M N β) : ℤ) : ℂ) := by
  have hn1 : ¬ (rootLt M N 0 α ∧ rootLt M N 0 β) := fun ⟨h, _⟩ ↦ rootLt_pos_neg_false h hα
  have hn2 : ¬ (rootLt M N α 0 ∧ rootLt M N β 0) := fun ⟨_, h⟩ ↦ rootLt_pos_neg_false hβ h
  simp [qSupercommCoeff_def, hn1, hn2]

/-- The `q`-supercommutator `⟦x, y⟧` at root degrees `α, β : RootLattice M N`. -/
noncomputable def qSupercommAt (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (x y : A) : A :=
  x * y - qSupercommCoeff ħ M N α β • (y * x)

theorem qSupercommAt_def (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (x y : A) :
    qSupercommAt ħ M N α β x y = x * y - qSupercommCoeff ħ M N α β • (y * x) := rfl

@[simp] theorem map_qSupercommAt (ħ : ℂ) (M N : ℕ) {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (α β : RootLattice M N) (x y : A) :
    φ (qSupercommAt ħ M N α β x y) = qSupercommAt ħ M N α β (φ x) (φ y) := by
  simp [qSupercommAt_def]

theorem qSupercommAt_add_left (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (x₁ x₂ y : A) :
    qSupercommAt ħ M N α β (x₁ + x₂) y =
      qSupercommAt ħ M N α β x₁ y + qSupercommAt ħ M N α β x₂ y := by
  simp only [qSupercommAt_def, add_mul, mul_add, smul_add]
  abel

theorem qSupercommAt_add_right (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (x y₁ y₂ : A) :
    qSupercommAt ħ M N α β x (y₁ + y₂) =
      qSupercommAt ħ M N α β x y₁ + qSupercommAt ħ M N α β x y₂ := by
  simp only [qSupercommAt_def, mul_add, add_mul, smul_add]
  abel

theorem qSupercommAt_sub_left (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (x₁ x₂ y : A) :
    qSupercommAt ħ M N α β (x₁ - x₂) y =
      qSupercommAt ħ M N α β x₁ y - qSupercommAt ħ M N α β x₂ y := by
  simp only [qSupercommAt_def, sub_mul, mul_sub, smul_sub]
  abel

theorem qSupercommAt_sub_right (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (x y₁ y₂ : A) :
    qSupercommAt ħ M N α β x (y₁ - y₂) =
      qSupercommAt ħ M N α β x y₁ - qSupercommAt ħ M N α β x y₂ := by
  simp only [qSupercommAt_def, mul_sub, sub_mul, smul_sub]
  abel

theorem qSupercommAt_smul_left (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (c : ℂ) (x y : A) :
    qSupercommAt ħ M N α β (c • x) y = c • qSupercommAt ħ M N α β x y := by
  simp only [qSupercommAt_def, smul_mul_assoc, mul_smul_comm, smul_comm c, smul_sub]

theorem qSupercommAt_smul_right (ħ : ℂ) (M N : ℕ) {A : Type*} [Ring A] [Algebra ℂ A]
    (α β : RootLattice M N) (c : ℂ) (x y : A) :
    qSupercommAt ħ M N α β x (c • y) = c • qSupercommAt ħ M N α β x y := by
  simp only [qSupercommAt_def, mul_smul_comm, smul_mul_assoc, smul_comm c, smul_sub]

theorem qSupercommAt_mem_freeQGrade {ħ : ℂ} {M N : ℕ} {α β : RootLattice M N}
    {x y : FreeAlgebra ℂ (UqGen M N)}
    (hx : x ∈ freeQGrade M N α) (hy : y ∈ freeQGrade M N β) :
    qSupercommAt ħ M N α β x y ∈ freeQGrade M N (α + β) := by
  rw [qSupercommAt_def]
  have h1 : x * y ∈ freeQGrade M N (α + β) := SetLike.mul_mem_graded hx hy
  have h2 : y * x ∈ freeQGrade M N (α + β) := by
    rw [add_comm]
    exact SetLike.mul_mem_graded hy hx
  exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)

/-! ### Defining relations and quotient algebra `U_q(gl_{M|N})` -/

/-- Defining relations `(\ref{glra})`–`(\ref{glsre})` of `U_q(gl_{M|N})` on the free algebra. -/
inductive UqRel (ħ : ℂ) (M N : ℕ) :
    FreeAlgebra ℂ (UqGen M N) → FreeAlgebra ℂ (UqGen M N) → Prop
  | cartan_zero :
      UqRel ħ M N (FreeAlgebra.ι ℂ (UqGen.k (0 : Cartan M N))) 1
  | cartan_add (X₁ X₂ : Cartan M N) :
      UqRel ħ M N
        (FreeAlgebra.ι ℂ (UqGen.k X₁) * FreeAlgebra.ι ℂ (UqGen.k X₂))
        (FreeAlgebra.ι ℂ (UqGen.k (X₁ + X₂)))
  | cartan_e (X : Cartan M N) (i : Fin (M + N - 1)) :
      UqRel ħ M N
        (FreeAlgebra.ι ℂ (UqGen.k X) * FreeAlgebra.ι ℂ (UqGen.e i) *
          FreeAlgebra.ι ℂ (UqGen.k (-X)))
        (qPow ħ (simpleRoot M N i X) • FreeAlgebra.ι ℂ (UqGen.e i))
  | cartan_f (X : Cartan M N) (i : Fin (M + N - 1)) :
      UqRel ħ M N
        (FreeAlgebra.ι ℂ (UqGen.k X) * FreeAlgebra.ι ℂ (UqGen.f i) *
          FreeAlgebra.ι ℂ (UqGen.k (-X)))
        (qPow ħ (-simpleRoot M N i X) • FreeAlgebra.ι ℂ (UqGen.f i))
  | ef_comm (i j : Fin (M + N - 1)) :
      UqRel ħ M N
        (qSupercommAt ħ M N (simpleLatticeRoot i) (-simpleLatticeRoot j)
          (FreeAlgebra.ι ℂ (UqGen.e i)) (FreeAlgebra.ι ℂ (UqGen.f j)))
        (if i = j then
          (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) -
            (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹)⁻¹ •
            (FreeAlgebra.ι ℂ (UqGen.k (cartanCoroot M N i)) -
              FreeAlgebra.ι ℂ (UqGen.k (-cartanCoroot M N i)))
        else 0)
  | serre_orth_e (i j : Fin (M + N - 1))
      (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0) :
      UqRel ħ M N
        (qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot j)
          (FreeAlgebra.ι ℂ (UqGen.e i)) (FreeAlgebra.ι ℂ (UqGen.e j)))
        0
  | serre_orth_f (i j : Fin (M + N - 1))
      (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0) :
      UqRel ħ M N
        (qSupercommAt ħ M N (-simpleLatticeRoot j) (-simpleLatticeRoot i)
          (FreeAlgebra.ι ℂ (UqGen.f j)) (FreeAlgebra.ι ℂ (UqGen.f i)))
        0
  | serre_cubic_e_left (i : Fin (M + N - 1)) (hi : 0 < i.val)
      (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
      UqRel ħ M N
        (qSupercommAt ħ M N
          (simpleLatticeRoot ⟨i.val - 1, by omega⟩ + simpleLatticeRoot i)
          (simpleLatticeRoot i)
          (qSupercommAt ħ M N (simpleLatticeRoot ⟨i.val - 1, by omega⟩) (simpleLatticeRoot i)
            (FreeAlgebra.ι ℂ (UqGen.e ⟨i.val - 1, by omega⟩)) (FreeAlgebra.ι ℂ (UqGen.e i)))
          (FreeAlgebra.ι ℂ (UqGen.e i)))
        0
  | serre_cubic_f_left (i : Fin (M + N - 1)) (hi : 0 < i.val)
      (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
      UqRel ħ M N
        (qSupercommAt ħ M N (-simpleLatticeRoot i)
          (-simpleLatticeRoot i - simpleLatticeRoot ⟨i.val - 1, by omega⟩)
          (FreeAlgebra.ι ℂ (UqGen.f i))
          (qSupercommAt ħ M N (-simpleLatticeRoot i)
            (-simpleLatticeRoot ⟨i.val - 1, by omega⟩)
            (FreeAlgebra.ι ℂ (UqGen.f i)) (FreeAlgebra.ι ℂ (UqGen.f ⟨i.val - 1, by omega⟩))))
        0
  | serre_cubic_e_right (i : Fin (M + N - 1)) (hi : i.val + 1 < M + N - 1)
      (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
      UqRel ħ M N
        (qSupercommAt ħ M N (simpleLatticeRoot i)
          (simpleLatticeRoot i + simpleLatticeRoot ⟨i.val + 1, hi⟩)
          (FreeAlgebra.ι ℂ (UqGen.e i))
          (qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot ⟨i.val + 1, hi⟩)
            (FreeAlgebra.ι ℂ (UqGen.e i)) (FreeAlgebra.ι ℂ (UqGen.e ⟨i.val + 1, hi⟩))))
        0
  | serre_cubic_f_right (i : Fin (M + N - 1)) (hi : i.val + 1 < M + N - 1)
      (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
      UqRel ħ M N
        (qSupercommAt ħ M N
          (-simpleLatticeRoot ⟨i.val + 1, hi⟩ - simpleLatticeRoot i)
          (-simpleLatticeRoot i)
          (qSupercommAt ħ M N (-simpleLatticeRoot ⟨i.val + 1, hi⟩) (-simpleLatticeRoot i)
            (FreeAlgebra.ι ℂ (UqGen.f ⟨i.val + 1, hi⟩)) (FreeAlgebra.ι ℂ (UqGen.f i)))
          (FreeAlgebra.ι ℂ (UqGen.f i)))
        0
  | serre_quartic_e (hM : 2 ≤ M) (hN : 2 ≤ N) :
      UqRel ħ M N
        (qSupercommAt ħ M N
          (simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩ +
            simpleLatticeRoot ⟨M, by omega⟩)
          (simpleLatticeRoot ⟨M - 1, by omega⟩)
          (qSupercommAt ħ M N
            (simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩)
            (simpleLatticeRoot ⟨M, by omega⟩)
            (qSupercommAt ħ M N
              (simpleLatticeRoot ⟨M - 2, by omega⟩) (simpleLatticeRoot ⟨M - 1, by omega⟩)
              (FreeAlgebra.ι ℂ (UqGen.e ⟨M - 2, by omega⟩))
              (FreeAlgebra.ι ℂ (UqGen.e ⟨M - 1, by omega⟩)))
            (FreeAlgebra.ι ℂ (UqGen.e ⟨M, by omega⟩)))
          (FreeAlgebra.ι ℂ (UqGen.e ⟨M - 1, by omega⟩)))
        0
  | serre_quartic_f (hM : 2 ≤ M) (hN : 2 ≤ N) :
      UqRel ħ M N
        (qSupercommAt ħ M N (-simpleLatticeRoot ⟨M - 1, by omega⟩)
          (-simpleLatticeRoot ⟨M, by omega⟩ - simpleLatticeRoot ⟨M - 1, by omega⟩ -
            simpleLatticeRoot ⟨M - 2, by omega⟩)
          (FreeAlgebra.ι ℂ (UqGen.f ⟨M - 1, by omega⟩))
          (qSupercommAt ħ M N (-simpleLatticeRoot ⟨M, by omega⟩)
            (-simpleLatticeRoot ⟨M - 1, by omega⟩ - simpleLatticeRoot ⟨M - 2, by omega⟩)
            (FreeAlgebra.ι ℂ (UqGen.f ⟨M, by omega⟩))
            (qSupercommAt ħ M N
              (-simpleLatticeRoot ⟨M - 1, by omega⟩) (-simpleLatticeRoot ⟨M - 2, by omega⟩)
              (FreeAlgebra.ι ℂ (UqGen.f ⟨M - 1, by omega⟩))
              (FreeAlgebra.ι ℂ (UqGen.f ⟨M - 2, by omega⟩)))))
        0

/-- The quantum general linear superalgebra `U_q(gl_{M|N})` as a `RingQuot` over `ℂ`. -/
abbrev UqGlMN (ħ : ℂ) (M N : ℕ) : Type := RingQuot (UqRel ħ M N)

/-- Canonical `Q`-grading on `U_q(gl_{M|N})` descended from `FreeAlgebra ℂ (UqGen M N)`. -/
noncomputable def uqQGrade (ħ : ℂ) (M N : ℕ) (α : RootLattice M N) :
    Submodule ℂ (UqGlMN ħ M N) :=
  (freeQGrade M N α).map (RingQuot.mkAlgHom ℂ (UqRel ħ M N)).toLinearMap

theorem uqQGrade_def (ħ : ℂ) (M N : ℕ) (α : RootLattice M N) :
    uqQGrade ħ M N α =
      (freeQGrade M N α).map (RingQuot.mkAlgHom ℂ (UqRel ħ M N)).toLinearMap := rfl

theorem isHomogeneous_ker_uqRel (ħ : ℂ) (M N : ℕ) :
    (RingHom.ker (RingQuot.mkAlgHom ℂ (UqRel ħ M N))).IsHomogeneous (freeQGrade M N) := by
  refine RingQuot.isHomogeneous_ker_mkAlgHom (freeQGrade M N) (UqRel ħ M N) fun a b hab ↦ ?_
  cases hab with
  | cartan_zero =>
    exact ⟨0, Submodule.sub_mem _ (ι_mem_freeQGrade _) (SetLike.one_mem_graded _)⟩
  | cartan_add X₁ X₂ =>
    refine ⟨0, Submodule.sub_mem _ ?_ (ι_mem_freeQGrade _)⟩
    simpa only [uqGenDeg_k, add_zero] using
      SetLike.mul_mem_graded (ι_mem_freeQGrade (UqGen.k X₁)) (ι_mem_freeQGrade (UqGen.k X₂))
  | cartan_e X i =>
    refine ⟨simpleLatticeRoot i, Submodule.sub_mem _ ?_
      (Submodule.smul_mem _ _ (ι_mem_freeQGrade _))⟩
    simpa only [uqGenDeg_k, uqGenDeg_e, zero_add, add_zero] using
      SetLike.mul_mem_graded
        (SetLike.mul_mem_graded (ι_mem_freeQGrade (UqGen.k X)) (ι_mem_freeQGrade (UqGen.e i)))
        (ι_mem_freeQGrade (UqGen.k (-X)))
  | cartan_f X i =>
    refine ⟨-simpleLatticeRoot i, Submodule.sub_mem _ ?_
      (Submodule.smul_mem _ _ (ι_mem_freeQGrade _))⟩
    simpa only [uqGenDeg_k, uqGenDeg_f, zero_add, add_zero] using
      SetLike.mul_mem_graded
        (SetLike.mul_mem_graded (ι_mem_freeQGrade (UqGen.k X)) (ι_mem_freeQGrade (UqGen.f i)))
        (ι_mem_freeQGrade (UqGen.k (-X)))
  | ef_comm i j =>
    by_cases hij : i = j
    · subst hij
      refine ⟨0, ?_⟩
      simp only [↓reduceIte]
      have hL : qSupercommAt ħ M N (simpleLatticeRoot i) (-simpleLatticeRoot i)
          (FreeAlgebra.ι ℂ (UqGen.e i)) (FreeAlgebra.ι ℂ (UqGen.f i)) ∈ freeQGrade M N 0 := by
        simpa only [uqGenDeg_e, uqGenDeg_f, add_neg_cancel] using
          qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e i)) (ι_mem_freeQGrade (UqGen.f i))
      have hR : (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) -
          (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹)⁻¹ •
          (FreeAlgebra.ι ℂ (UqGen.k (cartanCoroot M N i)) -
            FreeAlgebra.ι ℂ (UqGen.k (-cartanCoroot M N i))) ∈ freeQGrade M N 0 :=
        Submodule.smul_mem _ _ (Submodule.sub_mem _ (ι_mem_freeQGrade _) (ι_mem_freeQGrade _))
      exact Submodule.sub_mem _ hL hR
    · refine ⟨simpleLatticeRoot i + (-simpleLatticeRoot j), ?_⟩
      simp only [hij, ↓reduceIte, sub_zero]
      exact qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e i))
        (ι_mem_freeQGrade (UqGen.f j))
  | serre_orth_e i j _ =>
    refine ⟨simpleLatticeRoot i + simpleLatticeRoot j, ?_⟩
    rw [sub_zero]
    exact qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e i)) (ι_mem_freeQGrade (UqGen.e j))
  | serre_orth_f i j _ =>
    refine ⟨-simpleLatticeRoot j + -simpleLatticeRoot i, ?_⟩
    rw [sub_zero]
    exact qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.f j)) (ι_mem_freeQGrade (UqGen.f i))
  | serre_cubic_e_left i hi _ =>
    refine ⟨(simpleLatticeRoot ⟨i.val - 1, by omega⟩ + simpleLatticeRoot i) +
      simpleLatticeRoot i, ?_⟩
    rw [sub_zero]
    exact qSupercommAt_mem_freeQGrade
      (qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e ⟨i.val - 1, by omega⟩))
        (ι_mem_freeQGrade (UqGen.e i)))
      (ι_mem_freeQGrade (UqGen.e i))
  | serre_cubic_f_left i hi _ =>
    refine ⟨(-simpleLatticeRoot i) +
      (-simpleLatticeRoot i - simpleLatticeRoot ⟨i.val - 1, by omega⟩), ?_⟩
    rw [sub_zero]
    have h1' : qSupercommAt ħ M N (-simpleLatticeRoot i)
        (-simpleLatticeRoot ⟨i.val - 1, by omega⟩) (FreeAlgebra.ι ℂ (UqGen.f i))
        (FreeAlgebra.ι ℂ (UqGen.f ⟨i.val - 1, by omega⟩)) ∈
        freeQGrade M N (-simpleLatticeRoot i - simpleLatticeRoot ⟨i.val - 1, by omega⟩) := by
      simpa only [uqGenDeg_f, sub_eq_add_neg] using
        qSupercommAt_mem_freeQGrade (ħ := ħ) (ι_mem_freeQGrade (UqGen.f i))
          (ι_mem_freeQGrade (UqGen.f ⟨i.val - 1, by omega⟩))
    exact qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.f i)) h1'
  | serre_cubic_e_right i hi _ =>
    refine ⟨simpleLatticeRoot i +
      (simpleLatticeRoot i + simpleLatticeRoot ⟨i.val + 1, hi⟩), ?_⟩
    rw [sub_zero]
    exact qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e i))
      (qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e i))
        (ι_mem_freeQGrade (UqGen.e ⟨i.val + 1, hi⟩)))
  | serre_cubic_f_right i hi _ =>
    refine ⟨(-simpleLatticeRoot ⟨i.val + 1, hi⟩ - simpleLatticeRoot i) +
      (-simpleLatticeRoot i), ?_⟩
    rw [sub_zero]
    have h1' : qSupercommAt ħ M N (-simpleLatticeRoot ⟨i.val + 1, hi⟩) (-simpleLatticeRoot i)
        (FreeAlgebra.ι ℂ (UqGen.f ⟨i.val + 1, hi⟩)) (FreeAlgebra.ι ℂ (UqGen.f i)) ∈
        freeQGrade M N (-simpleLatticeRoot ⟨i.val + 1, hi⟩ - simpleLatticeRoot i) := by
      simpa only [uqGenDeg_f, sub_eq_add_neg] using
        qSupercommAt_mem_freeQGrade (ħ := ħ) (ι_mem_freeQGrade (UqGen.f ⟨i.val + 1, hi⟩))
          (ι_mem_freeQGrade (UqGen.f i))
    exact qSupercommAt_mem_freeQGrade h1' (ι_mem_freeQGrade (UqGen.f i))
  | serre_quartic_e hM hN =>
    refine ⟨(simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩ +
      simpleLatticeRoot ⟨M, by omega⟩) + simpleLatticeRoot ⟨M - 1, by omega⟩, ?_⟩
    rw [sub_zero]
    exact qSupercommAt_mem_freeQGrade
      (qSupercommAt_mem_freeQGrade
        (qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.e ⟨M - 2, by omega⟩))
          (ι_mem_freeQGrade (UqGen.e ⟨M - 1, by omega⟩)))
        (ι_mem_freeQGrade (UqGen.e ⟨M, by omega⟩)))
      (ι_mem_freeQGrade (UqGen.e ⟨M - 1, by omega⟩))
  | serre_quartic_f hM hN =>
    refine ⟨(-simpleLatticeRoot ⟨M - 1, by omega⟩) +
      (-simpleLatticeRoot ⟨M, by omega⟩ - simpleLatticeRoot ⟨M - 1, by omega⟩ -
        simpleLatticeRoot ⟨M - 2, by omega⟩), ?_⟩
    rw [sub_zero]
    have h1' : qSupercommAt ħ M N (-simpleLatticeRoot ⟨M - 1, by omega⟩)
        (-simpleLatticeRoot ⟨M - 2, by omega⟩)
        (FreeAlgebra.ι ℂ (UqGen.f (M := M) (N := N) ⟨M - 1, by omega⟩))
        (FreeAlgebra.ι ℂ (UqGen.f (M := M) (N := N) ⟨M - 2, by omega⟩)) ∈
        freeQGrade M N
          (-simpleLatticeRoot ⟨M - 1, by omega⟩ - simpleLatticeRoot ⟨M - 2, by omega⟩) := by
      simpa only [uqGenDeg_f, sub_eq_add_neg] using
        qSupercommAt_mem_freeQGrade (ħ := ħ)
          (ι_mem_freeQGrade (UqGen.f (M := M) (N := N) ⟨M - 1, by omega⟩))
          (ι_mem_freeQGrade (UqGen.f (M := M) (N := N) ⟨M - 2, by omega⟩))
    have h2' : qSupercommAt ħ M N (-simpleLatticeRoot ⟨M, by omega⟩)
        (-simpleLatticeRoot ⟨M - 1, by omega⟩ - simpleLatticeRoot ⟨M - 2, by omega⟩)
        (FreeAlgebra.ι ℂ (UqGen.f (M := M) (N := N) ⟨M, by omega⟩))
        (qSupercommAt ħ M N (-simpleLatticeRoot ⟨M - 1, by omega⟩)
          (-simpleLatticeRoot ⟨M - 2, by omega⟩)
          (FreeAlgebra.ι ℂ (UqGen.f (M := M) (N := N) ⟨M - 1, by omega⟩))
          (FreeAlgebra.ι ℂ (UqGen.f (M := M) (N := N) ⟨M - 2, by omega⟩))) ∈
        freeQGrade M N (-simpleLatticeRoot ⟨M, by omega⟩ -
          simpleLatticeRoot ⟨M - 1, by omega⟩ - simpleLatticeRoot ⟨M - 2, by omega⟩) := by
      simpa only [uqGenDeg_f, sub_eq_add_neg, add_assoc] using
        qSupercommAt_mem_freeQGrade (ħ := ħ)
          (ι_mem_freeQGrade (UqGen.f (M := M) (N := N) ⟨M, by omega⟩)) h1'
    exact qSupercommAt_mem_freeQGrade (ι_mem_freeQGrade (UqGen.f ⟨M - 1, by omega⟩)) h2'

/-- Internal direct-sum decomposition of `uqQGrade ħ M N`. -/
noncomputable scoped instance instDecompositionUqQGrade (ħ : ℂ) (M N : ℕ) :
    DirectSum.Decomposition (uqQGrade ħ M N) :=
  (TauCeti.GradedAlgebra.isInternal_map (freeQGrade M N)
    (RingQuot.mkAlgHom ℂ (UqRel ħ M N)) (RingQuot.mkAlgHom_surjective ℂ (UqRel ħ M N))
    (isHomogeneous_ker_uqRel ħ M N)).chooseDecomposition

/-- Internal `Q`-graded algebra structure on `U_q(gl_{M|N})`. -/
noncomputable scoped instance instGradedAlgebraUqQGrade (ħ : ℂ) (M N : ℕ) :
    GradedAlgebra (uqQGrade ħ M N) :=
  { instDecompositionUqQGrade ħ M N with
    one_mem := ⟨1, SetLike.one_mem_graded _, map_one (RingQuot.mkAlgHom ℂ (UqRel ħ M N))⟩
    mul_mem := fun {_ _ _ _} ⟨x, hx, hxq⟩ ⟨y, hy, hyq⟩ ↦
      ⟨x * y, SetLike.mul_mem_graded hx hy, by
        rw [← hxq, ← hyq]
        exact map_mul (RingQuot.mkAlgHom ℂ (UqRel ħ M N)) x y⟩ }

/-- Canonical `ZMod 2`-superalgebra grading on `U_q(gl_{M|N})` via `TauCeti.coarsenGrading`. -/
noncomputable def uqSuperGrade (ħ : ℂ) (M N : ℕ) : ZMod 2 → Submodule ℂ (UqGlMN ħ M N) :=
  TauCeti.coarsenGrading (uqQGrade ħ M N) (rootParity M N)

theorem uqSuperGrade_def (ħ : ℂ) (M N : ℕ) :
    uqSuperGrade ħ M N = TauCeti.coarsenGrading (uqQGrade ħ M N) (rootParity M N) := rfl

/-- Internal `ZMod 2`-graded algebra structure on `U_q(gl_{M|N})`. -/
noncomputable scoped instance instGradedAlgebraUqSuperGrade (ħ : ℂ) (M N : ℕ) :
    GradedAlgebra (uqSuperGrade ħ M N) :=
  inferInstanceAs (GradedAlgebra (TauCeti.coarsenGrading (uqQGrade ħ M N) (rootParity M N)))

/-! ### Generators, universal property, and defining relations in `U_q(gl_{M|N})` -/

/-- Raising generator `E_i` of `U_q(gl_{M|N})`. -/
noncomputable def eGen (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) : UqGlMN ħ M N :=
  RingQuot.mkAlgHom ℂ (UqRel ħ M N) (FreeAlgebra.ι ℂ (UqGen.e i))

/-- Lowering generator `F_i` of `U_q(gl_{M|N})`. -/
noncomputable def fGen (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) : UqGlMN ħ M N :=
  RingQuot.mkAlgHom ℂ (UqRel ħ M N) (FreeAlgebra.ι ℂ (UqGen.f i))

/-- Cartan generator `q^X` of `U_q(gl_{M|N})`. -/
noncomputable def kGen (ħ : ℂ) {M N : ℕ} (X : Cartan M N) : UqGlMN ħ M N :=
  RingQuot.mkAlgHom ℂ (UqRel ħ M N) (FreeAlgebra.ι ℂ (UqGen.k X))

theorem eGen_def (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    eGen ħ i = RingQuot.mkAlgHom ℂ (UqRel ħ M N) (FreeAlgebra.ι ℂ (UqGen.e i)) := rfl

theorem fGen_def (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    fGen ħ i = RingQuot.mkAlgHom ℂ (UqRel ħ M N) (FreeAlgebra.ι ℂ (UqGen.f i)) := rfl

theorem kGen_def (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    kGen ħ X = RingQuot.mkAlgHom ℂ (UqRel ħ M N) (FreeAlgebra.ι ℂ (UqGen.k X)) := rfl

theorem eGen_mem_qGrade (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    eGen ħ i ∈ uqQGrade ħ M N (simpleLatticeRoot i) :=
  ⟨_, ι_mem_freeQGrade (UqGen.e i), rfl⟩

theorem fGen_mem_qGrade (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    fGen ħ i ∈ uqQGrade ħ M N (-simpleLatticeRoot i) :=
  ⟨_, ι_mem_freeQGrade (UqGen.f i), rfl⟩

theorem kGen_mem_qGrade (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    kGen ħ X ∈ uqQGrade ħ M N 0 :=
  ⟨_, ι_mem_freeQGrade (UqGen.k X), rfl⟩

theorem eGen_mem_superGrade (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    eGen ħ i ∈ uqSuperGrade ħ M N (if i.val + 1 = M then 1 else 0) := by
  rw [uqSuperGrade_def, ← rootParity_simple i]
  exact TauCeti.mem_coarsenGrading_of_mem (rootParity M N) (eGen_mem_qGrade ħ i)

theorem fGen_mem_superGrade (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    fGen ħ i ∈ uqSuperGrade ħ M N (if i.val + 1 = M then 1 else 0) := by
  rw [uqSuperGrade_def, ← rootParity_simple i, ← rootParity_neg M N (simpleLatticeRoot i)]
  exact TauCeti.mem_coarsenGrading_of_mem (rootParity M N) (fGen_mem_qGrade ħ i)

theorem kGen_mem_superGrade (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    kGen ħ X ∈ uqSuperGrade ħ M N 0 := by
  rw [uqSuperGrade_def, ← (rootParity M N).map_zero]
  exact TauCeti.mem_coarsenGrading_of_mem (rootParity M N) (kGen_mem_qGrade ħ X)

/-- Universal property of `UqGlMN ħ M N`: lifts generator assignments `(e, f, k)` respecting
`UqRel` to a `ℂ`-algebra homomorphism out of `UqGlMN ħ M N`. -/
noncomputable def lift (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (e : Fin (M + N - 1) → A) (f : Fin (M + N - 1) → A) (k : Cartan M N → A)
    (hrel : ∀ a b, UqRel ħ M N a b →
      FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
        | .e i => e i | .f i => f i | .k X => k X) a =
      FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
        | .e i => e i | .f i => f i | .k X => k X) b) :
    UqGlMN ħ M N →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
      | .e i => e i | .f i => f i | .k X => k X), hrel⟩

@[simp] theorem lift_eGen (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (e : Fin (M + N - 1) → A) (f : Fin (M + N - 1) → A) (k : Cartan M N → A)
    (hrel) (i : Fin (M + N - 1)) :
    lift ħ e f k hrel (eGen ħ i) = e i := by
  simp [lift, eGen, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem lift_fGen (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (e : Fin (M + N - 1) → A) (f : Fin (M + N - 1) → A) (k : Cartan M N → A)
    (hrel) (i : Fin (M + N - 1)) :
    lift ħ e f k hrel (fGen ħ i) = f i := by
  simp [lift, fGen, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem lift_kGen (ħ : ℂ) {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (e : Fin (M + N - 1) → A) (f : Fin (M + N - 1) → A) (k : Cartan M N → A)
    (hrel) (X : Cartan M N) :
    lift ħ e f k hrel (kGen ħ X) = k X := by
  simp [lift, kGen, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- Extensionality for `ℂ`-algebra homomorphisms out of `UqGlMN ħ M N`. -/
@[ext] theorem hom_ext {ħ : ℂ} {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {φ₁ φ₂ : UqGlMN ħ M N →ₐ[ℂ] A}
    (he : ∀ i, φ₁ (eGen ħ i) = φ₂ (eGen ħ i))
    (hf : ∀ i, φ₁ (fGen ħ i) = φ₂ (fGen ħ i))
    (hk : ∀ X, φ₁ (kGen ħ X) = φ₂ (kGen ħ X)) : φ₁ = φ₂ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext g
  cases g with
  | e i => exact he i
  | f i => exact hf i
  | k X => exact hk X

/-- Structural induction on `UqGlMN ħ M N` reducing to algebra operations and generators. -/
theorem uqGlMN_induction {ħ : ℂ} {M N : ℕ} {motive : UqGlMN ħ M N → Prop}
    (h1 : ∀ c : ℂ, motive (algebraMap ℂ (UqGlMN ħ M N) c))
    (he : ∀ i, motive (eGen ħ i))
    (hf : ∀ i, motive (fGen ħ i))
    (hk : ∀ X, motive (kGen ħ X))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (x : UqGlMN ħ M N) : motive x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (UqRel ħ M N) x
  induction y using FreeAlgebra.induction with
  | grade0 r => simpa using h1 r
  | grade1 g =>
    cases g with
    | e i => exact he i
    | f i => exact hf i
    | k X => exact hk X
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

end Papers.arxiv_2301_08574
