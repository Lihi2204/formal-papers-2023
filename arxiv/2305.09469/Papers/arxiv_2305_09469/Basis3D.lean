module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Canonical 3D Clifford Algebra Basis and Multiplication Table (`p + q = 3`)

Defines the canonical 8-element inverse-degree-lexicographic basis `{1, e₁, e₂, e₃, e₁₂, e₁₃,
e₂₃, I}` for `CliffordAlgebra (TauCeti.realCliffordForm p q)` when `p + q = 3`, signature weights
`sigWeight`, centrality/squaring of `volI`, and the full pairwise basis multiplication table.

## Main declarations

* `basisVec`, `e1`, `e2`, `e3`, `e12`, `e13`, `e23`, `volI`: canonical 3D basis elements.
* `sigWeight`, `sigWeight_of_lt`, `sigWeight_of_le`: basis vector signature weights `±1`.
* `commute_volI`, `volI_sq`: centrality and square of the pseudoscalar `I = e₁ e₂ e₃`.

## Source correspondence

Corresponds to Section 2 (`sec:notations`) of A. Acus and A. Dargys, `arXiv:2305.09469`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

section Basis3D

variable {p q : ℕ} (hpq : p + q = 3)

/-- Canonical `k`-th generator `e_{k+1}` (`k : Fin 3`) in `Cl(p, q)` with `p + q = 3`. -/
noncomputable def basisVec (k : Fin 3) : CliffordAlgebra (realCliffordForm p q) :=
  ι (realCliffordForm p q) (Pi.single (Fin.cast hpq.symm k) 1)

/-- First basis vector `e₁` in `Cl(p, q)`. -/
noncomputable def e1 : CliffordAlgebra (realCliffordForm p q) := basisVec hpq 0

/-- Second basis vector `e₂` in `Cl(p, q)`. -/
noncomputable def e2 : CliffordAlgebra (realCliffordForm p q) := basisVec hpq 1

/-- Third basis vector `e₃` in `Cl(p, q)`. -/
noncomputable def e3 : CliffordAlgebra (realCliffordForm p q) := basisVec hpq 2

/-- Basis bivector `e₁₂ = e₁ * e₂`. -/
noncomputable def e12 : CliffordAlgebra (realCliffordForm p q) := e1 hpq * e2 hpq

/-- Basis bivector `e₁₃ = e₁ * e₃`. -/
noncomputable def e13 : CliffordAlgebra (realCliffordForm p q) := e1 hpq * e3 hpq

/-- Basis bivector `e₂₃ = e₂ * e₃`. -/
noncomputable def e23 : CliffordAlgebra (realCliffordForm p q) := e2 hpq * e3 hpq

/-- Pseudoscalar `I = e₁ * e₂ * e₃`. -/
noncomputable def volI : CliffordAlgebra (realCliffordForm p q) :=
  e1 hpq * e2 hpq * e3 hpq

/-- Definitional unfolding of `basisVec`. -/
theorem basisVec_def (k : Fin 3) :
    basisVec hpq k = ι (realCliffordForm p q) (Pi.single (Fin.cast hpq.symm k) 1) := (rfl)

/-- Definitional unfolding of `e1`. -/
theorem e1_def : e1 hpq = basisVec hpq 0 := (rfl)

/-- Definitional unfolding of `e2`. -/
theorem e2_def : e2 hpq = basisVec hpq 1 := (rfl)

/-- Definitional unfolding of `e3`. -/
theorem e3_def : e3 hpq = basisVec hpq 2 := (rfl)

/-- Definitional unfolding of `e12`. -/
theorem e12_def : e12 hpq = e1 hpq * e2 hpq := (rfl)

/-- Definitional unfolding of `e13`. -/
theorem e13_def : e13 hpq = e1 hpq * e3 hpq := (rfl)

/-- Definitional unfolding of `e23`. -/
theorem e23_def : e23 hpq = e2 hpq * e3 hpq := (rfl)

/-- Definitional unfolding of `volI`. -/
theorem volI_def : volI hpq = e1 hpq * e2 hpq * e3 hpq := (rfl)

/-- Signature weight `w_k = e_k^2 ∈ {+1, -1}` for `k : Fin 3`. -/
def sigWeight (p q : ℕ) (hpq : p + q = 3) (k : Fin 3) : ℝ :=
  realCliffordWeight p q (Fin.cast hpq.symm k)

/-- Definitional unfolding of `sigWeight`. -/
theorem sigWeight_def (k : Fin 3) :
    sigWeight p q hpq k = realCliffordWeight p q (Fin.cast hpq.symm k) := (rfl)

/-- Signature weight `w_k = 1` when `(k : ℕ) < p`. -/
theorem sigWeight_of_lt {k : Fin 3} (hk : (k : ℕ) < p) : sigWeight p q hpq k = 1 :=
  realCliffordWeight_of_lt (by simpa using hk)

/-- Signature weight `w_k = -1` when `p ≤ (k : ℕ)`. -/
theorem sigWeight_of_le {k : Fin 3} (hk : p ≤ (k : ℕ)) : sigWeight p q hpq k = -1 :=
  realCliffordWeight_of_le (by simpa using hk)

@[simp]
theorem sigWeight_mul_self (k : Fin 3) :
    sigWeight p q hpq k * sigWeight p q hpq k = 1 :=
  realCliffordWeight_mul_self p q (Fin.cast hpq.symm k)

@[simp]
theorem basisVec_mul_self (k : Fin 3) :
    basisVec hpq k * basisVec hpq k =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (sigWeight p q hpq k) := by
  rw [basisVec_def, ι_sq_scalar, realCliffordForm_apply_single, sigWeight_def]
  simp

/-- Distinct canonical basis vectors anticommute. -/
theorem basisVec_mul_comm_neg {j k : Fin 3} (hjk : j ≠ k) :
    basisVec hpq j * basisVec hpq k = -(basisVec hpq k * basisVec hpq j) := by
  have hcast : Fin.cast hpq.symm j ≠ Fin.cast hpq.symm k := fun h ↦
    hjk (Fin.ext (by simpa using congrArg Fin.val h))
  exact ι_mul_ι_comm_of_isOrtho (isOrtho_realCliffordForm_single hcast (1 : ℝ) 1)

@[simp]
theorem e1_sq :
    e1 hpq * e1 hpq = algebraMap ℝ _ (sigWeight p q hpq 0) :=
  basisVec_mul_self hpq 0

@[simp]
theorem e2_sq :
    e2 hpq * e2 hpq = algebraMap ℝ _ (sigWeight p q hpq 1) :=
  basisVec_mul_self hpq 1

@[simp]
theorem e3_sq :
    e3 hpq * e3 hpq = algebraMap ℝ _ (sigWeight p q hpq 2) :=
  basisVec_mul_self hpq 2

@[simp]
theorem e2_mul_e1 : e2 hpq * e1 hpq = -(e12 hpq) := by
  rw [e12_def, e1_def, e2_def, basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 0)]

@[simp]
theorem e3_mul_e1 : e3 hpq * e1 hpq = -(e13 hpq) := by
  rw [e13_def, e1_def, e3_def, basisVec_mul_comm_neg hpq (by decide : (2 : Fin 3) ≠ 0)]

@[simp]
theorem e3_mul_e2 : e3 hpq * e2 hpq = -(e23 hpq) := by
  rw [e23_def, e2_def, e3_def, basisVec_mul_comm_neg hpq (by decide : (2 : Fin 3) ≠ 1)]

private theorem algebraMap_comm (r : ℝ) (x : CliffordAlgebra (realCliffordForm p q)) :
    algebraMap ℝ _ r * x = x * algebraMap ℝ _ r :=
  Algebra.commutes r x

@[simp]
theorem e12_mul_e1 : e12 hpq * e1 hpq = -(sigWeight p q hpq 0 • e2 hpq) := by
  calc (e1 hpq * e2 hpq) * e1 hpq
      = e1 hpq * (e2 hpq * e1 hpq) := mul_assoc _ _ _
    _ = -(e1 hpq * e1 hpq * e2 hpq) := by rw [e2_mul_e1, e12_def]; noncomm_ring
    _ = -(sigWeight p q hpq 0 • e2 hpq) := by rw [e1_sq, Algebra.smul_def]

@[simp]
theorem e1_mul_e12 : e1 hpq * e12 hpq = sigWeight p q hpq 0 • e2 hpq := by
  calc e1 hpq * (e1 hpq * e2 hpq)
      = (e1 hpq * e1 hpq) * e2 hpq := (mul_assoc _ _ _).symm
    _ = sigWeight p q hpq 0 • e2 hpq := by rw [e1_sq, Algebra.smul_def]

@[simp]
theorem e13_mul_e1 : e13 hpq * e1 hpq = -(sigWeight p q hpq 0 • e3 hpq) := by
  calc (e1 hpq * e3 hpq) * e1 hpq
      = e1 hpq * (e3 hpq * e1 hpq) := mul_assoc _ _ _
    _ = -(e1 hpq * e1 hpq * e3 hpq) := by rw [e3_mul_e1, e13_def]; noncomm_ring
    _ = -(sigWeight p q hpq 0 • e3 hpq) := by rw [e1_sq, Algebra.smul_def]

@[simp]
theorem e1_mul_e13 : e1 hpq * e13 hpq = sigWeight p q hpq 0 • e3 hpq := by
  calc e1 hpq * (e1 hpq * e3 hpq)
      = (e1 hpq * e1 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = sigWeight p q hpq 0 • e3 hpq := by rw [e1_sq, Algebra.smul_def]

@[simp]
theorem e23_mul_e1 : e23 hpq * e1 hpq = volI hpq := by
  calc (e2 hpq * e3 hpq) * e1 hpq
      = e2 hpq * (e3 hpq * e1 hpq) := mul_assoc _ _ _
    _ = -(e2 hpq * (e1 hpq * e3 hpq)) := by rw [e3_mul_e1, e13_def]; noncomm_ring
    _ = -(e2 hpq * e1 hpq) * e3 hpq := by noncomm_ring
    _ = volI hpq := by rw [e2_mul_e1, e12_def, volI_def]; noncomm_ring

@[simp]
theorem e1_mul_e23 : e1 hpq * e23 hpq = volI hpq := by
  rw [e23_def, ← mul_assoc, volI_def]

@[simp]
theorem e12_mul_e2 : e12 hpq * e2 hpq = sigWeight p q hpq 1 • e1 hpq := by
  calc (e1 hpq * e2 hpq) * e2 hpq
      = e1 hpq * (e2 hpq * e2 hpq) := mul_assoc _ _ _
    _ = sigWeight p q hpq 1 • e1 hpq := by
        rw [e2_sq, ← algebraMap_comm, Algebra.smul_def]

@[simp]
theorem e2_mul_e12 : e2 hpq * e12 hpq = -(sigWeight p q hpq 1 • e1 hpq) := by
  calc e2 hpq * (e1 hpq * e2 hpq)
      = -(e12 hpq * e2 hpq) := by rw [← mul_assoc, e2_mul_e1, e12_def]; noncomm_ring
    _ = -(sigWeight p q hpq 1 • e1 hpq) := by rw [e12_mul_e2]

@[simp]
theorem e13_mul_e2 : e13 hpq * e2 hpq = -(volI hpq) := by
  calc (e1 hpq * e3 hpq) * e2 hpq
      = e1 hpq * (e3 hpq * e2 hpq) := mul_assoc _ _ _
    _ = -(volI hpq) := by rw [e3_mul_e2, e23_def, volI_def]; noncomm_ring

@[simp]
theorem e2_mul_e13 : e2 hpq * e13 hpq = -(volI hpq) := by
  calc e2 hpq * (e1 hpq * e3 hpq)
      = (e2 hpq * e1 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = -(volI hpq) := by rw [e2_mul_e1, e12_def, volI_def]; noncomm_ring

@[simp]
theorem e23_mul_e2 : e23 hpq * e2 hpq = -(sigWeight p q hpq 1 • e3 hpq) := by
  calc (e2 hpq * e3 hpq) * e2 hpq
      = e2 hpq * (e3 hpq * e2 hpq) := mul_assoc _ _ _
    _ = -(e2 hpq * e2 hpq * e3 hpq) := by rw [e3_mul_e2, e23_def]; noncomm_ring
    _ = -(sigWeight p q hpq 1 • e3 hpq) := by rw [e2_sq, Algebra.smul_def]

@[simp]
theorem e2_mul_e23 : e2 hpq * e23 hpq = sigWeight p q hpq 1 • e3 hpq := by
  calc e2 hpq * (e2 hpq * e3 hpq)
      = (e2 hpq * e2 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = sigWeight p q hpq 1 • e3 hpq := by rw [e2_sq, Algebra.smul_def]

@[simp]
theorem e12_mul_e3 : e12 hpq * e3 hpq = volI hpq := (rfl)

@[simp]
theorem e3_mul_e12 : e3 hpq * e12 hpq = volI hpq := by
  calc e3 hpq * (e1 hpq * e2 hpq)
      = (e3 hpq * e1 hpq) * e2 hpq := (mul_assoc _ _ _).symm
    _ = -(e1 hpq * (e3 hpq * e2 hpq)) := by rw [e3_mul_e1, e13_def]; noncomm_ring
    _ = volI hpq := by rw [e3_mul_e2, e23_def, volI_def]; noncomm_ring

@[simp]
theorem e13_mul_e3 : e13 hpq * e3 hpq = sigWeight p q hpq 2 • e1 hpq := by
  calc (e1 hpq * e3 hpq) * e3 hpq
      = e1 hpq * (e3 hpq * e3 hpq) := mul_assoc _ _ _
    _ = sigWeight p q hpq 2 • e1 hpq := by
        rw [e3_sq, ← algebraMap_comm, Algebra.smul_def]

@[simp]
theorem e3_mul_e13 : e3 hpq * e13 hpq = -(sigWeight p q hpq 2 • e1 hpq) := by
  calc e3 hpq * (e1 hpq * e3 hpq)
      = -(e13 hpq * e3 hpq) := by rw [← mul_assoc, e3_mul_e1, e13_def]; noncomm_ring
    _ = -(sigWeight p q hpq 2 • e1 hpq) := by rw [e13_mul_e3]

@[simp]
theorem e23_mul_e3 : e23 hpq * e3 hpq = sigWeight p q hpq 2 • e2 hpq := by
  calc (e2 hpq * e3 hpq) * e3 hpq
      = e2 hpq * (e3 hpq * e3 hpq) := mul_assoc _ _ _
    _ = sigWeight p q hpq 2 • e2 hpq := by
        rw [e3_sq, ← algebraMap_comm, Algebra.smul_def]

@[simp]
theorem e3_mul_e23 : e3 hpq * e23 hpq = -(sigWeight p q hpq 2 • e2 hpq) := by
  calc e3 hpq * (e2 hpq * e3 hpq)
      = -(e23 hpq * e3 hpq) := by rw [← mul_assoc, e3_mul_e2, e23_def]; noncomm_ring
    _ = -(sigWeight p q hpq 2 • e2 hpq) := by rw [e23_mul_e3]

@[simp]
theorem volI_mul_e1 : volI hpq * e1 hpq = sigWeight p q hpq 0 • e23 hpq := by
  calc (e1 hpq * e2 hpq * e3 hpq) * e1 hpq
      = e1 hpq * (e23 hpq * e1 hpq) := by rw [e23_def]; noncomm_ring
    _ = e1 hpq * volI hpq := by rw [e23_mul_e1]
    _ = (e1 hpq * e1 hpq) * e23 hpq := by rw [volI_def, e23_def]; noncomm_ring
    _ = sigWeight p q hpq 0 • e23 hpq := by rw [e1_sq, Algebra.smul_def]

@[simp]
theorem e1_mul_volI : e1 hpq * volI hpq = sigWeight p q hpq 0 • e23 hpq := by
  rw [← e23_mul_e1, ← volI_mul_e1, volI_def, e23_def]; noncomm_ring

@[simp]
theorem volI_mul_e2 : volI hpq * e2 hpq = -(sigWeight p q hpq 1 • e13 hpq) := by
  calc (e1 hpq * e2 hpq * e3 hpq) * e2 hpq
      = e12 hpq * (e3 hpq * e2 hpq) := by rw [e12_def]; noncomm_ring
    _ = -(e12 hpq * e2 hpq * e3 hpq) := by rw [e3_mul_e2, e23_def]; noncomm_ring
    _ = -(sigWeight p q hpq 1 • (e1 hpq * e3 hpq)) := by
        rw [e12_mul_e2, smul_mul_assoc]
    _ = -(sigWeight p q hpq 1 • e13 hpq) := by rw [e13_def]

@[simp]
theorem e2_mul_volI : e2 hpq * volI hpq = -(sigWeight p q hpq 1 • e13 hpq) := by
  calc e2 hpq * (e1 hpq * e2 hpq * e3 hpq)
      = (e2 hpq * e12 hpq) * e3 hpq := by rw [e12_def]; noncomm_ring
    _ = -(sigWeight p q hpq 1 • (e1 hpq * e3 hpq)) := by
        rw [e2_mul_e12, neg_mul, smul_mul_assoc]
    _ = -(sigWeight p q hpq 1 • e13 hpq) := by rw [e13_def]

@[simp]
theorem volI_mul_e3 : volI hpq * e3 hpq = sigWeight p q hpq 2 • e12 hpq := by
  calc (e1 hpq * e2 hpq * e3 hpq) * e3 hpq
      = e12 hpq * (e3 hpq * e3 hpq) := by rw [e12_def, mul_assoc]
    _ = sigWeight p q hpq 2 • e12 hpq := by
        rw [e3_sq, ← algebraMap_comm, Algebra.smul_def]

@[simp]
theorem e3_mul_volI : e3 hpq * volI hpq = sigWeight p q hpq 2 • e12 hpq := by
  calc e3 hpq * (e1 hpq * e2 hpq * e3 hpq)
      = (e3 hpq * e12 hpq) * e3 hpq := by rw [e12_def]; noncomm_ring
    _ = volI hpq * e3 hpq := by rw [e3_mul_e12]
    _ = sigWeight p q hpq 2 • e12 hpq := volI_mul_e3 hpq

/-- `volI` commutes with every element of `Cl(p, q)` (`p + q = 3`). -/
theorem commute_volI (x : CliffordAlgebra (realCliffordForm p q)) :
    Commute (volI hpq) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r (volI hpq)).symm
  | ι v =>
      have hv : v = ∑ k : Fin 3,
          v (Fin.cast hpq.symm k) • Pi.single (Fin.cast hpq.symm k) 1 := by
        ext i
        obtain ⟨k, rfl⟩ : ∃ k : Fin 3, Fin.cast hpq.symm k = i :=
          ⟨Fin.cast hpq i, Fin.ext rfl⟩
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Commute.sum_right _ _ _ fun k _ ↦ ?_
      rw [map_smul]
      fin_cases k
      · have h0 : Commute (volI hpq) (e1 hpq) := (volI_mul_e1 hpq).trans (e1_mul_volI hpq).symm
        rw [e1_def, basisVec_def] at h0
        exact h0.smul_right _
      · have h1 : Commute (volI hpq) (e2 hpq) := (volI_mul_e2 hpq).trans (e2_mul_volI hpq).symm
        rw [e2_def, basisVec_def] at h1
        exact h1.smul_right _
      · have h2 : Commute (volI hpq) (e3 hpq) := (volI_mul_e3 hpq).trans (e3_mul_volI hpq).symm
        rw [e3_def, basisVec_def] at h2
        exact h2.smul_right _
  | add x y hx hy => exact hx.add_right hy
  | mul x y hx hy => exact hx.mul_right hy

@[simp]
theorem volI_sq :
    volI hpq * volI hpq =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
        (-(sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2)) := by
  calc volI hpq * volI hpq
      = (volI hpq * e1 hpq) * e2 hpq * e3 hpq := by rw [volI_def]; noncomm_ring
    _ = sigWeight p q hpq 0 • (e23 hpq * e2 hpq * e3 hpq) := by
        rw [volI_mul_e1]; simp
    _ = -(sigWeight p q hpq 0 • (sigWeight p q hpq 1 • (e3 hpq * e3 hpq))) := by
        rw [e23_mul_e2]; simp [neg_mul]
    _ = algebraMap ℝ _ (-(sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2)) := by
        rw [e3_sq, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, ← map_neg]
        congr 1; ring

@[simp]
theorem e12_sq :
    e12 hpq * e12 hpq = algebraMap ℝ _ (-(sigWeight p q hpq 0 * sigWeight p q hpq 1)) := by
  calc e12 hpq * (e1 hpq * e2 hpq)
      = (e12 hpq * e1 hpq) * e2 hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight p q hpq 0 • (e2 hpq * e2 hpq)) := by
        rw [e12_mul_e1, neg_mul, smul_mul_assoc]
    _ = algebraMap ℝ _ (-(sigWeight p q hpq 0 * sigWeight p q hpq 1)) := by
        rw [e2_sq, Algebra.smul_def, map_neg, map_mul]

@[simp]
theorem e13_sq :
    e13 hpq * e13 hpq = algebraMap ℝ _ (-(sigWeight p q hpq 0 * sigWeight p q hpq 2)) := by
  calc e13 hpq * (e1 hpq * e3 hpq)
      = (e13 hpq * e1 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight p q hpq 0 • (e3 hpq * e3 hpq)) := by
        rw [e13_mul_e1, neg_mul, smul_mul_assoc]
    _ = algebraMap ℝ _ (-(sigWeight p q hpq 0 * sigWeight p q hpq 2)) := by
        rw [e3_sq, Algebra.smul_def, map_neg, map_mul]

@[simp]
theorem e23_sq :
    e23 hpq * e23 hpq = algebraMap ℝ _ (-(sigWeight p q hpq 1 * sigWeight p q hpq 2)) := by
  calc e23 hpq * (e2 hpq * e3 hpq)
      = (e23 hpq * e2 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight p q hpq 1 • (e3 hpq * e3 hpq)) := by
        rw [e23_mul_e2, neg_mul, smul_mul_assoc]
    _ = algebraMap ℝ _ (-(sigWeight p q hpq 1 * sigWeight p q hpq 2)) := by
        rw [e3_sq, Algebra.smul_def, map_neg, map_mul]

@[simp]
theorem e12_mul_e13 : e12 hpq * e13 hpq = -(sigWeight p q hpq 0 • e23 hpq) := by
  calc e12 hpq * (e1 hpq * e3 hpq)
      = (e12 hpq * e1 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight p q hpq 0 • e23 hpq) := by
        rw [e12_mul_e1, neg_mul, smul_mul_assoc, e23_def]

@[simp]
theorem e13_mul_e12 : e13 hpq * e12 hpq = sigWeight p q hpq 0 • e23 hpq := by
  calc (e1 hpq * e3 hpq) * e12 hpq
      = e1 hpq * (e3 hpq * e12 hpq) := mul_assoc _ _ _
    _ = e1 hpq * volI hpq := by rw [e3_mul_e12]
    _ = sigWeight p q hpq 0 • e23 hpq := e1_mul_volI hpq

@[simp]
theorem e12_mul_e23 : e12 hpq * e23 hpq = sigWeight p q hpq 1 • e13 hpq := by
  calc e12 hpq * (e2 hpq * e3 hpq)
      = (e12 hpq * e2 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = sigWeight p q hpq 1 • e13 hpq := by
        rw [e12_mul_e2, smul_mul_assoc, e13_def]

@[simp]
theorem e23_mul_e12 : e23 hpq * e12 hpq = -(sigWeight p q hpq 1 • e13 hpq) := by
  calc (e2 hpq * e3 hpq) * e12 hpq
      = e2 hpq * volI hpq := by rw [mul_assoc, e3_mul_e12]
    _ = -(sigWeight p q hpq 1 • e13 hpq) := e2_mul_volI hpq

@[simp]
theorem e13_mul_e23 : e13 hpq * e23 hpq = -(sigWeight p q hpq 2 • e12 hpq) := by
  calc e13 hpq * (e2 hpq * e3 hpq)
      = (e13 hpq * e2 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight p q hpq 2 • e12 hpq) := by
        rw [e13_mul_e2, neg_mul, volI_mul_e3]

@[simp]
theorem e23_mul_e13 : e23 hpq * e13 hpq = sigWeight p q hpq 2 • e12 hpq := by
  calc (e2 hpq * e3 hpq) * e13 hpq
      = e2 hpq * (e3 hpq * e13 hpq) := mul_assoc _ _ _
    _ = -(sigWeight p q hpq 2 • (e2 hpq * e1 hpq)) := by
        rw [e3_mul_e13, mul_neg, mul_smul_comm]
    _ = sigWeight p q hpq 2 • e12 hpq := by rw [e2_mul_e1, smul_neg, neg_neg]

@[simp]
theorem e12_mul_volI :
    e12 hpq * volI hpq = -(sigWeight p q hpq 0 * sigWeight p q hpq 1) • e3 hpq := by
  calc e12 hpq * (e12 hpq * e3 hpq)
      = (e12 hpq * e12 hpq) * e3 hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight p q hpq 0 * sigWeight p q hpq 1) • e3 hpq := by
        rw [e12_sq, Algebra.smul_def]

@[simp]
theorem volI_mul_e12 :
    volI hpq * e12 hpq = -(sigWeight p q hpq 0 * sigWeight p q hpq 1) • e3 hpq := by
  rw [(commute_volI hpq (e12 hpq)).eq, e12_mul_volI]

@[simp]
theorem e13_mul_volI :
    e13 hpq * volI hpq = (sigWeight p q hpq 0 * sigWeight p q hpq 2) • e2 hpq := by
  calc (e1 hpq * e3 hpq) * volI hpq
      = e1 hpq * (e3 hpq * volI hpq) := mul_assoc _ _ _
    _ = e1 hpq * (sigWeight p q hpq 2 • e12 hpq) := by rw [e3_mul_volI]
    _ = sigWeight p q hpq 2 • (e1 hpq * e12 hpq) := mul_smul_comm _ _ _
    _ = (sigWeight p q hpq 0 * sigWeight p q hpq 2) • e2 hpq := by
        rw [e1_mul_e12, smul_smul, mul_comm]

@[simp]
theorem volI_mul_e13 :
    volI hpq * e13 hpq = (sigWeight p q hpq 0 * sigWeight p q hpq 2) • e2 hpq := by
  rw [(commute_volI hpq (e13 hpq)).eq, e13_mul_volI]

@[simp]
theorem e23_mul_volI :
    e23 hpq * volI hpq = -(sigWeight p q hpq 1 * sigWeight p q hpq 2) • e1 hpq := by
  calc (e2 hpq * e3 hpq) * volI hpq
      = e2 hpq * (e3 hpq * volI hpq) := mul_assoc _ _ _
    _ = e2 hpq * (sigWeight p q hpq 2 • e12 hpq) := by rw [e3_mul_volI]
    _ = sigWeight p q hpq 2 • (e2 hpq * e12 hpq) := mul_smul_comm _ _ _
    _ = -(sigWeight p q hpq 1 * sigWeight p q hpq 2) • e1 hpq := by
        rw [e2_mul_e12, smul_neg, smul_smul, mul_comm, neg_smul]

@[simp]
theorem volI_mul_e23 :
    volI hpq * e23 hpq = -(sigWeight p q hpq 1 * sigWeight p q hpq 2) • e1 hpq := by
  rw [(commute_volI hpq (e23 hpq)).eq, e23_mul_volI]

end Basis3D

end Papers.arxiv_2305_09469

end
