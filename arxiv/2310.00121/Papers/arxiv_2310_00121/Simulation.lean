module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Arseniev, Dmitry Guskov, Richik
   Sengupta, Jacob Biamonte, Igor Zacharov, "Tridiagonal matrix decomposition for Hamiltonian
   simulation on a quantum computer", arXiv:2310.00121, https://arxiv.org/abs/2310.00121, DOI:
   https://doi.org/10.1103/PhysRevA.109.052629. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00121.Symmetrized
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Simultaneous Diagonalization, Circuit Evolution Identities, and Table 2 Operators

This module formalizes Section 5 of `arXiv:2310.00121`:

1. **Clifford gate primitives (`hadamardOp`, `phaseDagOp`, `singleQubitGate`, `cnotGate`,
   `czGate`)** and their exact symplectic conjugation action on `n`-qubit Pauli strings.
2. **Explicit simultaneous diagonalization unitaries `diagUnitary`** for every commuting subset
   `S_{m, +}^n` and `S_{m, -}^n` (`0 ≤ m ≤ n`), proving that `D P D†` is diagonal for every
   `P ∈ S_{m, ±}^n`.
3. **Matrix exponential diagonalization identity (`\label{eq:product_groups}`, `main.tex:401-405`)**
   `exp(c ∑_z β_z P_z) = D† exp(c ∑_z β_z Λ_z) D` and exact intra-group exponential factorization
   for commuting subsets (`main.tex:416`).
4. **Concrete verification of Table 2 (`\label{tab:diagonal_ops}`, `main.tex:373-392`)**: the four
   explicit 4-qubit Clifford circuits `D_1, D_2, D_3, D_4` built from `H`, `CX`, and `CZ` gates
   are unitary and simultaneously diagonalize `S_{1, +}^4, …, S_{4, +}^4`.

## Main definitions

- `hadamardOp`, `phaseDagOp`, `singleQubitGate`, `cnotGate`, `czGate`: Clifford gate matrices.
- `diagUnitary`: explicit simultaneous diagonalization unitary for `S_{m, +}^n` (`odd = false`)
  and `S_{m, -}^n` (`odd = true`).
- `table2DiagOp`: the four 4-qubit diagonalization operators `D_1, D_2, D_3, D_4` from Table 2.

## Main results

- `diagUnitary_mem_unitaryGroup`, `diagUnitary_diagonalizes_even`,
  `diagUnitary_diagonalizes_odd`: unitarity and simultaneous diagonalization of every `S_{m, ±}^n`.
- `exp_sum_commuting_diag`, `exp_sum_of_pairwise_commute`: exact diagonalization and commuting
  exponential product identities.
- `table2DiagOp_mem_unitaryGroup`, `table2DiagOp_diagonalizes`: verification of all four rows of
  Table 2.
-/

public section

namespace Papers.arxiv_2310_00121

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix
open scoped Function

/-! ### Single-qubit and two-qubit Clifford gates -/

/-- Single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamardOp : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun a b ↦ if a && b then (-1 : ℂ) else 1

/-- Single-qubit inverse phase gate `S† = diag(1, -i)`. -/
noncomputable def phaseDagOp : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then -Complex.I else 1

theorem hadamardOp_isHermitian : hadamardOp.IsHermitian := by
  rw [Matrix.IsHermitian, hadamardOp, conjTranspose_smul]
  have hsqrt : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    simp
  rw [hsqrt]
  congr 1
  ext a b
  cases a <;> cases b <;> simp [conjTranspose_apply]

theorem hadamardOp_mul_self : hadamardOp * hadamardOp = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsq
      norm_num at hsq
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2
        = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [hsq]
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)) *
            (((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, one_mul]
  ext a b
  cases a <;> cases b <;>
    simp only [hadamardOp, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination h2
  · ring
  · ring
  · linear_combination h2

theorem hadamardOp_mem_unitaryGroup : hadamardOp ∈ Matrix.unitaryGroup Bool ℂ :=
  hadamardOp_isHermitian.mem_unitaryGroup_of_mul_self hadamardOp_mul_self

theorem phaseDagOp_mem_unitaryGroup : phaseDagOp ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;>
    simp [phaseDagOp, Matrix.mul_apply]

/-- Lift a single-qubit `2 × 2` gate `U` to qubit `q` of an `n`-qubit register `BitString n`. -/
def singleQubitGate {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun p r ↦
    if Function.update p q false = Function.update r q false then U (p q) (r q) else 0

theorem singleQubitGate_conjTranspose {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ) :
    (singleQubitGate q U)ᴴ = singleQubitGate q Uᴴ := by
  ext p r
  simp only [conjTranspose_apply, singleQubitGate, Matrix.of_apply]
  by_cases h1 : Function.update r q false = Function.update p q false
  · rw [ite_eq_left h1, ite_eq_left h1.symm]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.symm), star_zero]

theorem singleQubitGate_one {n : ℕ} (q : Fin n) :
    singleQubitGate q (1 : Matrix Bool Bool ℂ) = 1 := by
  ext p r
  simp only [singleQubitGate, Matrix.of_apply]
  by_cases hpr : p = r
  · subst hpr
    simp
  · conv_rhs => rw [Matrix.one_apply, ite_eq_right hpr]
    by_cases hupd : Function.update p q false = Function.update r q false
    · rw [ite_eq_left hupd, Matrix.one_apply]
      have hne : p q ≠ r q := by
        intro hq
        apply hpr
        ext j
        by_cases hj : j = q
        · subst hj; exact hq
        · have := congr_fun hupd j
          simpa [Function.update_of_ne hj] using this
      exact ite_eq_right hne
    · rw [ite_eq_right hupd]

theorem singleQubitGate_mul {n : ℕ} (q : Fin n) (U V : Matrix Bool Bool ℂ) :
    singleQubitGate q U * singleQubitGate q V = singleQubitGate q (U * V) := by
  ext p r
  simp only [Matrix.mul_apply, singleQubitGate, Matrix.of_apply]
  by_cases hupd : Function.update p q false = Function.update r q false
  · rw [ite_eq_left hupd]
    have hsum :
        ∑ w : BitString n,
            (if Function.update p q false = Function.update w q false then U (p q) (w q) else 0) *
            (if Function.update w q false = Function.update r q false then V (w q) (r q) else 0) =
          U (p q) true * V true (r q) + U (p q) false * V false (r q) := by
      let wt : BitString n := Function.update p q true
      let wf : BitString n := Function.update p q false
      have hne : wt ≠ wf := by
        intro h
        have hq := congr_fun h q
        simp [wt, wf] at hq
      have hsupp :
          ∀ w : BitString n, w ∉ ({wt, wf} : Finset (BitString n)) →
            (if Function.update p q false = Function.update w q false then U (p q) (w q) else 0) *
            (if Function.update w q false = Function.update r q false then V (w q) (r q) else 0) =
              0 := by
        intro w hw
        have hneq : Function.update p q false ≠ Function.update w q false := by
          intro heq
          apply hw
          cases hwq : w q
          · have : w = wf := by
              ext j
              by_cases hj : j = q
              · subst hj; simp [wf, hwq]
              · have := congr_fun heq j
                simpa [wf, Function.update_of_ne hj] using this.symm
            simp [this]
          · have : w = wt := by
              ext j
              by_cases hj : j = q
              · subst hj; simp [wt, hwq]
              · have := congr_fun heq j
                simpa [wt, Function.update_of_ne hj] using this.symm
            simp [this]
        rw [ite_eq_right hneq, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {wt, wf}) fun w _ hw ↦ hsupp w hw,
        Finset.sum_pair hne]
      have hwt : Function.update wt q false = Function.update p q false := by
        simp [wt]
      simp [wt, wf, hwt, hupd]
    rw [hsum, Fintype.sum_bool]
  · rw [ite_eq_right hupd]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : Function.update p q false = Function.update w q false
    · have h2 : Function.update w q false ≠ Function.update r q false :=
        fun h2 ↦ hupd (h1.trans h2)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem singleQubitGate_mem_unitaryGroup {n : ℕ} (q : Fin n) {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    singleQubitGate q U ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  simp only [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [singleQubitGate_conjTranspose, singleQubitGate_mul, hU, singleQubitGate_one]

/-- Controlled-NOT gate `CX(c, t)` on `BitString n`: flips bit `t` iff bit `c` is `true`. -/
def cnotGate {n : ℕ} (c t : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun p r ↦ if r = Function.update p t (p t ^^ p c) then 1 else 0

/-- Controlled-Z gate `CZ(c, t)` on `BitString n`: applies phase `-1` iff both `c` and `t`
are `true`. -/
noncomputable def czGate {n : ℕ} (c t : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun p ↦ (signVal (p c && p t) : ℂ)

private theorem cnotMap_invol {n : ℕ} {c t : Fin n} (hct : c ≠ t) (p : BitString n) :
    Function.update (Function.update p t (p t ^^ p c)) t
        ((Function.update p t (p t ^^ p c)) t ^^ (Function.update p t (p t ^^ p c)) c) = p := by
  ext j
  by_cases hj : j = t
  · subst hj
    simp [Function.update_of_ne hct]
  · simp [Function.update_of_ne hj]

theorem cnotGate_isHermitian {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (cnotGate c t).IsHermitian := by
  ext p r
  simp only [conjTranspose_apply, cnotGate, Matrix.of_apply]
  have hiff : (p = Function.update r t (r t ^^ r c)) ↔ (r = Function.update p t (p t ^^ p c)) := by
    constructor <;> rintro rfl
    · exact (cnotMap_invol hct r).symm
    · exact (cnotMap_invol hct p).symm
  by_cases h : r = Function.update p t (p t ^^ p c)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h, star_zero]

theorem cnotGate_mul_self {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotGate c t * cnotGate c t = 1 := by
  ext p r
  rw [Matrix.mul_apply]
  let fp : BitString n := Function.update p t (p t ^^ p c)
  rw [Finset.sum_eq_single fp
    (fun w _ hw ↦ by simp [cnotGate, fp, hw])
    (by simp)]
  simp only [cnotGate, Matrix.of_apply, fp, ite_true, one_mul, Matrix.one_apply,
    cnotMap_invol hct]
  exact if_congr eq_comm rfl rfl

theorem cnotGate_mem_unitaryGroup {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotGate c t ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  (cnotGate_isHermitian hct).mem_unitaryGroup_of_mul_self (cnotGate_mul_self hct)

theorem czGate_isHermitian {n : ℕ} (c t : Fin n) : (czGate c t).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun p ↦ by simp [Complex.conj_ofReal])

theorem czGate_mul_self {n : ℕ} (c t : Fin n) : czGate c t * czGate c t = 1 := by
  ext p r
  rw [czGate, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact_mod_cast signVal_mul_self (p c && p t)
  · rfl

theorem czGate_mem_unitaryGroup {n : ℕ} (c t : Fin n) :
    czGate c t ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  (czGate_isHermitian c t).mem_unitaryGroup_of_mul_self (czGate_mul_self c t)

/-! ### Exact Clifford conjugation lemmas on `pauliString x z` -/

private theorem conj_singleQubitGate_hadamard {n : ℕ} (q : Fin n) (x z : BitString n) :
    singleQubitGate q hadamardOp * pauliString x z * (singleQubitGate q hadamardOp)ᴴ =
      (signVal (x q && z q) : ℂ) •
        pauliString (Function.update x q (z q)) (Function.update z q (x q)) := by
  have h1 : ∀ a b : Bool,
      hadamardOp * (pauliX ^ a.toNat * pauliZ ^ b.toNat) * hadamardOpᴴ =
        (signVal (a && b) : ℂ) • (pauliX ^ b.toNat * pauliZ ^ a.toNat) := by
    intro a b
    have hH2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsq; norm_num at hsq
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2
          = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
              ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [hsq]
        _ = (((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)) *
              (((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hne, one_mul]
    rw [hadamardOp_isHermitian.eq]
    ext r₁ r₂
    cases a <;> cases b <;> cases r₁ <;> cases r₂ <;>
      simp only [hadamardOp, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, pauliX_apply, pauliZ_apply, signVal_false,
        signVal_true, Complex.ofReal_one, Complex.ofReal_neg, Bool.toNat_false, Bool.toNat_true,
        pow_zero, pow_one, one_mul, mul_one, smul_eq_mul, Bool.and_false, Bool.false_and,
        Bool.and_true, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte] <;>
      first | linear_combination hH2 | linear_combination -hH2 | ring
  rw [singleQubitGate_conjTranspose]
  ext p r
  have hsingle_entry :
      ∀ (M : Matrix (BitString n) (BitString n) ℂ),
        (singleQubitGate q hadamardOp * M * singleQubitGate q hadamardOpᴴ) p r =
          ∑ b₁ : Bool, ∑ b₂ : Bool,
            hadamardOp (p q) b₁ *
              M (Function.update p q b₁) (Function.update r q b₂) *
              hadamardOpᴴ b₂ (r q) := by
    intro M
    rw [Matrix.mul_apply]
    have hsum_w :
        ∀ w : BitString n,
          (singleQubitGate q hadamardOp * M) p w =
            ∑ b₁ : Bool, hadamardOp (p q) b₁ * M (Function.update p q b₁) w := by
      intro w
      rw [Matrix.mul_apply]
      let wt := Function.update p q true
      let wf := Function.update p q false
      have hne : wt ≠ wf := fun h ↦ by have := congr_fun h q; simp [wt, wf] at this
      rw [← Finset.sum_subset (Finset.subset_univ {wt, wf}) fun u _ hu ↦ ?_,
        Finset.sum_pair hne, Fintype.sum_bool]
      · simp [singleQubitGate, wt, wf]
      · have hneq : Function.update p q false ≠ Function.update u q false := by
          intro heq
          apply hu
          cases huq : u q
          · have : u = wf := by
              ext j; by_cases hj : j = q
              · subst hj; simp [wf, huq]
              · have := congr_fun heq j; simpa [wf, Function.update_of_ne hj] using this.symm
            simp [this]
          · have : u = wt := by
              ext j; by_cases hj : j = q
              · subst hj; simp [wt, huq]
              · have := congr_fun heq j; simpa [wt, Function.update_of_ne hj] using this.symm
            simp [this]
        simp [singleQubitGate, hneq]
    let rt := Function.update r q true
    let rf := Function.update r q false
    have hne : rt ≠ rf := fun h ↦ by have := congr_fun h q; simp [rt, rf] at this
    rw [← Finset.sum_subset (Finset.subset_univ {rt, rf}) fun w _ hw ↦ ?_,
      Finset.sum_pair hne]
    · rw [hsum_w rt, hsum_w rf]
      simp only [singleQubitGate, Matrix.of_apply, rt, rf, Function.update_idem,
        Function.update_self, ite_true, Fintype.sum_bool]
      ring
    · have hneq : Function.update w q false ≠ Function.update r q false := by
        intro heq
        apply hw
        cases hwq : w q
        · have : w = rf := by
            ext j; by_cases hj : j = q
            · subst hj; simp [rf, hwq]
            · have := congr_fun heq j; simpa [rf, Function.update_of_ne hj] using this
          simp [this]
        · have : w = rt := by
            ext j; by_cases hj : j = q
            · subst hj; simp [rt, hwq]
            · have := congr_fun heq j; simpa [rt, Function.update_of_ne hj] using this
          simp [this]
      simp [singleQubitGate, hneq]
  rw [hsingle_entry]
  have hps : ∀ (a b : BitString n) (u v : BitString n),
      pauliString a b u v =
        (if Function.update v q false = Function.update (u + a) q false then
          (signVal (∑ j ∈ Finset.univ.erase q, b j * v j) : ℂ) else 0) *
          ((pauliX ^ (a q).toNat * pauliZ ^ (b q).toNat) (u q) (v q)) := by
    intro a b u v
    have h1q : ∀ (x₀ z₀ u₀ v₀ : Bool),
        (pauliX ^ x₀.toNat * pauliZ ^ z₀.toNat) u₀ v₀ =
          if v₀ = (u₀ ^^ x₀) then (signVal (z₀ && v₀) : ℂ) else 0 := by
      intro x₀ z₀ u₀ v₀
      cases x₀ <;> cases z₀ <;> cases u₀ <;> cases v₀ <;>
        simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply, signVal_false, signVal_true]
    rw [pauliString_apply, h1q]
    by_cases hv : v = u + a
    · subst hv
      have hq : (u + a) q = (u q ^^ a q) := rfl
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hq]
      have hdot : b ⬝ᵥ (u + a) =
          ((b q && (u + a) q) ^^ (∑ j ∈ Finset.univ.erase q, b j * (u + a) j)) := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        rfl
      rw [hdot]
      push_cast [signVal_xor]
      ring
    · rw [ite_eq_right hv]
      by_cases hrest : Function.update v q false = Function.update (u + a) q false
      · have hne : v q ≠ (u q ^^ a q) := by
          intro hq
          apply hv
          ext j
          by_cases hj : j = q
          · subst hj; exact hq
          · have := congr_fun hrest j
            simpa [Function.update_of_ne hj] using this
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hrest, zero_mul]
  have hfactor : ∀ b₁ b₂ : Bool,
      pauliString x z (Function.update p q b₁) (Function.update r q b₂) =
        (if Function.update r q false = Function.update (p + x) q false then
          (signVal (∑ j ∈ Finset.univ.erase q, z j * r j) : ℂ) else 0) *
          ((pauliX ^ (x q).toNat * pauliZ ^ (z q).toNat) b₁ b₂) := by
    intro b₁ b₂
    rw [hps]
    have hupd1 : Function.update (Function.update r q b₂) q false = Function.update r q false :=
      Function.update_idem _ _ _
    have hupd2 : Function.update (Function.update p q b₁ + x) q false =
        Function.update (p + x) q false := by
      ext j
      by_cases hj : j = q
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        change (Function.update p q b₁ j ^^ x j) = (p j ^^ x j)
        rw [Function.update_of_ne hj]
    have hsum_er :
        ∑ j ∈ Finset.univ.erase q, z j * Function.update r q b₂ j =
          ∑ j ∈ Finset.univ.erase q, z j * r j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hupd1, hupd2, hsum_er, Function.update_self, Function.update_self]
  simp_rw [hfactor]
  set rest : ℂ :=
    if Function.update r q false = Function.update (p + x) q false then
      (signVal (∑ j ∈ Finset.univ.erase q, z j * r j) : ℂ)
    else 0
  have hlhs :
      ∑ b₁ : Bool, ∑ b₂ : Bool,
          hadamardOp (p q) b₁ *
            (rest * (pauliX ^ (x q).toNat * pauliZ ^ (z q).toNat) b₁ b₂) *
            hadamardOpᴴ b₂ (r q) =
        rest * (hadamardOp * (pauliX ^ (x q).toNat * pauliZ ^ (z q).toNat) * hadamardOpᴴ)
          (p q) (r q) := by
    simp only [Matrix.mul_apply, Fintype.sum_bool]
    ring
  rw [hlhs, h1 (x q) (z q), Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul,
    hps (Function.update x q (z q)) (Function.update z q (x q)) p r]
  have hupd_x : Function.update (p + Function.update x q (z q)) q false =
      Function.update (p + x) q false := by
    ext j
    by_cases hj : j = q
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      change (p j ^^ Function.update x q (z q) j) = (p j ^^ x j)
      rw [Function.update_of_ne hj]
  have hsum_z :
      ∑ j ∈ Finset.univ.erase q, Function.update z q (x q) j * r j =
        ∑ j ∈ Finset.univ.erase q, z j * r j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hupd_x, hsum_z, Function.update_self, Function.update_self]
  ring

private theorem conj_singleQubitGate_phaseDag {n : ℕ} (q : Fin n) (x z : BitString n)
    (hxq : x q = true) :
    singleQubitGate q phaseDagOp * pauliString x z * (singleQubitGate q phaseDagOp)ᴴ =
      (-Complex.I) • pauliString x (Function.update z q (!z q)) := by
  rw [singleQubitGate_conjTranspose]
  ext p r
  have hdiag : ∀ u v : BitString n,
      singleQubitGate q phaseDagOp u v =
        if u = v then (if u q then -Complex.I else 1) else 0 := by
    intro u v
    simp only [singleQubitGate, Matrix.of_apply, phaseDagOp, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv]
      by_cases h1 : Function.update u q false = Function.update v q false
      · rw [ite_eq_left h1]
        have h2 : u q ≠ v q := by
          intro hq
          apply huv
          ext j
          by_cases hj : j = q
          · subst hj; exact hq
          · have := congr_fun h1 j
            simpa [Function.update_of_ne hj] using this
        rw [ite_eq_right h2]
      · rw [ite_eq_right h1]
  have hdiagH : ∀ u v : BitString n,
      singleQubitGate q phaseDagOpᴴ u v =
        if u = v then (if u q then Complex.I else 1) else 0 := by
    intro u v
    rw [← singleQubitGate_conjTranspose, conjTranspose_apply, hdiag v u]
    by_cases huv : u = v
    · subst huv
      cases u q <;> simp
    · rw [ite_eq_right (Ne.symm huv), ite_eq_right huv, star_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_single r
    (fun w _ hw ↦ by rw [hdiagH w r, ite_eq_right hw, mul_zero]) (by simp)]
  rw [Matrix.mul_apply, Finset.sum_eq_single p
    (fun w _ hw ↦ by rw [hdiag p w, ite_eq_right (Ne.symm hw), zero_mul]) (by simp)]
  rw [hdiag p p, ite_eq_left rfl, hdiagH r r, ite_eq_left rfl,
    Matrix.smul_apply, smul_eq_mul, pauliString_apply, pauliString_apply]
  by_cases hr : r = p + x
  · subst hr
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hpq : (p + x) q = !p q := by
      change (p q ^^ x q) = !p q
      rw [hxq]; cases p q <;> rfl
    have hdot : Function.update z q (!z q) ⬝ᵥ (p + x) = (z ⬝ᵥ (p + x) ^^ (p + x) q) := by
      rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      have hrest :
          ∑ j ∈ Finset.univ.erase q, Function.update z q (!z q) j * (p + x) j =
            ∑ j ∈ Finset.univ.erase q, z j * (p + x) j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hrest, Function.update_self]
      cases z q <;> cases (p + x) q <;>
        cases ∑ j ∈ Finset.univ.erase q, z j * (p + x) j <;> rfl
    rw [hdot, hpq]
    push_cast [signVal_xor]
    cases p q <;> simp [signVal_false, signVal_true]
    ring
  · rw [ite_eq_right hr, ite_eq_right hr]
    ring

private theorem conj_cnotGate {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x z : BitString n) :
    cnotGate c t * pauliString x z * (cnotGate c t)ᴴ =
      pauliString (Function.update x t (x t ^^ x c)) (Function.update z c (z c ^^ z t)) := by
  rw [(cnotGate_isHermitian hct).eq]
  let f : BitString n → BitString n := fun p ↦ Function.update p t (p t ^^ p c)
  have hmul : ∀ M : Matrix (BitString n) (BitString n) ℂ,
      ∀ p r : BitString n, (cnotGate c t * M * cnotGate c t) p r = M (f p) (f r) := by
    intro M p r
    rw [Matrix.mul_apply, Finset.sum_eq_single (f r)
      (fun w _ hw ↦ by
        have hne : r ≠ f w := fun h ↦ hw (by rw [h]; exact (cnotMap_invol hct w).symm)
        simp [cnotGate, f, hne])
      (by simp)]
    rw [Matrix.mul_apply, Finset.sum_eq_single (f p)
      (fun w _ hw ↦ by simp [cnotGate, f, hw])
      (by simp)]
    have hfr : f (f r) = r := cnotMap_invol hct r
    simp only [cnotGate, Matrix.of_apply]
    rw [ite_eq_left rfl, ite_eq_left hfr.symm, one_mul, mul_one]
  ext p r
  rw [hmul, pauliString_apply, pauliString_apply]
  have hiff : (f r = f p + x) ↔ (r = p + Function.update x t (x t ^^ x c)) := by
    constructor
    · intro h
      ext j
      by_cases hjt : j = t
      · rw [hjt]
        have ht := congr_fun h t
        have hc := congr_fun h c
        simp only [f, Pi.add_apply, Function.update_self, Function.update_of_ne hct] at ht hc ⊢
        change (r t ^^ r c) = ((p t ^^ p c) ^^ x t) at ht
        change r c = (p c ^^ x c) at hc
        change r t = (p t ^^ (x t ^^ x c))
        rw [hc] at ht
        cases hpt : p t <;> cases hpc : p c <;> cases hrt : r t <;>
          cases hxt : x t <;> cases hxc : x c <;> simp_all
      · have hj := congr_fun h j
        simpa [f, Function.update_of_ne hjt] using hj
    · intro h
      subst h
      ext j
      by_cases hjt : j = t
      · rw [hjt]
        simp only [f, Pi.add_apply, Function.update_self, Function.update_of_ne hct]
        change ((p t ^^ (x t ^^ x c)) ^^ (p c ^^ x c)) = ((p t ^^ p c) ^^ x t)
        cases p t <;> cases p c <;> cases x t <;> cases x c <;> rfl
      · simp only [f, Function.update_of_ne hjt]
        change (p j ^^ Function.update x t (x t ^^ x c) j) =
          (Function.update p t (p t ^^ p c) j ^^ x j)
        rw [Function.update_of_ne hjt, Function.update_of_ne hjt]
  have hdot : z ⬝ᵥ f r = Function.update z c (z c ^^ z t) ⬝ᵥ r := by
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have ht_mem : t ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hct.symm, Finset.mem_univ t⟩
    rw [← Finset.add_sum_erase _ _ ht_mem, ← Finset.add_sum_erase _ _ ht_mem]
    have hrest :
        ∑ j ∈ (Finset.univ.erase c).erase t, z j * f r j =
          ∑ j ∈ (Finset.univ.erase c).erase t, Function.update z c (z c ^^ z t) j * r j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
      have hjc : j ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [Function.update_of_ne hjc]
      simp [f, Function.update_of_ne hjt]
    rw [hrest, Function.update_self, Function.update_of_ne hct.symm]
    simp only [f, Function.update_of_ne hct, Function.update_self]
    set S : Bool :=
      ∑ j ∈ (Finset.univ.erase c).erase t, Function.update z c (z c ^^ z t) j * r j
    cases z c <;> cases z t <;> cases r c <;> cases r t <;> cases S <;> rfl
  by_cases h : r = p + Function.update x t (x t ^^ x c)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hdot]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

private theorem conj_czGate {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x z : BitString n) :
    czGate c t * pauliString x z * (czGate c t)ᴴ =
      (signVal (x c && x t) : ℂ) •
        pauliString x (Function.update (Function.update z c (z c ^^ x t)) t (z t ^^ x c)) := by
  rw [(czGate_isHermitian c t).eq]
  ext p r
  rw [czGate, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    pauliString_apply, pauliString_apply]
  by_cases hr : r = p + x
  · subst hr
    rw [ite_eq_left rfl, ite_eq_left rfl]
    let z' : BitString n := Function.update (Function.update z c (z c ^^ x t)) t (z t ^^ x c)
    have hdot :
        ((p c && p t) ^^ (z ⬝ᵥ (p + x)) ^^ ((p + x) c && (p + x) t)) =
          ((x c && x t) ^^ (z' ⬝ᵥ (p + x))) := by
      have hdiff :
          z' ⬝ᵥ (p + x) =
            (z ⬝ᵥ (p + x) ^^ (x t && (p + x) c) ^^ (x c && (p + x) t)) := by
        rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have hc_mem : c ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hct, Finset.mem_univ c⟩
        rw [← Finset.add_sum_erase _ _ hc_mem, ← Finset.add_sum_erase _ _ hc_mem]
        have hrest :
            ∑ j ∈ (Finset.univ.erase t).erase c, z' j * (p + x) j =
              ∑ j ∈ (Finset.univ.erase t).erase c, z j * (p + x) j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
          have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [z', Function.update_of_ne hjt, Function.update_of_ne hjc]
        rw [hrest]
        have hzt : z' t = (z t ^^ x c) := by simp [z']
        have hzc : z' c = (z c ^^ x t) := by
          simp [z', Function.update_of_ne hct]
        rw [hzt, hzc]
        cases z c <;> cases z t <;> cases x c <;> cases x t <;>
          cases (p + x) c <;> cases (p + x) t <;>
          cases ∑ j ∈ (Finset.univ.erase t).erase c, z j * (p + x) j <;> rfl
      rw [hdiff]
      have hpc : (p + x) c = (p c ^^ x c) := rfl
      have hpt : (p + x) t = (p t ^^ x t) := rfl
      rw [hpc, hpt]
      cases p c <;> cases p t <;> cases x c <;> cases x t <;> cases z ⬝ᵥ (p + x) <;> rfl
    have hreal :
        signVal (p c && p t) * signVal (z ⬝ᵥ (p + x)) * signVal ((p + x) c && (p + x) t) =
          signVal (x c && x t) * signVal (z' ⬝ᵥ (p + x)) := by
      rw [← signVal_xor, ← signVal_xor, hdot, signVal_xor]
    exact_mod_cast hreal
  · rw [ite_eq_right hr, ite_eq_right hr]
    ring

/-! ### Explicit simultaneous diagonalization unitary `diagUnitary` for all `n, m` -/

/-- Fanout CNOT permutation on `BitString n` for `1 ≤ m ≤ n`: flips bits `0 < j < m`
controlled on bit `0`. -/
private def fanoutMap (n m : ℕ) (p : BitString n) : BitString n :=
  if h0 : 0 < n then
    fun j ↦ if 0 < (j : ℕ) ∧ (j : ℕ) < m then p j ^^ p ⟨0, h0⟩ else p j
  else p

private theorem fanoutMap_invol (n m : ℕ) (p : BitString n) :
    fanoutMap n m (fanoutMap n m p) = p := by
  ext j
  by_cases h0 : 0 < n
  · simp only [fanoutMap, dite_eq_left h0]
    have hzero : ¬(0 < (⟨0, h0⟩ : Fin n).1 ∧ (⟨0, h0⟩ : Fin n).1 < m) := by simp
    rw [ite_eq_right hzero]
    split_ifs <;> simp
  · simp [fanoutMap, dite_eq_right h0]

/-- Unitary CNOT-fanout operator `∏_{j=1}^{m-1} CX(0, j)` on `BitString n`. -/
def fanoutCNOT (n m : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun p r ↦ if r = fanoutMap n m p then 1 else 0

theorem fanoutCNOT_isHermitian (n m : ℕ) : (fanoutCNOT n m).IsHermitian := by
  ext p r
  simp only [conjTranspose_apply, fanoutCNOT, Matrix.of_apply]
  have hiff : (p = fanoutMap n m r) ↔ (r = fanoutMap n m p) := by
    constructor <;> rintro rfl <;> exact (fanoutMap_invol n m _).symm
  by_cases h : r = fanoutMap n m p
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h, star_zero]

theorem fanoutCNOT_mul_self (n m : ℕ) : fanoutCNOT n m * fanoutCNOT n m = 1 := by
  ext p r
  rw [Matrix.mul_apply, Finset.sum_eq_single (fanoutMap n m p)
    (fun w _ hw ↦ by simp [fanoutCNOT, hw]) (by simp)]
  simp only [fanoutCNOT, Matrix.of_apply, ite_true, one_mul, Matrix.one_apply,
    fanoutMap_invol]
  exact if_congr eq_comm rfl rfl

theorem fanoutCNOT_mem_unitaryGroup (n m : ℕ) :
    fanoutCNOT n m ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  (fanoutCNOT_isHermitian n m).mem_unitaryGroup_of_mul_self (fanoutCNOT_mul_self n m)

private theorem conj_fanoutCNOT_selector {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (z : BitString n) :
    fanoutCNOT n m * pauliString (selectorBits n m) z * (fanoutCNOT n m)ᴴ =
      pauliString (selectorBits n 1)
        (Function.update z ⟨0, by omega⟩ (selectorBits n m ⬝ᵥ z)) := by
  have h0 : 0 < n := by omega
  let j0 : Fin n := ⟨0, h0⟩
  rw [(fanoutCNOT_isHermitian n m).eq]
  have hmul : ∀ (M : Matrix (BitString n) (BitString n) ℂ) (p r : BitString n),
      (fanoutCNOT n m * M * fanoutCNOT n m) p r = M (fanoutMap n m p) (fanoutMap n m r) := by
    intro M p r
    rw [Matrix.mul_apply, Finset.sum_eq_single (fanoutMap n m r)
      (fun w _ hw ↦ by
        have hne : r ≠ fanoutMap n m w :=
          fun h ↦ hw (by rw [h]; exact (fanoutMap_invol n m w).symm)
        simp [fanoutCNOT, hne])
      (by simp)]
    rw [Matrix.mul_apply, Finset.sum_eq_single (fanoutMap n m p)
      (fun w _ hw ↦ by simp [fanoutCNOT, hw]) (by simp)]
    simp [fanoutCNOT, fanoutMap_invol]
  ext p r
  rw [hmul, pauliString_apply, pauliString_apply]
  have hiff :
      (fanoutMap n m r = fanoutMap n m p + selectorBits n m) ↔
        (r = p + selectorBits n 1) := by
    constructor
    · intro h
      have h0eq : r j0 = !p j0 := by
        have := congr_fun h j0
        simp only [fanoutMap, dite_eq_left h0, j0] at this
        have hzero : ¬(0 < (0 : ℕ) ∧ (0 : ℕ) < m) := by simp
        change r j0 = (p j0 ^^ selectorBits n m j0) at this
        have hs0 : selectorBits n m j0 = true := by
          simp only [selectorBits_apply, j0, decide_eq_true_eq]; omega
        rw [hs0] at this
        simpa [Bool.xor_true] using this
      ext j
      by_cases hj0 : j = j0
      · subst hj0
        have hs1 : selectorBits n 1 j0 = true := by simp [selectorBits_apply, j0]
        change r j0 = (p j0 ^^ selectorBits n 1 j0)
        rw [hs1, h0eq]; cases p j0 <;> rfl
      · have hjpos : 0 < (j : ℕ) := by
          have : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          omega
        have hs1 : selectorBits n 1 j = false := by
          simp only [selectorBits_apply, decide_eq_false_iff_not]; omega
        change r j = (p j ^^ selectorBits n 1 j)
        rw [hs1, Bool.xor_false]
        have hj := congr_fun h j
        simp only [fanoutMap, dite_eq_left h0] at hj
        by_cases hjm : (j : ℕ) < m
        · have hcond : 0 < (j : ℕ) ∧ (j : ℕ) < m := ⟨hjpos, hjm⟩
          have hsm : selectorBits n m j = true := by simp [selectorBits_apply, hjm]
          change (if 0 < (j : ℕ) ∧ (j : ℕ) < m then r j ^^ r j0 else r j) =
            ((if 0 < (j : ℕ) ∧ (j : ℕ) < m then p j ^^ p j0 else p j) ^^ selectorBits n m j)
              at hj
          rw [ite_eq_left hcond, ite_eq_left hcond, hsm, h0eq] at hj
          cases hpj : p j <;> cases hrj : r j <;> cases hp0 : p j0 <;> simp_all
        · have hcond : ¬(0 < (j : ℕ) ∧ (j : ℕ) < m) := fun hc ↦ hjm hc.2
          have hsm : selectorBits n m j = false := by simp [selectorBits_apply, hjm]
          change (if 0 < (j : ℕ) ∧ (j : ℕ) < m then r j ^^ r j0 else r j) =
            ((if 0 < (j : ℕ) ∧ (j : ℕ) < m then p j ^^ p j0 else p j) ^^ selectorBits n m j)
              at hj
          rw [ite_eq_right hcond, ite_eq_right hcond, hsm, Bool.xor_false] at hj
          exact hj
    · intro h
      subst h
      ext j
      simp only [fanoutMap, dite_eq_left h0]
      by_cases hj0 : j = j0
      · subst hj0
        have hcond : ¬(0 < (j0 : ℕ) ∧ (j0 : ℕ) < m) := by simp [j0]
        have hs1 : selectorBits n 1 j0 = true := by simp [selectorBits_apply, j0]
        have hsm : selectorBits n m j0 = true := by
          simp only [selectorBits_apply, j0, decide_eq_true_eq]; omega
        change (if 0 < (j0 : ℕ) ∧ (j0 : ℕ) < m then _ else (p j0 ^^ selectorBits n 1 j0)) =
          ((if 0 < (j0 : ℕ) ∧ (j0 : ℕ) < m then _ else p j0) ^^ selectorBits n m j0)
        rw [ite_eq_right hcond, ite_eq_right hcond, hs1, hsm]
      · have hjpos : 0 < (j : ℕ) := by
          have : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          omega
        have hs1 : selectorBits n 1 j = false := by
          simp only [selectorBits_apply, decide_eq_false_iff_not]; omega
        have hs10 : selectorBits n 1 j0 = true := by simp [selectorBits_apply, j0]
        by_cases hjm : (j : ℕ) < m
        · have hcond : 0 < (j : ℕ) ∧ (j : ℕ) < m := ⟨hjpos, hjm⟩
          have hsm : selectorBits n m j = true := by simp [selectorBits_apply, hjm]
          change (if 0 < (j : ℕ) ∧ (j : ℕ) < m then
              (p j ^^ selectorBits n 1 j) ^^ (p j0 ^^ selectorBits n 1 j0)
            else _) =
            ((if 0 < (j : ℕ) ∧ (j : ℕ) < m then p j ^^ p j0 else p j) ^^ selectorBits n m j)
          rw [ite_eq_left hcond, ite_eq_left hcond, hs1, hs10, hsm]
          cases p j <;> cases p j0 <;> rfl
        · have hcond : ¬(0 < (j : ℕ) ∧ (j : ℕ) < m) := fun hc ↦ hjm hc.2
          have hsm : selectorBits n m j = false := by simp [selectorBits_apply, hjm]
          change (if 0 < (j : ℕ) ∧ (j : ℕ) < m then _ else (p j ^^ selectorBits n 1 j)) =
            ((if 0 < (j : ℕ) ∧ (j : ℕ) < m then _ else p j) ^^ selectorBits n m j)
          rw [ite_eq_right hcond, ite_eq_right hcond, hs1, hsm]
  have hdot :
      z ⬝ᵥ fanoutMap n m r =
        Function.update z j0 (selectorBits n m ⬝ᵥ z) ⬝ᵥ r := by
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j0), Function.update_self]
    have hlhs_j0 : fanoutMap n m r j0 = r j0 := by
      simp [fanoutMap, dite_eq_left h0, j0]
    have hsplit_er :
        ∑ j ∈ Finset.univ.erase j0, z j * fanoutMap n m r j =
          (∑ j ∈ Finset.univ.erase j0, z j * r j) +
            (∑ j ∈ Finset.univ.erase j0, selectorBits n m j * z j) * r j0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < (j : ℕ) := by
        have : (j : ℕ) ≠ 0 := fun h ↦ hjne (Fin.ext h)
        omega
      simp only [fanoutMap, dite_eq_left h0]
      by_cases hjm : (j : ℕ) < m
      · have hcond : 0 < (j : ℕ) ∧ (j : ℕ) < m := ⟨hjpos, hjm⟩
        have hsm : selectorBits n m j = true := by simp [selectorBits_apply, hjm]
        rw [ite_eq_left hcond, hsm]
        cases z j <;> cases r j <;> cases r j0 <;> rfl
      · have hcond : ¬(0 < (j : ℕ) ∧ (j : ℕ) < m) := fun hc ↦ hjm hc.2
        have hsm : selectorBits n m j = false := by simp [selectorBits_apply, hjm]
        rw [ite_eq_right hcond, hsm]
        cases z j <;> cases r j <;> cases r j0 <;> rfl
    have hrest_r :
        ∑ j ∈ Finset.univ.erase j0, Function.update z j0 (selectorBits n m ⬝ᵥ z) j * r j =
          ∑ j ∈ Finset.univ.erase j0, z j * r j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hdot_m :
        selectorBits n m ⬝ᵥ z =
          z j0 + ∑ j ∈ Finset.univ.erase j0, selectorBits n m j * z j := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hs0 : selectorBits n m j0 = true := by
        simp only [selectorBits_apply, j0, decide_eq_true_eq]; omega
      rw [hs0]
      change (true && z j0) + _ = _
      simp only [Bool.true_and]
    rw [hlhs_j0, hsplit_er, hrest_r, hdot_m, add_mul]
    ring
  by_cases h : r = p + selectorBits n 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hdot]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

/-- Explicit `2^n × 2^n` Clifford unitary operator simultaneously diagonalizing `S_{m, +}^n`
(when `odd = false`) or `S_{m, -}^n` (when `odd = true`) for every `n` and `m ≤ n`
(`main.tex:372`, `404-406`). -/
noncomputable def diagUnitary (n m : ℕ) (odd : Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if h : 1 ≤ m ∧ m ≤ n then
    let j0 : Fin n := ⟨0, by omega⟩
    let U0 : Matrix (BitString n) (BitString n) ℂ :=
      if odd then singleQubitGate j0 hadamardOp * singleQubitGate j0 phaseDagOp
      else singleQubitGate j0 hadamardOp
    Matrix.reindex (BitString.equivFin n) (BitString.equivFin n) (U0 * fanoutCNOT n m)
  else 1

theorem diagUnitary_mem_unitaryGroup (n m : ℕ) (odd : Bool) :
    diagUnitary n m odd ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  by_cases h : 1 ≤ m ∧ m ≤ n
  · simp only [diagUnitary, dite_eq_left h]
    let j0 : Fin n := ⟨0, by omega⟩
    have hH := singleQubitGate_mem_unitaryGroup j0 hadamardOp_mem_unitaryGroup
    have hS := singleQubitGate_mem_unitaryGroup j0 phaseDagOp_mem_unitaryGroup
    have hF := fanoutCNOT_mem_unitaryGroup n m
    let U0 : Matrix (BitString n) (BitString n) ℂ :=
      if odd then singleQubitGate j0 hadamardOp * singleQubitGate j0 phaseDagOp
      else singleQubitGate j0 hadamardOp
    have hU0 : U0 ∈ Matrix.unitaryGroup (BitString n) ℂ := by
      cases odd
      · simpa [U0] using hH
      · simpa [U0] using Submonoid.mul_mem _ hH hS
    have hprod := Submonoid.mul_mem _ hU0 hF
    rw [Matrix.mem_unitaryGroup_iff] at hprod ⊢
    simp only [Matrix.star_eq_conjTranspose] at hprod ⊢
    change Matrix.reindex (BitString.equivFin n) (BitString.equivFin n) (U0 * fanoutCNOT n m) *
      (Matrix.reindex (BitString.equivFin n) (BitString.equivFin n) (U0 * fanoutCNOT n m))ᴴ = 1
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hprod, Matrix.submatrix_one_equiv]
  · simp only [diagUnitary, dite_eq_right h]
    exact OneMemClass.one_mem _

private theorem isDiag_pauliString_zero {n : ℕ} (z : BitString n) :
    (pauliString (0 : BitString n) z).IsDiag := by
  intro p r hne
  rw [pauliString_apply, add_zero]
  exact ite_eq_right (Ne.symm hne)

private theorem isDiag_reindex_of_isDiag {α β : Type*} (e : α ≃ β)
    {M : Matrix α α ℂ} (hM : M.IsDiag) : (Matrix.reindex e e M).IsDiag := by
  intro i j hij
  exact hM (fun h ↦ hij (e.symm.injective h))

/-- `diagUnitary n m false` simultaneously diagonalizes every Pauli string `P ∈ S_{m, +}^n`
for every `n` and `m ≤ n` (`main.tex:372`, `404`). -/
theorem diagUnitary_diagonalizes_even {n m : ℕ} (hmn : m ≤ n)
    {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hP : P ∈ pauliSetEven n m) :
    (diagUnitary n m false * P * (diagUnitary n m false)ᴴ).IsDiag := by
  rw [mem_pauliSetEven_iff] at hP
  rcases hP with ⟨z, heven, rfl⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hD : diagUnitary n 0 false = 1 := by simp [diagUnitary]
    rw [hD, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, walshMatrix_eq_reindex,
      walshOp_eq_smul_pauliString, selectorBits_zero]
    refine isDiag_reindex_of_isDiag _ ?_
    intro p r hne
    rw [Matrix.smul_apply, isDiag_pauliString_zero z hne, smul_zero]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hcond : 1 ≤ m ∧ m ≤ n := ⟨hm, hmn⟩
    have hD : diagUnitary n m false =
        Matrix.reindex (BitString.equivFin n) (BitString.equivFin n)
          (singleQubitGate ⟨0, by omega⟩ hadamardOp * fanoutCNOT n m) := by
      simp [diagUnitary, hcond]
    rw [hD, walshMatrix_eq_reindex, Matrix.conjTranspose_reindex, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply]
    refine isDiag_reindex_of_isDiag _ ?_
    let j0 : Fin n := ⟨0, by omega⟩
    rw [walshOp_eq_smul_pauliString, Matrix.mul_smul, Matrix.smul_mul]
    have hconj :
        (singleQubitGate j0 hadamardOp * fanoutCNOT n m) *
            pauliString (selectorBits n m) z *
            (singleQubitGate j0 hadamardOp * fanoutCNOT n m)ᴴ =
          (signVal (selectorBits n 1 j0 &&
              (Function.update z j0 (selectorBits n m ⬝ᵥ z)) j0) : ℂ) •
            pauliString
              (Function.update (selectorBits n 1) j0
                ((Function.update z j0 (selectorBits n m ⬝ᵥ z)) j0))
              (Function.update (Function.update z j0 (selectorBits n m ⬝ᵥ z)) j0
                (selectorBits n 1 j0)) := by
      have hstep :
          (singleQubitGate j0 hadamardOp * fanoutCNOT n m) *
              pauliString (selectorBits n m) z *
              (singleQubitGate j0 hadamardOp * fanoutCNOT n m)ᴴ =
            singleQubitGate j0 hadamardOp *
              (fanoutCNOT n m * pauliString (selectorBits n m) z * (fanoutCNOT n m)ᴴ) *
              (singleQubitGate j0 hadamardOp)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hstep, conj_fanoutCNOT_selector hm hmn z]
      exact conj_singleQubitGate_hadamard j0 _ _
    rw [hconj, smul_smul]
    have hdot0 : selectorBits n m ⬝ᵥ z = false := by
      have hmod := natDot_mod_two_eq_toNat_dotProduct (selectorBits n m) z
      rw [Nat.even_iff.mp heven] at hmod
      cases hb : selectorBits n m ⬝ᵥ z
      · rfl
      · rw [hb] at hmod; simp at hmod
    have hx0 : Function.update (selectorBits n 1) j0
        ((Function.update z j0 (selectorBits n m ⬝ᵥ z)) j0) = 0 := by
      ext j
      by_cases hj : j = j0
      · subst hj; simp [hdot0]; rfl
      · rw [Function.update_of_ne hj]
        have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        change decide ((j : ℕ) < 1) = false
        simp only [decide_eq_false_iff_not]; omega
    rw [hx0]
    intro p r hne
    rw [Matrix.smul_apply, isDiag_pauliString_zero _ hne, smul_zero]

/-- `diagUnitary n m true` simultaneously diagonalizes every Pauli string `P ∈ S_{m, -}^n`
for every `n` and `1 ≤ m ≤ n` (`main.tex:372`, `404`). -/
theorem diagUnitary_diagonalizes_odd {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hP : P ∈ pauliSetOdd n m) :
    (diagUnitary n m true * P * (diagUnitary n m true)ᴴ).IsDiag := by
  rw [mem_pauliSetOdd_iff] at hP
  rcases hP with ⟨z, hodd, rfl⟩
  have hcond : 1 ≤ m ∧ m ≤ n := ⟨hm, hmn⟩
  let j0 : Fin n := ⟨0, by omega⟩
  have hD : diagUnitary n m true =
      Matrix.reindex (BitString.equivFin n) (BitString.equivFin n)
        (singleQubitGate j0 hadamardOp * singleQubitGate j0 phaseDagOp * fanoutCNOT n m) := by
    simp [diagUnitary, hcond, j0]
  rw [hD, walshMatrix_eq_reindex, Matrix.conjTranspose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply]
  refine isDiag_reindex_of_isDiag _ ?_
  rw [walshOp_eq_smul_pauliString, Matrix.mul_smul, Matrix.smul_mul]
  let z1 : BitString n := Function.update z j0 (selectorBits n m ⬝ᵥ z)
  have hs10 : selectorBits n 1 j0 = true := by simp [selectorBits_apply, j0]
  have hdot1 : selectorBits n m ⬝ᵥ z = true := by
    have hmod := natDot_mod_two_eq_toNat_dotProduct (selectorBits n m) z
    rw [Nat.odd_iff.mp hodd] at hmod
    cases hb : selectorBits n m ⬝ᵥ z
    · rw [hb] at hmod; simp at hmod
    · rfl
  have hstep1 :
      (singleQubitGate j0 hadamardOp * singleQubitGate j0 phaseDagOp * fanoutCNOT n m) *
          pauliString (selectorBits n m) z *
          (singleQubitGate j0 hadamardOp * singleQubitGate j0 phaseDagOp * fanoutCNOT n m)ᴴ =
        singleQubitGate j0 hadamardOp *
          (singleQubitGate j0 phaseDagOp *
            (fanoutCNOT n m * pauliString (selectorBits n m) z * (fanoutCNOT n m)ᴴ) *
            (singleQubitGate j0 phaseDagOp)ᴴ) *
          (singleQubitGate j0 hadamardOp)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hstep1, conj_fanoutCNOT_selector hm hmn z,
    conj_singleQubitGate_phaseDag j0 (selectorBits n 1) z1 hs10,
    Matrix.mul_smul, Matrix.smul_mul, conj_singleQubitGate_hadamard j0,
    smul_smul, smul_smul]
  have hz20 : (Function.update z1 j0 (!z1 j0)) j0 = false := by
    simp [z1, hdot1]
  have hx0 : Function.update (selectorBits n 1) j0
      ((Function.update z1 j0 (!z1 j0)) j0) = 0 := by
    ext j
    by_cases hj : j = j0
    · subst hj
      rw [Function.update_self, hz20]
      rfl
    · rw [Function.update_of_ne hj]
      have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      change decide ((j : ℕ) < 1) = false
      simp only [decide_eq_false_iff_not]; omega
  rw [hx0]
  intro p r hne
  rw [Matrix.smul_apply, isDiag_pauliString_zero _ hne, smul_zero]

/-! ### Matrix exponential diagonalization -/

/-- **Diagonalization of group exponentials** (`\label{eq:product_groups}`, `main.tex:401-405`):
for any unitary `D`, any finite sum `∑ i ∈ s, β i • P i`, and any scalar `c`,
`exp(c • ∑ i ∈ s, β i • P i) = D† * exp(c • ∑ i ∈ s, β i • Λ i) * D`,
where `Λ i = D * P i * D†`, and if each `Λ i` is diagonal then `c • ∑ i ∈ s, β i • Λ i` is
diagonal. -/
theorem exp_sum_commuting_diag {N : ℕ} {α : Type*} (s : Finset α)
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (c : ℂ) (β : α → ℂ) (P : α → Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (c • ∑ i ∈ s, β i • P i) =
      Dᴴ * NormedSpace.exp (c • ∑ i ∈ s, β i • (D * P i * Dᴴ)) * D := by
  have hDDh : D * Dᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hD
  have hDhD : Dᴴ * D = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hD
  let U : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨D, Dᴴ, hDDh, hDhD⟩
  have hconj :
      c • ∑ i ∈ s, β i • P i =
        (↑U⁻¹ : Matrix (Fin N) (Fin N) ℂ) * (c • ∑ i ∈ s, β i • (D * P i * Dᴴ)) *
          (U : Matrix (Fin N) (Fin N) ℂ) := by
    change c • ∑ i ∈ s, β i • P i =
      Dᴴ * (c • ∑ i ∈ s, β i • (D * P i * Dᴴ)) * D
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      P i = 1 * P i * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Dᴴ * D) * P i * (Dᴴ * D) := by rw [hDhD]
      _ = Dᴴ * (D * P i * Dᴴ) * D := by simp only [Matrix.mul_assoc]
  rw [hconj, Matrix.exp_units_conj' U]
  rfl

/-- If every `D * P i * D†` is diagonal, then any linear combination
`c • ∑ i ∈ s, β i • (D * P i * D†)` is diagonal (`main.tex:404-406`). -/
theorem isDiag_smul_sum_of_isDiag {N : ℕ} {α : Type*} (s : Finset α)
    (c : ℂ) (β : α → ℂ) (Λ : α → Matrix (Fin N) (Fin N) ℂ)
    (hdiag : ∀ i ∈ s, (Λ i).IsDiag) :
    (c • ∑ i ∈ s, β i • Λ i).IsDiag := by
  intro a b hab
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [hdiag i hi hab, mul_zero], mul_zero]

/-- Exact exponential factorization of a sum of pairwise commuting matrices (`main.tex:416`):
for a commuting family `P i` on `s`, `exp(∑ i ∈ s, β i • P i)` equals the product of
individual exponentials `∏ i ∈ s, exp(β i • P i)` with zero Trotter error. -/
theorem exp_sum_of_pairwise_commute {N : ℕ} {α : Type*} (s : Finset α)
    (β : α → ℂ) (P : α → Matrix (Fin N) (Fin N) ℂ)
    (hcomm : (s : Set α).Pairwise (Commute on P)) :
    NormedSpace.exp (∑ i ∈ s, β i • P i) =
      s.noncommProd (fun i ↦ NormedSpace.exp (β i • P i))
        (fun i hi j hj _ ↦ by
          by_cases hij : i = j
          · subst hij; exact Commute.refl _
          · exact ((hcomm hi hj hij).smul_left (β i)).smul_right (β j) |>.exp) := by
  refine Matrix.exp_sum_of_commute s (fun i ↦ β i • P i) ?_
  intro i hi j hj hij
  exact ((hcomm hi hj hij).smul_left (β i)).smul_right (β j)

/-! ### Verification of Table 2 (`\label{tab:diagonal_ops}`, `main.tex:373-392`) -/

/-- Map 1-based paper qubit label `q ∈ {1, 2, 3, 4}` (left-to-right in tensor products)
to the corresponding `Fin 4` bit index (LSB = `0` is qubit `4`, MSB = `3` is qubit `1`). -/
private def qubit4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

/-- Symbolic Clifford gate used in Table 2. -/
private inductive CliffordGate4
  | H (q : Fin 4)
  | CX (c t : Fin 4)
  | CZ (c t : Fin 4)

private noncomputable def evalGate4 :
    CliffordGate4 → Matrix (BitString 4) (BitString 4) ℂ
  | .H q => singleQubitGate (qubit4 q) hadamardOp
  | .CX c t => cnotGate (qubit4 c) (qubit4 t)
  | .CZ c t => czGate (qubit4 c) (qubit4 t)

private def sympGate4 (g : CliffordGate4) (p : BitString 4 × BitString 4) :
    BitString 4 × BitString 4 :=
  match g with
  | .H q =>
    let idx := qubit4 q
    (Function.update p.1 idx (p.2 idx), Function.update p.2 idx (p.1 idx))
  | .CX c t =>
    let ic := qubit4 c
    let it := qubit4 t
    (Function.update p.1 it (p.1 it ^^ p.1 ic), Function.update p.2 ic (p.2 ic ^^ p.2 it))
  | .CZ c t =>
    let ic := qubit4 c
    let it := qubit4 t
    (p.1, Function.update (Function.update p.2 ic (p.2 ic ^^ p.1 it)) it (p.2 it ^^ p.1 ic))

private def validGate4 : CliffordGate4 → Prop
  | .H _ => True
  | .CX c t => c ≠ t
  | .CZ c t => c ≠ t

private theorem qubit4_injective : Function.Injective qubit4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [qubit4] at h ⊢

private theorem evalGate4_mem_unitaryGroup {g : CliffordGate4} (hg : validGate4 g) :
    evalGate4 g ∈ Matrix.unitaryGroup (BitString 4) ℂ := by
  cases g with
  | H q => exact singleQubitGate_mem_unitaryGroup _ hadamardOp_mem_unitaryGroup
  | CX c t => exact cnotGate_mem_unitaryGroup (fun h ↦ hg (qubit4_injective h))
  | CZ c t => exact czGate_mem_unitaryGroup _ _

private theorem conj_evalGate4 {g : CliffordGate4} (hg : validGate4 g)
    (x z : BitString 4) :
    ∃ φ : ℂ, evalGate4 g * pauliString x z * (evalGate4 g)ᴴ =
      φ • pauliString (sympGate4 g (x, z)).1 (sympGate4 g (x, z)).2 := by
  cases g with
  | H q =>
    exact ⟨_, conj_singleQubitGate_hadamard (qubit4 q) x z⟩
  | CX c t =>
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact conj_cnotGate (fun h ↦ hg (qubit4_injective h)) x z
  | CZ c t =>
    exact ⟨_, conj_czGate (fun h ↦ hg (qubit4_injective h)) x z⟩

private noncomputable def evalCircuit4 :
    List CliffordGate4 → Matrix (BitString 4) (BitString 4) ℂ
  | [] => 1
  | g :: gs => evalCircuit4 gs * evalGate4 g

private theorem evalCircuit4_mem_unitaryGroup {gs : List CliffordGate4}
    (hgs : ∀ g ∈ gs, validGate4 g) :
    evalCircuit4 gs ∈ Matrix.unitaryGroup (BitString 4) ℂ := by
  induction gs with
  | nil => exact OneMemClass.one_mem _
  | cons g gs ih =>
    exact Submonoid.mul_mem _
      (ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg'))
      (evalGate4_mem_unitaryGroup (hgs g List.mem_cons_self))

private theorem conj_evalCircuit4 {gs : List CliffordGate4}
    (hgs : ∀ g ∈ gs, validGate4 g) (x z : BitString 4) :
    ∃ φ : ℂ, evalCircuit4 gs * pauliString x z * (evalCircuit4 gs)ᴴ =
      φ • pauliString
        (gs.foldl (fun acc g ↦ sympGate4 g acc) (x, z)).1
        (gs.foldl (fun acc g ↦ sympGate4 g acc) (x, z)).2 := by
  induction gs generalizing x z with
  | nil =>
    exact ⟨1, by simp [evalCircuit4]⟩
  | cons g gs ih =>
    obtain ⟨φ₁, h₁⟩ := conj_evalGate4 (hgs g List.mem_cons_self) x z
    obtain ⟨φ₂, h₂⟩ := ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg'))
      (sympGate4 g (x, z)).1 (sympGate4 g (x, z)).2
    refine ⟨φ₁ * φ₂, ?_⟩
    simp only [evalCircuit4, List.foldl_cons, Matrix.conjTranspose_mul]
    calc
      evalCircuit4 gs * evalGate4 g * pauliString x z *
          ((evalGate4 g)ᴴ * (evalCircuit4 gs)ᴴ)
        = evalCircuit4 gs * (evalGate4 g * pauliString x z * (evalGate4 g)ᴴ) *
            (evalCircuit4 gs)ᴴ := by simp only [Matrix.mul_assoc]
      _ = φ₁ • (evalCircuit4 gs *
            pauliString (sympGate4 g (x, z)).1 (sympGate4 g (x, z)).2 *
            (evalCircuit4 gs)ᴴ) := by
          rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
      _ = (φ₁ * φ₂) • _ := by
          rw [h₂, smul_smul]

/-- The gate sequence for `D_k` (`k = 1, 2, 3, 4`) from Table 2
(`\label{tab:diagonal_ops}`, `main.tex:373-392`), in left-to-right circuit application order.
Here `0, 1, 2, 3` encode paper qubits `1, 2, 3, 4`. -/
private def table2Gates : ℕ → List CliffordGate4
  | 1 =>
    [.H 0, .H 1, .H 2,
     .CX 0 3, .CX 1 3, .CX 2 3,
     .H 0, .H 1, .H 2, .H 3]
  | 2 =>
    [.H 0, .H 1, .H 2,
     .CX 0 2, .CX 0 3, .CX 1 2, .CX 1 3, .CX 2 3,
     .CZ 0 3, .CZ 1 3, .CZ 2 3,
     .H 0, .H 1, .H 2, .H 3]
  | 3 =>
    [.H 0, .H 1, .H 2,
     .CX 0 2, .CX 0 3, .CX 1 3, .CX 2 3,
     .CZ 0 3, .CZ 1 3, .CZ 2 3,
     .H 0, .H 1, .H 2, .H 3]
  | 4 =>
    [.H 0, .H 1, .H 2,
     .CX 0 1, .CX 0 3, .CX 1 2,
     .CZ 0 2, .CZ 2 3,
     .H 0, .H 1, .H 2, .H 3]
  | _ => []

/-- The concrete `16 × 16` simultaneous diagonalization operator `D_k` (`k = 1, 2, 3, 4`)
from Table 2 (`\label{tab:diagonal_ops}`, `main.tex:373-392`). -/
noncomputable def table2DiagOp (k : ℕ) : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.reindex (BitString.equivFin 4) (BitString.equivFin 4) (evalCircuit4 (table2Gates k))

private theorem table2Gates_valid (k : ℕ) : ∀ g ∈ table2Gates k, validGate4 g := by
  match k with
  | 1 =>
    intro g hg; simp only [table2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [validGate4]
  | 2 =>
    intro g hg; simp only [table2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      simp [validGate4]
  | 3 =>
    intro g hg; simp only [table2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
      simp [validGate4]
  | 4 =>
    intro g hg; simp only [table2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
      simp [validGate4]
  | 0 => intro g hg; simp [table2Gates] at hg
  | _ + 5 => intro g hg; simp [table2Gates] at hg

/-- Each operator `D_k` from Table 2 is unitary. -/
theorem table2DiagOp_mem_unitaryGroup (k : ℕ) :
    table2DiagOp k ∈ Matrix.unitaryGroup (Fin 16) ℂ := by
  have hU := evalCircuit4_mem_unitaryGroup (table2Gates_valid k)
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  simp only [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [table2DiagOp, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]

private theorem table2_symp_zero_1 :
    ∀ z : BitString 4, (selectorBits 4 1 ⬝ᵥ z) = false →
      ((table2Gates 1).foldl (fun acc g ↦ sympGate4 g acc) (selectorBits 4 1, z)).1 = 0 := by
  decide

private theorem table2_symp_zero_2 :
    ∀ z : BitString 4, (selectorBits 4 2 ⬝ᵥ z) = false →
      ((table2Gates 2).foldl (fun acc g ↦ sympGate4 g acc) (selectorBits 4 2, z)).1 = 0 := by
  decide

private theorem table2_symp_zero_3 :
    ∀ z : BitString 4, (selectorBits 4 3 ⬝ᵥ z) = false →
      ((table2Gates 3).foldl (fun acc g ↦ sympGate4 g acc) (selectorBits 4 3, z)).1 = 0 := by
  decide

private theorem table2_symp_zero_4 :
    ∀ z : BitString 4, (selectorBits 4 4 ⬝ᵥ z) = false →
      ((table2Gates 4).foldl (fun acc g ↦ sympGate4 g acc) (selectorBits 4 4, z)).1 = 0 := by
  decide

/-- **Verification of Table 2** (`\label{tab:diagonal_ops}`, `main.tex:373-392`):
for every `k ∈ {1, 2, 3, 4}` and every Pauli string `P ∈ S_{k, +}^4`, the concrete
Clifford circuit `D_k` from Table 2 diagonalizes `P` (`D_k P D_k†` is diagonal). -/
theorem table2DiagOp_diagonalizes {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {P : Matrix (Fin 16) (Fin 16) ℂ} (hP : P ∈ pauliSetEven 4 k) :
    (table2DiagOp k * P * (table2DiagOp k)ᴴ).IsDiag := by
  rw [mem_pauliSetEven_iff] at hP
  rcases hP with ⟨z, heven, rfl⟩
  have hdot0 : selectorBits 4 k ⬝ᵥ z = false := by
    have hmod := natDot_mod_two_eq_toNat_dotProduct (selectorBits 4 k) z
    rw [Nat.even_iff.mp heven] at hmod
    cases hb : selectorBits 4 k ⬝ᵥ z
    · rfl
    · rw [hb] at hmod; simp at hmod
  rw [table2DiagOp, walshMatrix_eq_reindex, Matrix.conjTranspose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply]
  refine isDiag_reindex_of_isDiag _ ?_
  rw [walshOp_eq_smul_pauliString, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨φ, hφ⟩ := conj_evalCircuit4 (table2Gates_valid k) (selectorBits 4 k) z
  rw [hφ, smul_smul]
  have hx0 : ((table2Gates k).foldl (fun acc g ↦ sympGate4 g acc) (selectorBits 4 k, z)).1 = 0 := by
    interval_cases k
    · exact table2_symp_zero_1 z hdot0
    · exact table2_symp_zero_2 z hdot0
    · exact table2_symp_zero_3 z hdot0
    · exact table2_symp_zero_4 z hdot0
  rw [hx0]
  intro p r hne
  rw [Matrix.smul_apply, isDiag_pauliString_zero _ hne, smul_zero]

end Papers.arxiv_2310_00121
