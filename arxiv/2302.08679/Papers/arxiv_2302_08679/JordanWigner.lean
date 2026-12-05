module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2302_08679.SU2Identity

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Strings and Jordan–Wigner Fermionic Encoding (Section 2.2)

This module defines multi-qubit Pauli strings and the Jordan–Wigner transformation from Section 2.2
of Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 160–168).

## Main definitions

* `Papers.arxiv_2302_08679.pauliY`: single-qubit Pauli-`Y` matrix on `Bool`, complementing
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2302_08679.pauliLower`, `pauliRaise`: single-qubit fermionic lowering and
  raising matrices `(1/2)(X ± i Y)`.
* `Papers.arxiv_2302_08679.PauliLetter`, `pauliLetterMat`, `tensorMat`, `pauliStringMat`,
  `singleSiteOp`, `pauliXOp`, `pauliYOp`, `pauliZOp`: multi-qubit tensor products and Pauli strings
  on `Fin N → Bool`.
* `Papers.arxiv_2302_08679.jwAnnihilate`, `jwCreate`, `jwCAR`: the Jordan–Wigner fermionic
  realization (`\label{eq:jw1}`, `main.tex:163–165`).

## Main results

* `Papers.arxiv_2302_08679.pauliStringMat_mem_unitaryGroup`: every Pauli string is Hermitian,
  involutive, and unitary (`main.tex:179`).
* `Papers.arxiv_2302_08679.jwCAR`: proves the Jordan–Wigner operators obey the canonical
  anticommutation relations (`\label{ccr}`, `main.tex:131`).
* `Papers.arxiv_2302_08679.jwNumber_eq`: `n_k = a_k† a_k = (1/2)(1 - Z_k)`.
* `Papers.arxiv_2302_08679.uccGenerator_cube_literal_ne`: concrete counterexample disproving the
  literal sign in Eq. (11) (`\label{eq:cube_identity}`, `main.tex:142`) on `jwCAR 2`.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix

/-! ### 1. Single-qubit Pauli matrices and multi-qubit tensor products -/

/-- Single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]]` on `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Single-qubit fermionic lowering matrix `|0⟩⟨1| = (1/2)(X + i Y)`. -/
noncomputable def pauliLower : Matrix Bool Bool ℂ :=
  ((1 / 2 : ℂ)) • (Cslib.Quantum.pauliX + Complex.I • pauliY)

/-- Single-qubit fermionic raising matrix `|1⟩⟨0| = (1/2)(X - i Y)`. -/
noncomputable def pauliRaise : Matrix Bool Bool ℂ :=
  ((1 / 2 : ℂ)) • (Cslib.Quantum.pauliX - Complex.I • pauliY)

/-- The four single-qubit Pauli letters `I, X, Y, Z`. -/
inductive PauliLetter : Type
  /-- Identity Pauli matrix `I`. -/
  | I
  /-- Pauli `X` matrix. -/
  | X
  /-- Pauli `Y` matrix. -/
  | Y
  /-- Pauli `Z` matrix. -/
  | Z
  deriving DecidableEq, Repr

/-- Single-qubit `2 × 2` matrix corresponding to a `PauliLetter`. -/
noncomputable def pauliLetterMat : PauliLetter → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- Tensor product `⨂_{k : Fin N} M k` as a matrix on `Fin N → Bool`. -/
def tensorMat {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ k : Fin N, M k (y k) (x k)

/-- Multi-qubit Pauli string matrix `⨂_{k : Fin N} σ_{p k}` on `Fin N → Bool`. -/
noncomputable def pauliStringMat {N : ℕ} (p : Fin N → PauliLetter) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorMat fun k ↦ pauliLetterMat (p k)

/-- Single-site operator `M` acting on qubit `k` and identity on all other qubits. -/
def singleSiteOp {N : ℕ} (k : Fin N) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorMat (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k M)

/-- Single-qubit Pauli `X` acting on qubit `k` of an `N`-qubit register. -/
noncomputable def pauliXOp {N : ℕ} (k : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  singleSiteOp k Cslib.Quantum.pauliX

/-- Single-qubit Pauli `Y` acting on qubit `k` of an `N`-qubit register. -/
def pauliYOp {N : ℕ} (k : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  singleSiteOp k pauliY

/-- Single-qubit Pauli `Z` acting on qubit `k` of an `N`-qubit register. -/
noncomputable def pauliZOp {N : ℕ} (k : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  singleSiteOp k Cslib.Quantum.pauliZ

/-- Entry formula for `pauliY`. -/
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by rfl

/-- Entry formula for `tensorMat`. -/
theorem tensorMat_apply {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) (y x : Fin N → Bool) :
    tensorMat M y x = ∏ k : Fin N, M k (y k) (x k) := by rfl

/-- Expansion of `singleSiteOp` as a `tensorMat`. -/
theorem singleSiteOp_eq {N : ℕ} (k : Fin N) (M : Matrix Bool Bool ℂ) :
    singleSiteOp k M = tensorMat (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k M) := by
  rfl

/-- Expansion of `pauliXOp` as a `singleSiteOp`. -/
theorem pauliXOp_eq {N : ℕ} (k : Fin N) :
    pauliXOp k = singleSiteOp k Cslib.Quantum.pauliX := by rfl

/-- Expansion of `pauliYOp` as a `singleSiteOp`. -/
theorem pauliYOp_eq {N : ℕ} (k : Fin N) :
    pauliYOp k = singleSiteOp k pauliY := by rfl

/-- Expansion of `pauliZOp` as a `singleSiteOp`. -/
theorem pauliZOp_eq {N : ℕ} (k : Fin N) :
    pauliZOp k = singleSiteOp k Cslib.Quantum.pauliZ := by rfl

/-- `pauliLetterMat` equations on the four constructors. -/
@[simp]
theorem pauliLetterMat_I : pauliLetterMat .I = 1 := by rfl

/-- `pauliLetterMat .X = Cslib.Quantum.pauliX`. -/
@[simp]
theorem pauliLetterMat_X : pauliLetterMat .X = Cslib.Quantum.pauliX := by rfl

/-- `pauliLetterMat .Y = pauliY`. -/
@[simp]
theorem pauliLetterMat_Y : pauliLetterMat .Y = pauliY := by rfl

/-- `pauliLetterMat .Z = Cslib.Quantum.pauliZ`. -/
@[simp]
theorem pauliLetterMat_Z : pauliLetterMat .Z = Cslib.Quantum.pauliZ := by rfl

/-- Expansion of `pauliStringMat` as a `tensorMat`. -/
theorem pauliStringMat_eq_tensorMat {N : ℕ} (p : Fin N → PauliLetter) :
    pauliStringMat p = tensorMat fun k ↦ pauliLetterMat (p k) := by rfl

/-- Expansion of `pauliLower` as `(1/2)(X + i Y)`. -/
theorem pauliLower_eq :
    pauliLower = ((1 / 2 : ℂ)) • (Cslib.Quantum.pauliX + Complex.I • pauliY) := by rfl

/-- Expansion of `pauliRaise` as `(1/2)(X - i Y)`. -/
theorem pauliRaise_eq :
    pauliRaise = ((1 / 2 : ℂ)) • (Cslib.Quantum.pauliX - Complex.I • pauliY) := by rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : Matrix.IsHermitian pauliY := by
  ext b c
  cases b <;> cases c <;> simp [pauliY_apply, conjTranspose_apply]

/-- `pauliY` squares to `1`. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliY_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Every `pauliLetterMat` is Hermitian. -/
theorem pauliLetterMat_isHermitian (L : PauliLetter) : (pauliLetterMat L).IsHermitian := by
  cases L
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every `pauliLetterMat` squares to `1`. -/
theorem pauliLetterMat_mul_self (L : PauliLetter) :
    pauliLetterMat L * pauliLetterMat L = 1 := by
  cases L
  · exact one_mul 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every `pauliLetterMat` is unitary. -/
theorem pauliLetterMat_mem_unitaryGroup (L : PauliLetter) :
    pauliLetterMat L ∈ Matrix.unitaryGroup Bool ℂ :=
  (pauliLetterMat_isHermitian L).mem_unitaryGroup_of_mul_self (pauliLetterMat_mul_self L)

/-- `X * Y = i • Z`. -/
theorem pauliX_mul_pauliY :
    Cslib.Quantum.pauliX * pauliY = Complex.I • Cslib.Quantum.pauliZ := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- `Y * X = -i • Z`. -/
theorem pauliY_mul_pauliX :
    pauliY * Cslib.Quantum.pauliX = (-Complex.I) • Cslib.Quantum.pauliZ := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- `Z * X = i • Y`. -/
theorem pauliZ_mul_pauliX_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX = Complex.I • pauliY := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- `Z * Y = -i • X`. -/
theorem pauliZ_mul_pauliY :
    Cslib.Quantum.pauliZ * pauliY = (-Complex.I) • Cslib.Quantum.pauliX := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- `Y * Z = i • X`. -/
theorem pauliY_mul_pauliZ :
    pauliY * Cslib.Quantum.pauliZ = Complex.I • Cslib.Quantum.pauliX := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- `X * Z = -i • Y`. -/
theorem pauliX_mul_pauliZ_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ = (-Complex.I) • pauliY := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliX_apply, pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- Entry formula for `pauliLower`. -/
theorem pauliLower_apply (b c : Bool) :
    pauliLower b c = if b = false ∧ c = true then 1 else 0 := by
  cases b <;> cases c <;>
    simp [pauliLower, Cslib.Quantum.pauliX_apply, pauliY_apply]
  ring

/-- Entry formula for `pauliRaise`. -/
theorem pauliRaise_apply (b c : Bool) :
    pauliRaise b c = if b = true ∧ c = false then 1 else 0 := by
  cases b <;> cases c <;>
    simp [pauliRaise, Cslib.Quantum.pauliX_apply, pauliY_apply]
  ring

/-- Adjoint of `pauliLower` is `pauliRaise`. -/
theorem pauliLower_conjTranspose : pauliLowerᴴ = pauliRaise := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, pauliLower_apply, pauliRaise_apply]

/-- `pauliLower * pauliLower = 0`. -/
theorem pauliLower_mul_self : pauliLower * pauliLower = 0 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliLower_apply]

/-- `pauliLower * pauliRaise + pauliRaise * pauliLower = 1`. -/
theorem pauliLower_mul_raise_add :
    pauliLower * pauliRaise + pauliRaise * pauliLower = 1 := by
  ext b c
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliLower_apply, pauliRaise_apply]

/-- `pauliRaise * pauliLower = (1/2)(I - Z)`. -/
theorem pauliRaise_mul_lower :
    pauliRaise * pauliLower =
      ((1 / 2 : ℂ)) • ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ) := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [pauliLower_apply, pauliRaise_apply, Cslib.Quantum.pauliZ_apply]
  ring

/-- `pauliLower * Z = -pauliLower`. -/
theorem pauliLower_mul_Z : pauliLower * Cslib.Quantum.pauliZ = -pauliLower := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliLower_apply, Cslib.Quantum.pauliZ_apply]

/-- `Z * pauliLower = pauliLower`. -/
theorem pauliZ_mul_lower : Cslib.Quantum.pauliZ * pauliLower = pauliLower := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliLower_apply, Cslib.Quantum.pauliZ_apply]

/-- `pauliRaise * Z = pauliRaise`. -/
theorem pauliRaise_mul_Z : pauliRaise * Cslib.Quantum.pauliZ = pauliRaise := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliRaise_apply, Cslib.Quantum.pauliZ_apply]

/-- `Z * pauliRaise = -pauliRaise`. -/
theorem pauliZ_mul_raise : Cslib.Quantum.pauliZ * pauliRaise = -pauliRaise := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [pauliRaise_apply, Cslib.Quantum.pauliZ_apply]

/-- Tensor product of identities is the identity matrix. -/
theorem tensorMat_one {N : ℕ} :
    tensorMat (fun _ : Fin N ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y x
  rw [tensorMat_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin N, y k ≠ x k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Tensor products multiply factorwise: `(⨂ M) * (⨂ M') = ⨂ (M * M')`. -/
theorem tensorMat_mul {N : ℕ} (M M' : Fin N → Matrix Bool Bool ℂ) :
    tensorMat M * tensorMat M' = tensorMat (fun k ↦ M k * M' k) := by
  ext y x
  simp only [Matrix.mul_apply, tensorMat_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Adjoint distributes factorwise across `tensorMat`. -/
theorem tensorMat_conjTranspose {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) :
    (tensorMat M)ᴴ = tensorMat (fun k ↦ (M k)ᴴ) := by
  ext y x
  simp [conjTranspose_apply, tensorMat_apply]

/-- Scalar multiplication at a single site pulls out of `tensorMat`. -/
theorem tensorMat_update_smul {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) (k : Fin N)
    (c : ℂ) (A : Matrix Bool Bool ℂ) :
    tensorMat (Function.update M k (c • A)) = c • tensorMat (Function.update M k A) := by
  ext y x
  simp only [tensorMat_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Tensor product of unitary single-qubit matrices is unitary. -/
theorem tensorMat_mem_unitaryGroup {N : ℕ} {M : Fin N → Matrix Bool Bool ℂ}
    (hM : ∀ k, M k ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorMat M ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, tensorMat_conjTranspose, tensorMat_mul]
  have h1 : (fun k ↦ M k * (M k)ᴴ) = fun _ ↦ (1 : Matrix Bool Bool ℂ) :=
    funext fun k => Matrix.mem_unitaryGroup_iff.mp (hM k)
  rw [h1, tensorMat_one]

/-- Every multi-qubit Pauli string is Hermitian. -/
theorem pauliStringMat_isHermitian {N : ℕ} (p : Fin N → PauliLetter) :
    (pauliStringMat p).IsHermitian := by
  rw [Matrix.IsHermitian, pauliStringMat, tensorMat_conjTranspose]
  congr 1
  funext k
  exact pauliLetterMat_isHermitian (p k)

/-- Every multi-qubit Pauli string squares to `1`. -/
theorem pauliStringMat_mul_self {N : ℕ} (p : Fin N → PauliLetter) :
    pauliStringMat p * pauliStringMat p = 1 := by
  rw [pauliStringMat, tensorMat_mul]
  have h1 : (fun k ↦ pauliLetterMat (p k) * pauliLetterMat (p k)) = fun _ ↦ 1 :=
    funext fun k => pauliLetterMat_mul_self (p k)
  rw [h1, tensorMat_one]

/-- Every multi-qubit Pauli string is unitary (`main.tex:179`). -/
theorem pauliStringMat_mem_unitaryGroup {N : ℕ} (p : Fin N → PauliLetter) :
    pauliStringMat p ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  (pauliStringMat_isHermitian p).mem_unitaryGroup_of_mul_self (pauliStringMat_mul_self p)

/-- List product of `tensorMat`s is the `tensorMat` of sitewise list products. -/
theorem list_prod_tensorMat {N : ℕ} (L : List (Fin N → Matrix Bool Bool ℂ)) :
    (L.map tensorMat).prod = tensorMat (fun k ↦ (L.map fun M ↦ M k).prod) := by
  induction L with
  | nil => simp [tensorMat_one]
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons, ih, tensorMat_mul]

/-- Expanding a tensor product that splits on an active subset `S` and stays fixed off `S`. -/
theorem tensorMat_split_active {N n : ℕ} (active : Fin n → Fin N)
    (hact : Function.Injective active)
    (A B : Fin n → Matrix Bool Bool ℂ) (bg : Fin N → Matrix Bool Bool ℂ) :
    tensorMat (fun m ↦
      if h : ∃ t : Fin n, active t = m then A h.choose + B h.choose else bg m) =
      ∑ b : Fin n → Bool, tensorMat (fun m ↦
        if h : ∃ t : Fin n, active t = m then
          (if b h.choose then B h.choose else A h.choose)
        else bg m) := by
  ext y x
  simp only [tensorMat_apply, Matrix.sum_apply]
  let S : Finset (Fin N) := Finset.univ.image active
  have hsplit (f : Fin N → ℂ) :
      ∏ m : Fin N, f m = (∏ m ∈ S, f m) * ∏ m ∈ Sᶜ, f m :=
    (Finset.prod_mul_prod_compl S f).symm
  rw [hsplit]
  have hleft : (∏ m ∈ S,
      (if h : ∃ t : Fin n, active t = m then A h.choose + B h.choose else bg m) (y m) (x m)) =
      ∏ t : Fin n, (A t (y (active t)) (x (active t)) + B t (y (active t)) (x (active t))) := by
    rw [Finset.prod_image (fun a _ b _ hab => hact hab)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hex : ∃ t' : Fin n, active t' = active t := ⟨t, rfl⟩
    rw [dite_eq_left hex, hact hex.choose_spec, Matrix.add_apply]
  have hright : (∏ m ∈ Sᶜ,
      (if h : ∃ t : Fin n, active t = m then A h.choose + B h.choose else bg m) (y m) (x m)) =
      ∏ m ∈ Sᶜ, bg m (y m) (x m) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hnot : ¬∃ t : Fin n, active t = m := by
      rintro ⟨t, rfl⟩
      exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
    rw [dite_eq_right hnot]
  rw [hleft, hright]
  have hprod : (∏ t : Fin n, (A t (y (active t)) (x (active t)) +
      B t (y (active t)) (x (active t)))) =
      ∑ b : Fin n → Bool, ∏ t : Fin n,
        (if b t then B t (y (active t)) (x (active t)) else A t (y (active t)) (x (active t))) := by
    have h1 : (∏ t : Fin n, (A t (y (active t)) (x (active t)) +
        B t (y (active t)) (x (active t)))) =
        ∏ t : Fin n, ∑ c : Bool,
          (if c then B t (y (active t)) (x (active t)) else A t (y (active t)) (x (active t))) :=
      Finset.prod_congr rfl fun t _ => by rw [Fintype.sum_bool]; simp [add_comm]
    rw [h1, Fintype.prod_sum]
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsplit]
  congr 1
  · rw [Finset.prod_image (fun a _ b' _ hab => hact hab)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hex : ∃ t' : Fin n, active t' = active t := ⟨t, rfl⟩
    rw [dite_eq_left hex, hact hex.choose_spec]
    cases b t <;> rfl
  · refine Finset.prod_congr rfl fun m hm => ?_
    have hnot : ¬∃ t : Fin n, active t = m := by
      rintro ⟨t, rfl⟩
      exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
    rw [dite_eq_right hnot]

/-! ### 2. Jordan–Wigner fermionic encoding (Eqs. 14–16) -/

/-- Jordan–Wigner annihilation operator
`a_k = (1/2)(X_k + i Y_k) ⊗ Z_{k+1} ⊗ ⋯ ⊗ Z_{N-1}` (`\label{eq:jw1}`, `main.tex:163`). -/
noncomputable def jwAnnihilate (N : ℕ) (k : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorMat fun m ↦ if m = k then pauliLower else if k < m then Cslib.Quantum.pauliZ else 1

/-- Jordan–Wigner creation operator
`a_k† = (1/2)(X_k - i Y_k) ⊗ Z_{k+1} ⊗ ⋯ ⊗ Z_{N-1}` (`\label{eq:jw2}`, `main.tex:164`). -/
noncomputable def jwCreate (N : ℕ) (k : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorMat fun m ↦ if m = k then pauliRaise else if k < m then Cslib.Quantum.pauliZ else 1

/-- Expansion of `jwAnnihilate` as a `tensorMat`. -/
theorem jwAnnihilate_eq_tensorMat (N : ℕ) (k : Fin N) :
    jwAnnihilate N k =
      tensorMat fun m ↦ if m = k then pauliLower else if k < m then Cslib.Quantum.pauliZ else 1 :=
  by rfl

/-- Expansion of `jwCreate` as a `tensorMat`. -/
theorem jwCreate_eq_tensorMat (N : ℕ) (k : Fin N) :
    jwCreate N k =
      tensorMat fun m ↦ if m = k then pauliRaise else if k < m then Cslib.Quantum.pauliZ else 1 :=
  by rfl

/-- Adjoint of `jwAnnihilate N k` is `jwCreate N k`. -/
theorem jwAnnihilate_conjTranspose (N : ℕ) (k : Fin N) :
    (jwAnnihilate N k)ᴴ = jwCreate N k := by
  rw [jwAnnihilate, tensorMat_conjTranspose, jwCreate]
  congr 1
  funext m
  split_ifs
  · exact pauliLower_conjTranspose
  · exact Cslib.Quantum.pauliZ_isHermitian
  · exact Matrix.conjTranspose_one

private theorem jwAnnihilate_anticomm_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    jwAnnihilate N i * jwAnnihilate N j = -(jwAnnihilate N j * jwAnnihilate N i) := by
  rw [jwAnnihilate, jwAnnihilate, tensorMat_mul, tensorMat_mul]
  have h1 : (fun m ↦ (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1) *
      (if m = j then pauliLower else if j < m then Cslib.Quantum.pauliZ else 1)) =
      Function.update
        (fun m ↦ (if m = j then pauliLower else if j < m then Cslib.Quantum.pauliZ else 1) *
          (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1))
        j ((-1 : ℂ) • (pauliLower * Cslib.Quantum.pauliZ)) := by
    funext m
    by_cases hmj : m = j
    · subst hmj
      simp [ne_of_gt hij, hij, pauliZ_mul_lower, pauliLower_mul_Z]
    · simp only [Function.update_of_ne hmj]
      by_cases hmi : m = i
      · subst hmi; simp [hmj, not_lt.mpr (le_of_lt hij)]
      · split_ifs <;> simp [Cslib.Quantum.pauliZ_mul_self]
  have h2 : Function.update
      (fun m ↦ (if m = j then pauliLower else if j < m then Cslib.Quantum.pauliZ else 1) *
        (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1))
      j (pauliLower * Cslib.Quantum.pauliZ) =
      (fun m ↦ (if m = j then pauliLower else if j < m then Cslib.Quantum.pauliZ else 1) *
        (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1)) := by
    funext m
    by_cases hmj : m = j
    · subst hmj; simp [ne_of_gt hij, hij]
    · simp [hmj]
  rw [h1, tensorMat_update_smul, h2, neg_one_smul]

private theorem jwAnnihilate_create_anticomm_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    jwAnnihilate N i * jwCreate N j = -(jwCreate N j * jwAnnihilate N i) := by
  rw [jwAnnihilate, jwCreate, tensorMat_mul, tensorMat_mul]
  have h1 : (fun m ↦ (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1) *
      (if m = j then pauliRaise else if j < m then Cslib.Quantum.pauliZ else 1)) =
      Function.update
        (fun m ↦ (if m = j then pauliRaise else if j < m then Cslib.Quantum.pauliZ else 1) *
          (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1))
        j ((-1 : ℂ) • (pauliRaise * Cslib.Quantum.pauliZ)) := by
    funext m
    by_cases hmj : m = j
    · subst hmj
      simp [ne_of_gt hij, hij, pauliZ_mul_raise, pauliRaise_mul_Z]
    · simp only [Function.update_of_ne hmj]
      by_cases hmi : m = i
      · subst hmi; simp [hmj, not_lt.mpr (le_of_lt hij)]
      · split_ifs <;> simp [Cslib.Quantum.pauliZ_mul_self]
  have h2 : Function.update
      (fun m ↦ (if m = j then pauliRaise else if j < m then Cslib.Quantum.pauliZ else 1) *
        (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1))
      j (pauliRaise * Cslib.Quantum.pauliZ) =
      (fun m ↦ (if m = j then pauliRaise else if j < m then Cslib.Quantum.pauliZ else 1) *
        (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1)) := by
    funext m
    by_cases hmj : m = j
    · subst hmj; simp [ne_of_gt hij, hij]
    · simp [hmj]
  rw [h1, tensorMat_update_smul, h2, neg_one_smul]

/-- **Jordan–Wigner CAR realization** (`\label{ccr}`, `\label{eq:jw1}`–`\label{eq:jw3}`,
`main.tex:131, 163–165`): the `N`-qubit Jordan–Wigner operators satisfy the canonical
anticommutation relations. -/
noncomputable def jwCAR (N : ℕ) : FermionicCAR (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) N where
  annihilate := jwAnnihilate N
  anticomm_annihilate i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [jwAnnihilate_anticomm_lt hij, neg_add_cancel]
    · have h0 : jwAnnihilate N i * jwAnnihilate N i = 0 := by
        rw [jwAnnihilate, tensorMat_mul]
        ext y x
        rw [tensorMat_apply, Matrix.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauliLower_mul_self])
      rw [h0, add_zero]
    · rw [jwAnnihilate_anticomm_lt hji, add_neg_cancel]
  anticomm_annihilate_create i j := by
    rw [star_eq_conjTranspose, jwAnnihilate_conjTranspose]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right (ne_of_lt hij), jwAnnihilate_create_anticomm_lt hij, neg_add_cancel]
    · rw [ite_eq_left rfl, jwAnnihilate, jwCreate, tensorMat_mul, tensorMat_mul]
      ext y x
      simp only [Matrix.add_apply, tensorMat_apply, Matrix.one_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have htail : ∀ m ∈ Finset.univ.erase i,
          ((if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1) *
            (if m = i then pauliRaise else if i < m then Cslib.Quantum.pauliZ else 1))
            (y m) (x m) = (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
        intro m hm
        have hne : m ≠ i := Finset.ne_of_mem_erase hm
        rw [ite_eq_right hne, ite_eq_right hne]
        by_cases hlt : i < m
        · rw [ite_eq_left hlt, Cslib.Quantum.pauliZ_mul_self]
        · rw [ite_eq_right hlt, one_mul]
      have htail2 : ∀ m ∈ Finset.univ.erase i,
          ((if m = i then pauliRaise else if i < m then Cslib.Quantum.pauliZ else 1) *
            (if m = i then pauliLower else if i < m then Cslib.Quantum.pauliZ else 1))
            (y m) (x m) = (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
        intro m hm
        have hne : m ≠ i := Finset.ne_of_mem_erase hm
        rw [ite_eq_right hne, ite_eq_right hne]
        by_cases hlt : i < m
        · rw [ite_eq_left hlt, Cslib.Quantum.pauliZ_mul_self]
        · rw [ite_eq_right hlt, one_mul]
      rw [Finset.prod_congr rfl htail, Finset.prod_congr rfl htail2, ← add_mul]
      have hhead : ((if i = i then pauliLower else if i < i then Cslib.Quantum.pauliZ else 1) *
          (if i = i then pauliRaise else if i < i then Cslib.Quantum.pauliZ else 1)) (y i) (x i) +
          ((if i = i then pauliRaise else if i < i then Cslib.Quantum.pauliZ else 1) *
          (if i = i then pauliLower else if i < i then Cslib.Quantum.pauliZ else 1)) (y i) (x i) =
          (1 : Matrix Bool Bool ℂ) (y i) (x i) := by
        simp only [↓reduceIte, ← Matrix.add_apply, pauliLower_mul_raise_add]
      rw [hhead]
      have hprod : (1 : Matrix Bool Bool ℂ) (y i) (x i) *
          ∏ m ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (y m) (x m) =
          ∏ m : Fin N, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
        Finset.mul_prod_erase Finset.univ (fun m => (1 : Matrix Bool Bool ℂ) (y m) (x m))
          (Finset.mem_univ i)
      rw [hprod, ← tensorMat_apply, tensorMat_one, Matrix.one_apply]
    · rw [ite_eq_right (ne_of_gt hji)]
      have h := congrArg Matrix.conjTranspose (jwAnnihilate_create_anticomm_lt hji)
      simp only [conjTranspose_mul, conjTranspose_neg, jwAnnihilate_conjTranspose] at h
      have hcr : (jwCreate N i)ᴴ = jwAnnihilate N i := by
        rw [← jwAnnihilate_conjTranspose, conjTranspose_conjTranspose]
      rw [hcr] at h
      rw [h, neg_add_cancel]

/-- `(jwCAR N).annihilate k = jwAnnihilate N k`. -/
theorem jwCAR_annihilate (N : ℕ) (k : Fin N) : (jwCAR N).annihilate k = jwAnnihilate N k := by rfl

/-- `(jwCAR N).create k = jwCreate N k`. -/
theorem jwCAR_create (N : ℕ) (k : Fin N) : (jwCAR N).create k = jwCreate N k := by
  rw [← (jwCAR N).star_annihilate, jwCAR_annihilate, star_eq_conjTranspose,
    jwAnnihilate_conjTranspose]

/-- **Jordan–Wigner number operator identity** (`\label{eq:jw3}`, `main.tex:165`):
`n_k = a_k† a_k = (1/2)(1 - Z_k)`. -/
theorem jwNumber_eq (N : ℕ) (k : Fin N) :
    (jwCAR N).numberOp k = ((1 / 2 : ℂ)) • (1 - pauliZOp k) := by
  rw [(jwCAR N).numberOp_eq, jwCAR_create, jwCAR_annihilate, jwCreate, jwAnnihilate, tensorMat_mul]
  have hfac : (fun m ↦
      (if m = k then pauliRaise else if k < m then Cslib.Quantum.pauliZ else 1) *
      (if m = k then pauliLower else if k < m then Cslib.Quantum.pauliZ else 1)) =
      Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
        (((1 / 2 : ℂ)) • ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ)) := by
    funext m
    by_cases hmk : m = k
    · subst hmk; simp [pauliRaise_mul_lower]
    · simp only [Function.update_of_ne hmk]
      split_ifs <;> simp [Cslib.Quantum.pauliZ_mul_self]
  rw [hfac, tensorMat_update_smul]
  congr 1
  ext y x
  simp only [Matrix.sub_apply, Matrix.one_apply, pauliZOp, singleSiteOp, tensorMat_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.sub_apply]
  have h1 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      (1 : Matrix Bool Bool ℂ) (y k) (x k) *
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
    rw [Finset.mul_prod_erase Finset.univ (fun m => (1 : Matrix Bool Bool ℂ) (y m) (x m))
      (Finset.mem_univ k), ← tensorMat_apply, tensorMat_one]
  have h2 : (∏ m ∈ Finset.univ.erase k,
      Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k Cslib.Quantum.pauliZ m (y m) (x m)) =
      ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
    Finset.prod_congr rfl fun m hm => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have h3 : (∏ m ∈ Finset.univ.erase k,
      Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
        ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ) m (y m) (x m)) =
      ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
    Finset.prod_congr rfl fun m hm => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [h2, h3, ← Matrix.one_apply (i := y) (j := x), h1, sub_mul]

/-- **Counterexample to the literal sign of Eq. (11)** (`\label{eq:cube_identity}`,
`main.tex:142`): on the 2-qubit Jordan–Wigner CAR system with `occ = ![0]`, `vir = ![1]`,
`(A - A†)^3 ≠ A - A†` (since `(A - A†)^3 = -(A - A†)` and `A - A† ≠ 0`). -/
theorem uccGenerator_cube_literal_ne :
    let occ : Fin 1 → Fin 2 := ![0]
    let vir : Fin 1 → Fin 2 := ![1]
    (jwCAR 2).uccGenerator occ vir ^ 3 ≠ (jwCAR 2).uccGenerator occ vir := by
  intro occ vir h
  have hcube : (jwCAR 2).uccGenerator occ vir ^ 3 = -(jwCAR 2).uccGenerator occ vir :=
    (jwCAR 2).uccGenerator_cube (by omega)
      (fun a b _ => Subsingleton.elim a b)
      (fun a b _ => Subsingleton.elim a b)
      (fun a b => by fin_cases a; fin_cases b; decide)
  rw [hcube] at h
  have hgen : (jwCAR 2).uccGenerator occ vir =
      jwCreate 2 1 * jwAnnihilate 2 0 - jwCreate 2 0 * jwAnnihilate 2 1 := by
    rw [(jwCAR 2).uccGenerator_eq, (jwCAR 2).star_excitationOp, (jwCAR 2).excitationOp_eq,
      (jwCAR 2).excitationOp_eq, (jwCAR 2).createProd_eq_list_prod,
      (jwCAR 2).createProd_eq_list_prod, (jwCAR 2).annihilateProd_eq_list_prod,
      (jwCAR 2).annihilateProd_eq_list_prod]
    simp [occ, vir, jwCAR_create, jwCAR_annihilate]
  have hentry := congrFun (congrFun h (fun i => if i = 1 then true else false))
    (fun i => if i = 0 then true else false)
  have hval : (jwCAR 2).uccGenerator occ vir
      (fun i => if i = 1 then true else false) (fun i => if i = 0 then true else false) = 1 := by
    rw [hgen]
    simp only [jwCreate, jwAnnihilate, tensorMat_mul, Matrix.sub_apply, tensorMat_apply,
      Fin.prod_univ_two]
    simp [pauliRaise_mul_Z, pauliRaise_apply, pauliLower_apply]
  rw [Matrix.neg_apply, hval] at hentry
  norm_num at hentry

end Papers.arxiv_2302_08679
