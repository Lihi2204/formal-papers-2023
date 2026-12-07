module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Dobes, Naihuan Jing, "Qubits as
   Hypermatrices and Entanglement", arXiv:2312.06944 (v3), https://arxiv.org/abs/2312.06944,
   DOI: https://doi.org/10.1088/1402-4896/ad3989. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HigherOrderSVD.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Qubits as Hypermatrices and Local Unitary Equivalence

This module formalizes Section 3 of Isaac Dobes and Naihuan Jing, *"Qubits as Hypermatrices and
Entanglement"* (`arXiv:2312.06944v3`), establishing the correspondence between pure $n$-qubit
quantum states and $2 \times \cdots \times 2$ complex cuboid hypermatrices, local unitary (LU)
equivalence under $SU(2)^n$, HOSVD invariance under LU equivalence, the counterexample and sharp
repairs to mode-permutation LU invariance, and the three-qubit classification example.

## Main declarations

* `Papers.arxiv_2312_06944.QubitStateSpace`, `Papers.arxiv_2312_06944.IsPureQubitState`,
  `Papers.arxiv_2312_06944.isPureQubitState_permute`,
  `Papers.arxiv_2312_06944.qubitSpaceEquiv`, `Papers.arxiv_2312_06944.ket1`,
  `Papers.arxiv_2312_06944.compBasisKet`: the $n$-qubit state space
  $\ell^2(\mathrm{Fin}\,n \to \mathrm{Fin}\,2, \mathbb{C})$, normalized pure states,
  mode-permutation purity preservation, isometric identification with
  `QuantumInformation.QubitSpace`, and computational basis kets.
* `Papers.arxiv_2312_06944.lexEquiv`, `Papers.arxiv_2312_06944.lexEquiv_lt_iff`,
  `Papers.arxiv_2312_06944.ketLexEquiv`: big-endian lexicographic ordering of binary strings
  and the induced unitary flattening $|\psi\rangle \in \mathbb{C}^{2^n}$.
* `Papers.arxiv_2312_06944.toHypermatrix`, `Papers.arxiv_2312_06944.toHypermatrixEquiv`,
  `Papers.arxiv_2312_06944.toHypermatrix_eq_sum_outerProd`,
  `Papers.arxiv_2312_06944.sum_norm_sq_toHypermatrix_eq_one`: the correspondence
  $\psi \mapsto \widehat{\psi}$ between $n$-qubit states and $2 \times \cdots \times 2$
  hypermatrices, outer-product expansion, and unit Frobenius norm.
* `Papers.arxiv_2312_06944.kronProdMatrix`, `Papers.arxiv_2312_06944.AreLUEquivalentStates`,
  `Papers.arxiv_2312_06944.AreLUEquivalentHypermatrices`,
  `Papers.arxiv_2312_06944.areLUEquivalentStates_iff_areLUEquivalentHypermatrices`,
  `Papers.arxiv_2312_06944.isHOSVD_of_luEquivalent`,
  `Papers.arxiv_2312_06944.areLUEquivalentHypermatrices_of_shared_core`,
  `Papers.arxiv_2312_06944.areLUEquivalentStates_of_shared_core`,
  `Papers.arxiv_2312_06944.modeSliceNorm_eq_of_luEquivalent`: Kronecker product action of
  $SU(2)^n$, equivalence of state LU equivalence and hypermatrix multilinear LU equivalence, and
  invariance of HOSVD core tensors and mode singular values.
* `Papers.arxiv_2312_06944.counterexampleStateThree`,
  `Papers.arxiv_2312_06944.not_areLUEquivalentHypermatrices_permute_counterexample`,
  `Papers.arxiv_2312_06944.not_areLUEquivalentStates_permute_counterexample`,
  `Papers.arxiv_2312_06944.isHOSVD_permute_of_isHOSVD`,
  `Papers.arxiv_2312_06944.areLUEquivalentHypermatrices_permute_of_core_invariant`,
  `Papers.arxiv_2312_06944.areLUEquivalentStates_permute_of_core_invariant`,
  `Papers.arxiv_2312_06944.areLUEquivalentHypermatrices_permute_of_le_two`,
  `Papers.arxiv_2312_06944.areLUEquivalentStates_permute_of_le_two`: counterexample to
  unconditional $\pi$-transpose LU invariance and sharp repaired theorems (HOSVD equivariance,
  LU invariance under $\pi$-invariant core tensors, and unconditional LU invariance for $n \le 2$).
* `Papers.arxiv_2312_06944.examplePsi`, `Papers.arxiv_2312_06944.examplePhi`,
  `Papers.arxiv_2312_06944.examplePsi_swap02_eq`, `Papers.arxiv_2312_06944.examplePsi_cycle_eq`,
  `Papers.arxiv_2312_06944.not_areLUEquivalentStates_examplePsi_examplePhi`,
  `Papers.arxiv_2312_06944.areLUEquivalentStates_examplePsi_swap02`,
  `Papers.arxiv_2312_06944.not_exists_shared_core_examplePsi_cycle`,
  `Papers.arxiv_2312_06944.not_areLUEquivalentStates_examplePsi_cycle`: three-qubit example
  comparing $\psi$, $\varphi$, $\psi^{(13)}$, and $\psi^{(123)}$.

## Source correspondence

Corresponds to Section 3 of `arXiv:2312.06944v3`:
* Equations (3.1)–(3.6): `QubitStateSpace`, `IsPureQubitState`, `isPureQubitState_permute`,
  `lexEquiv`, `ketLexEquiv`, `toHypermatrix`, `toHypermatrixEquiv`,
  `toHypermatrix_eq_sum_outerProd`, `sum_norm_sq_toHypermatrix_eq_one`,
  `AreLUEquivalentHypermatrices`.
* Lemma `\label{l:LU}`: `areLUEquivalentStates_iff_areLUEquivalentHypermatrices`.
* Equations (3.10)–(3.11) and shared-core LU equivalence: `isHOSVD_of_luEquivalent`,
  `areLUEquivalentHypermatrices_of_shared_core`, `areLUEquivalentStates_of_shared_core`,
  `modeSliceNorm_eq_of_luEquivalent`.
* Theorem (mode-permutation LU invariance, lines 211–228): disproved by
  `not_areLUEquivalentStates_permute_counterexample`; repaired by `isHOSVD_permute_of_isHOSVD`,
  `areLUEquivalentHypermatrices_permute_of_core_invariant`,
  `areLUEquivalentStates_permute_of_core_invariant`,
  `areLUEquivalentHypermatrices_permute_of_le_two`, and
  `areLUEquivalentStates_permute_of_le_two`.
* Example (lines 229–290): `examplePsi`, `examplePhi`, `examplePsi_swap02_eq`,
  `examplePsi_cycle_eq`, `not_areLUEquivalentStates_examplePsi_examplePhi`,
  `areLUEquivalentStates_examplePsi_swap02`, `not_exists_shared_core_examplePsi_cycle`,
  `not_areLUEquivalentStates_examplePsi_cycle`.

## Formalization Notes

* **Mode-permutation LU invariance (Section 3, lines 211–228)**: The claim that $\widehat{\psi}$
  and $\widehat{\psi}^{\pi}$ are LU equivalent for every pure $n$-qubit state $\psi$ and every
  $\pi \in S_n$ is false for $n \ge 3$: permuting the modes of $\widehat{\psi}$ permutes the
  modes of the HOSVD core tensor $\Sigma$ to $\Sigma^{\pi}$ rather than multiplying the mode
  unitary factors by permutation matrices. The state $\frac{1}{\sqrt{2}}(|000\rangle + |011\rangle)$
  with $\pi = (0\,1)$ provides an explicit counterexample (`counterexampleStateThree`), and the
  result holds once $\Sigma^{\pi} = \Sigma$ or $n \le 2$.
* **Three-qubit cycle in Example (Section 3, lines 252–270)**: The three-qubit state $\psi^{\pi_2}$
  does not share the same HOSVD core tensor as $\psi$ and is not LU equivalent to $\psi$, since
  qubit $2$ in $\psi^{\pi_2}$ is unentangled (mode-$2$ unfolding Gram determinant $0 \ne 1/8$).
-/

@[expose] public section

namespace Papers.arxiv_2312_06944

open PaperLib
open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Qubit state space and pure states -/

section QubitStates

/-- The $n$-qubit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{Fin}\,2, \mathbb{C})$. -/
abbrev QubitStateSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Fin 2)

/-- A vector $\psi \in \mathrm{QubitStateSpace}\,n$ is a pure $n$-qubit state if $\|\psi\| = 1$.
-/
def IsPureQubitState {n : ℕ} (ψ : QubitStateSpace n) : Prop :=
  QuantumInformation.IsNormalizedState ψ

/-- Definitional expansion of `IsPureQubitState`. -/
theorem isPureQubitState_def {n : ℕ} (ψ : QubitStateSpace n) :
    IsPureQubitState ψ ↔ QuantumInformation.IsNormalizedState ψ :=
  Iff.rfl

/-- Characterization of `IsPureQubitState` in terms of the Euclidean norm $\|\psi\| = 1$. -/
theorem isPureQubitState_iff {n : ℕ} (ψ : QubitStateSpace n) :
    IsPureQubitState ψ ↔ ‖ψ‖ = 1 :=
  QuantumInformation.isNormalizedState_iff ψ

/-- Characterization of `IsPureQubitState` as $\sum_{i} \|\psi_i\|^2 = 1$. -/
theorem isPureQubitState_iff_sum_norm_sq {n : ℕ} (ψ : QubitStateSpace n) :
    IsPureQubitState ψ ↔ (∑ i : Fin n → Fin 2, ‖ψ.ofLp i‖ ^ 2) = 1 := by
  have hsq : ‖ψ‖ = 1 ↔ ‖ψ‖ ^ 2 = 1 ^ 2 := (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).symm
  rw [isPureQubitState_iff, hsq, one_pow, EuclideanSpace.norm_sq_eq]

/-- Linear isometric equivalence between `QubitStateSpace n` and `QuantumInformation.QubitSpace n`.
-/
noncomputable def qubitSpaceEquiv (n : ℕ) :
    QubitStateSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun k ↦ if x k then 1 else 0))
  invFun φ := WithLp.toLp 2 (fun i ↦ φ.ofLp (fun k ↦ if i k = 0 then false else true))
  left_inv ψ := by
    rw [PiLp.ext_iff]
    intro i
    change ψ.ofLp (fun k ↦ if (if i k = 0 then false else true) then 1 else 0) = ψ.ofLp i
    have hf : (fun k ↦ if (if i k = 0 then false else true) then (1 : Fin 2) else 0) = i := by
      funext k
      generalize h : i k = b
      fin_cases b <;> simp
    rw [hf]
  right_inv φ := by
    rw [PiLp.ext_iff]
    intro x
    change φ.ofLp (fun k ↦ if (if x k then (1 : Fin 2) else 0) = 0 then false else true) =
      φ.ofLp x
    have hf : (fun k ↦ if (if x k then (1 : Fin 2) else 0) = 0 then false else true) = x := by
      funext k
      cases h : x k <;> simp
    rw [hf]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change (∑ x : Fin n → Bool, ‖ψ.ofLp (fun k ↦ if x k then 1 else 0)‖ ^ 2) =
      ∑ i : Fin n → Fin 2, ‖ψ.ofLp i‖ ^ 2
    let bEquiv : Bool ≃ Fin 2 :=
      ⟨fun b ↦ if b then 1 else 0, fun i ↦ if i = 0 then false else true,
        fun b ↦ by cases b <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    let e : (Fin n → Bool) ≃ (Fin n → Fin 2) := Equiv.piCongrRight (fun _ ↦ bEquiv)
    exact e.sum_comp (fun i ↦ ‖ψ.ofLp i‖ ^ 2)

/-- `qubitSpaceEquiv n` preserves normalized states. -/
theorem isNormalizedState_qubitSpaceEquiv {n : ℕ} (ψ : QubitStateSpace n) :
    QuantumInformation.IsNormalizedState (qubitSpaceEquiv n ψ) ↔ IsPureQubitState ψ := by
  rw [QuantumInformation.isNormalizedState_iff, isPureQubitState_iff,
    LinearIsometryEquiv.norm_map]

/-- Single-qubit computational basis vector $|b\rangle \in \mathbb{C}^2$ for
$b \in \mathrm{Fin}\,2$. -/
def ket1 (b : Fin 2) : Fin 2 → ℂ :=
  Pi.single b 1

/-- Coordinate evaluation of the single-qubit computational basis vector `ket1`. -/
@[simp, grind =]
theorem ket1_apply (b c : Fin 2) : ket1 b c = if c = b then 1 else 0 :=
  Pi.single_apply b (1 : ℂ) c

/-- Multi-qubit computational basis state $|i\rangle \in \mathrm{QubitStateSpace}\,n$ for
$i : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$. -/
noncomputable def compBasisKet {n : ℕ} (i : Fin n → Fin 2) : QubitStateSpace n :=
  EuclideanSpace.single i 1

/-- Definitional expansion of `compBasisKet`. -/
theorem compBasisKet_def {n : ℕ} (i : Fin n → Fin 2) :
    compBasisKet i = EuclideanSpace.single i 1 :=
  rfl

/-- Coordinate evaluation of `compBasisKet`. -/
@[simp, grind =]
theorem compBasisKet_apply {n : ℕ} (i j : Fin n → Fin 2) :
    (compBasisKet i).ofLp j = if j = i then 1 else 0 := by
  simp [compBasisKet_def]

end QubitStates

/-! ### 2. Big-endian lexicographic order and state vector flattening -/

section LexicographicOrder

/-- Big-endian lexicographic bijection `(Fin n → Fin 2) ≃ Fin (2 ^ n)`. -/
def lexEquiv : (n : ℕ) → (Fin n → Fin 2) ≃ Fin (2 ^ n)
  | 0 => (Equiv.ofUnique (Fin 0 → Fin 2) (Fin 1)).trans (finCongr (pow_zero 2).symm)
  | n + 1 =>
      (Fin.consEquiv (fun _ ↦ Fin 2)).symm.trans
        ((Equiv.prodCongrRight (fun _ ↦ lexEquiv n)).trans
          (finProdFinEquiv.trans (finCongr (by ring))))

/-- Evaluation of `lexEquiv 0` on the unique empty binary string. -/
theorem lexEquiv_zero_apply (a : Fin 0 → Fin 2) : lexEquiv 0 a = 0 :=
  rfl

/-- Big-endian recursive arithmetic formula for `lexEquiv (n + 1)`. -/
theorem lexEquiv_succ_val {n : ℕ} (a : Fin (n + 1) → Fin 2) :
    (lexEquiv (n + 1) a : ℕ) = (a 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail a) : ℕ) := by
  simp [lexEquiv, finProdFinEquiv]
  ring

/-- `lexEquiv n` strictly preserves the big-endian lexicographic order on binary strings. -/
theorem lexEquiv_lt_iff {n : ℕ} (a b : Fin n → Fin 2) :
    lexEquiv n a < lexEquiv n b ↔ ∃ k : Fin n, (∀ j < k, a j = b j) ∧ a k < b k := by
  induction n with
  | zero =>
      have hab : a = b := funext fun k ↦ Fin.elim0 k
      subst hab
      simp
  | succ n ih =>
      rw [Fin.lt_def, lexEquiv_succ_val, lexEquiv_succ_val]
      rcases lt_trichotomy (a 0) (b 0) with hlt | heq | hgt
      · have ha_lt : (lexEquiv n (Fin.tail a) : ℕ) < 2 ^ n := (lexEquiv n (Fin.tail a)).isLt
        have hmul : (a 0 : ℕ) * 2 ^ n + 2 ^ n ≤ (b 0 : ℕ) * 2 ^ n := by
          simpa [Nat.add_mul, one_mul] using
            Nat.mul_le_mul_right (2 ^ n) (hlt : (a 0 : ℕ) + 1 ≤ b 0)
        have hval : (a 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail a) : ℕ) <
            (b 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail b) : ℕ) := by
          omega
        refine ⟨fun _ ↦ ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hlt⟩, fun _ ↦ hval⟩
      · have htail : (lexEquiv n (Fin.tail a) : ℕ) < (lexEquiv n (Fin.tail b) : ℕ) ↔
            ∃ k : Fin n, (∀ j < k, Fin.tail a j = Fin.tail b j) ∧ Fin.tail a k < Fin.tail b k :=
          Fin.lt_def.symm.trans (ih (Fin.tail a) (Fin.tail b))
        rw [heq, Nat.add_lt_add_iff_left, htail, Fin.exists_fin_succ]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk1, hk2⟩
          refine Or.inr ⟨k, fun j hj ↦ ?_, hk2⟩
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact heq
          · exact hk1 j' (Fin.succ_lt_succ_iff.mp hj)
        · rintro (h0 | ⟨k, hk1, hk2⟩)
          · exact absurd heq (ne_of_lt h0.2)
          · exact ⟨k, fun j hj ↦ hk1 j.succ (Fin.succ_lt_succ_iff.mpr hj), hk2⟩
      · have hb_lt : (lexEquiv n (Fin.tail b) : ℕ) < 2 ^ n := (lexEquiv n (Fin.tail b)).isLt
        have hmul : (b 0 : ℕ) * 2 ^ n + 2 ^ n ≤ (a 0 : ℕ) * 2 ^ n := by
          simpa [Nat.add_mul, one_mul] using
            Nat.mul_le_mul_right (2 ^ n) (hgt : (b 0 : ℕ) + 1 ≤ a 0)
        have hval : ¬ ((a 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail a) : ℕ) <
            (b 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail b) : ℕ)) := by
          omega
        refine ⟨fun h ↦ absurd h hval, ?_⟩
        rintro ⟨k, hk1, hk2⟩
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · exact absurd hgt (not_lt_of_gt hk2)
        · exact absurd (hk1 0 (Fin.succ_pos k')) (ne_of_gt hgt)

/-- Linear isometric equivalence flattening `QubitStateSpace n` into
`EuclideanSpace ℂ (Fin (2 ^ n))` in big-endian lexicographic order. -/
noncomputable def ketLexEquiv (n : ℕ) :
    QubitStateSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) where
  toFun ψ := WithLp.toLp 2 (fun j ↦ ψ.ofLp ((lexEquiv n).symm j))
  invFun v := WithLp.toLp 2 (fun i ↦ v.ofLp (lexEquiv n i))
  left_inv ψ := by ext i; simp
  right_inv v := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change (∑ x : Fin (2 ^ n), ‖ψ.ofLp ((lexEquiv n).symm x)‖ ^ 2) =
      ∑ i : Fin n → Fin 2, ‖ψ.ofLp i‖ ^ 2
    exact (lexEquiv n).symm.sum_comp (fun i ↦ ‖ψ.ofLp i‖ ^ 2)

/-- Coordinate evaluation of `ketLexEquiv n`. -/
@[simp, grind =]
theorem ketLexEquiv_apply {n : ℕ} (ψ : QubitStateSpace n) (j : Fin (2 ^ n)) :
    (ketLexEquiv n ψ).ofLp j = ψ.ofLp ((lexEquiv n).symm j) :=
  rfl

/-- Coordinate evaluation of `(ketLexEquiv n).symm`. -/
@[simp, grind =]
theorem ketLexEquiv_symm_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin (2 ^ n)))
    (i : Fin n → Fin 2) :
    ((ketLexEquiv n).symm v).ofLp i = v.ofLp (lexEquiv n i) :=
  rfl

end LexicographicOrder

/-! ### 3. Hypermatrix correspondence and outer-product expansion -/

section HypermatrixCorrespondence

/-- The order-$n$ cuboid hypermatrix $\widehat{\psi} \in \mathbb{C}^{2 \times \cdots \times 2}$
associated with an $n$-qubit state $\psi$. -/
def toHypermatrix {n : ℕ} (ψ : QubitStateSpace n) : (Fin n → Fin 2) → ℂ :=
  fun i ↦ ψ.ofLp i

/-- Definitional expansion of `toHypermatrix`. -/
theorem toHypermatrix_def {n : ℕ} (ψ : QubitStateSpace n) :
    toHypermatrix ψ = fun i ↦ ψ.ofLp i :=
  rfl

/-- Coordinate evaluation of `toHypermatrix`. -/
@[simp, grind =]
theorem toHypermatrix_apply {n : ℕ} (ψ : QubitStateSpace n) (i : Fin n → Fin 2) :
    toHypermatrix ψ i = ψ.ofLp i :=
  rfl

/-- Linear isomorphism between `QubitStateSpace n` and the space of order-$n$ cuboid complex
hypermatrices `(Fin n → Fin 2) → ℂ`. -/
def toHypermatrixEquiv (n : ℕ) : QubitStateSpace n ≃ₗ[ℂ] ((Fin n → Fin 2) → ℂ) where
  toFun := toHypermatrix
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `toHypermatrixEquiv`. -/
@[simp, grind =]
theorem toHypermatrixEquiv_apply {n : ℕ} (ψ : QubitStateSpace n) :
    toHypermatrixEquiv n ψ = toHypermatrix ψ :=
  rfl

/-- Coordinate evaluation of `(toHypermatrixEquiv n).symm`. -/
@[simp, grind =]
theorem toHypermatrixEquiv_symm_apply {n : ℕ} (H : (Fin n → Fin 2) → ℂ)
    (i : Fin n → Fin 2) :
    ((toHypermatrixEquiv n).symm H).ofLp i = H i :=
  rfl

/-- Outer-product expansion of the hypermatrix $\widehat{\psi}$:
$\widehat{\psi} = \sum_{i} \psi_i \, |i_1\rangle \circ \cdots \circ |i_n\rangle$. -/
theorem toHypermatrix_eq_sum_outerProd {n : ℕ} (ψ : QubitStateSpace n) :
    toHypermatrix ψ =
      ∑ i : Fin n → Fin 2, ψ.ofLp i • Matrix.outerProd (fun k ↦ ket1 (i k)) := by
  ext j
  simp only [toHypermatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket1,
    Matrix.outerProd_single_one, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- The squared Frobenius norm of $\widehat{\psi}$ equals $1$ whenever $\psi$ is a pure state. -/
theorem sum_norm_sq_toHypermatrix_eq_one {n : ℕ} {ψ : QubitStateSpace n}
    (hψ : IsPureQubitState ψ) :
    (∑ i : Fin n → Fin 2, ‖toHypermatrix ψ i‖ ^ 2) = 1 :=
  (isPureQubitState_iff_sum_norm_sq ψ).mp hψ

end HypermatrixCorrespondence

/-! ### 4. Kronecker product action of $SU(2)^n$ and LU equivalence -/

section LUEquivalence

/-- Iterated Kronecker product matrix $U_0 \otimes U_1 \otimes \cdots \otimes U_{n-1}$ of size
$2^n \times 2^n$ ordered consistently with `lexEquiv n`. -/
def kronProdMatrix :
    {n : ℕ} → (Fin n → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _ => 1
  | n + 1, U =>
      ((U 0) ⊗ₖ kronProdMatrix (fun k ↦ U k.succ)).submatrix
        (finProdFinEquiv.symm ∘ Fin.cast (by ring))
        (finProdFinEquiv.symm ∘ Fin.cast (by ring))

/-- Entrywise identification of `kronProdMatrix U` in lexicographic coordinates with
`Matrix.modeKronOp U`. -/
theorem kronProdMatrix_apply_lexEquiv {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin n → Fin 2) :
    kronProdMatrix U (lexEquiv n i) (lexEquiv n j) = Matrix.modeKronOp U i j := by
  induction n with
  | zero =>
      have hi : i = j := funext fun k ↦ Fin.elim0 k
      subst hi
      simp [kronProdMatrix, Matrix.modeKronOp_apply]
  | succ n ih =>
      have hcast : ∀ a : Fin (n + 1) → Fin 2,
          Fin.cast (by ring : 2 ^ (n + 1) = 2 * 2 ^ n) (lexEquiv (n + 1) a) =
            finProdFinEquiv (a 0, lexEquiv n (Fin.tail a)) := fun a ↦ by
        ext
        simp [lexEquiv_succ_val, finProdFinEquiv]
        ring
      simp only [kronProdMatrix, Matrix.submatrix_apply, Function.comp_apply, hcast,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, ih (fun k ↦ U k.succ),
        Matrix.modeKronOp_apply, Fin.prod_univ_succ]
      rfl

/-- Mixed-product property for `kronProdMatrix`. -/
theorem kronProdMatrix_mul {n : ℕ} (U V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    kronProdMatrix U * kronProdMatrix V = kronProdMatrix (fun k ↦ U k * V k) := by
  ext p q
  obtain ⟨i, rfl⟩ := (lexEquiv n).surjective p
  obtain ⟨j, rfl⟩ := (lexEquiv n).surjective q
  rw [Matrix.mul_apply, ← (lexEquiv n).sum_comp]
  simp_rw [kronProdMatrix_apply_lexEquiv]
  have hmul := congr_fun (congr_fun (Matrix.modeKronOp_mul U V) i) j
  simpa [Matrix.mul_apply] using hmul

/-- The Kronecker product of $2 \times 2$ identity matrices is the $2^n \times 2^n$ identity. -/
theorem kronProdMatrix_one {n : ℕ} :
    kronProdMatrix (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext p q
  obtain ⟨i, rfl⟩ := (lexEquiv n).surjective p
  obtain ⟨j, rfl⟩ := (lexEquiv n).surjective q
  rw [kronProdMatrix_apply_lexEquiv, Matrix.modeKronOp_one, Matrix.one_apply, Matrix.one_apply]
  simp [(lexEquiv n).apply_eq_iff_eq]

/-- Conjugate transpose distributes across `kronProdMatrix`. -/
theorem conjTranspose_kronProdMatrix {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (kronProdMatrix U)ᴴ = kronProdMatrix (fun k ↦ (U k)ᴴ) := by
  ext p q
  obtain ⟨i, rfl⟩ := (lexEquiv n).surjective p
  obtain ⟨j, rfl⟩ := (lexEquiv n).surjective q
  rw [Matrix.conjTranspose_apply, kronProdMatrix_apply_lexEquiv, kronProdMatrix_apply_lexEquiv]
  have hct := congr_fun (congr_fun (Matrix.conjTranspose_modeKronOp U) i) j
  simp [Matrix.conjTranspose_apply] at hct ⊢

private lemma kronProdMatrix_det_eq_one {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ k : Fin n, (U k).det = 1) :
    (kronProdMatrix U).det = 1 := by
  induction n with
  | zero =>
      simp [kronProdMatrix]
  | succ n ih =>
      simp only [kronProdMatrix]
      let e : Fin (2 ^ (n + 1)) ≃ Fin 2 × Fin (2 ^ n) :=
        (finCongr (by ring : 2 ^ (n + 1) = 2 * 2 ^ n)).trans finProdFinEquiv.symm
      have he : (finProdFinEquiv.symm ∘ Fin.cast (by ring : 2 ^ (n + 1) = 2 * 2 ^ n)) = e := rfl
      rw [he, Matrix.det_submatrix_equiv_self e, Matrix.det_kronecker, hU 0,
        ih (fun k ↦ U k.succ) (fun k ↦ hU k.succ), one_pow, one_pow, mul_one]

/-- The Kronecker product of matrices in $SU(2)$ lies in $SU(2^n)$. -/
theorem kronProdMatrix_mem_specialUnitaryGroup {n : ℕ}
    (U : Fin n → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    kronProdMatrix (fun k ↦ (U k : Matrix (Fin 2) (Fin 2) ℂ)) ∈
      Matrix.specialUnitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, kronProdMatrix_det_eq_one _ fun k ↦
    (Matrix.mem_specialUnitaryGroup_iff.mp (U k).2).2⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kronProdMatrix,
    kronProdMatrix_mul]
  have hmul : (fun k ↦ (U k : Matrix (Fin 2) (Fin 2) ℂ) *
      (U k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = fun _ ↦ 1 := funext fun k ↦ by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (U k).2).1
  rw [hmul, kronProdMatrix_one]

/-- Two $n$-qubit states $\psi$ and $\varphi$ are locally unitarily (LU) equivalent if there exist
$U_1, \dots, U_n \in SU(2)$ such that
$|\varphi\rangle = (U_1 \otimes \cdots \otimes U_n)|\psi\rangle$. -/
def AreLUEquivalentStates {n : ℕ} (ψ φ : QubitStateSpace n) : Prop :=
  ∃ U : Fin n → Matrix.specialUnitaryGroup (Fin 2) ℂ,
    (ketLexEquiv n φ).ofLp =
      kronProdMatrix (fun k ↦ (U k : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (ketLexEquiv n ψ).ofLp

/-- Two order-$n$ cuboid hypermatrices $H$ and $K$ are locally unitarily (LU) equivalent if there
exist $U_1, \dots, U_n \in SU(2)$ such that $K = (U_1, \dots, U_n) * H$. -/
def AreLUEquivalentHypermatrices {n : ℕ} (H K : (Fin n → Fin 2) → ℂ) : Prop :=
  ∃ U : Fin n → Matrix.specialUnitaryGroup (Fin 2) ℂ,
    K = Matrix.multilinearContract (fun k ↦ (U k : Matrix (Fin 2) (Fin 2) ℂ)) H

private def conjTransposeSU {m : ℕ} (U : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    Matrix.specialUnitaryGroup (Fin m) ℂ :=
  ⟨(U : Matrix (Fin m) (Fin m) ℂ)ᴴ, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    have hU := Matrix.mem_specialUnitaryGroup_iff.mp U.2
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
    · rw [Matrix.det_conjTranspose, hU.2, star_one]⟩

private def mulSU {m : ℕ} (U V : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    Matrix.specialUnitaryGroup (Fin m) ℂ :=
  ⟨(U : Matrix (Fin m) (Fin m) ℂ) * (V : Matrix (Fin m) (Fin m) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    have hU := Matrix.mem_specialUnitaryGroup_iff.mp U.2
    have hV := Matrix.mem_specialUnitaryGroup_iff.mp V.2
    refine ⟨?_, ?_⟩
    · exact Submonoid.mul_mem _ hU.1 hV.1
    · rw [Matrix.det_mul, hU.2, hV.2, mul_one]⟩

/-- Reflexivity of `AreLUEquivalentHypermatrices`. -/
theorem AreLUEquivalentHypermatrices.refl {n : ℕ} (H : (Fin n → Fin 2) → ℂ) :
    AreLUEquivalentHypermatrices H H :=
  ⟨fun _ ↦ 1, (Matrix.multilinearContract_one H).symm⟩

/-- Symmetry of `AreLUEquivalentHypermatrices`. -/
theorem AreLUEquivalentHypermatrices.symm {n : ℕ} {H K : (Fin n → Fin 2) → ℂ}
    (h : AreLUEquivalentHypermatrices H K) :
    AreLUEquivalentHypermatrices K H := by
  rcases h with ⟨U, rfl⟩
  refine ⟨fun k ↦ conjTransposeSU (U k), ?_⟩
  rw [Matrix.multilinearContract_multilinearContract]
  have h1 : (fun k ↦ (conjTransposeSU (U k) : Matrix (Fin 2) (Fin 2) ℂ) *
      (U k : Matrix (Fin 2) (Fin 2) ℂ)) = fun _ ↦ 1 := funext fun k ↦ by
    simpa [conjTransposeSU, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (U k).2).1
  rw [h1, Matrix.multilinearContract_one]

/-- Transitivity of `AreLUEquivalentHypermatrices`. -/
theorem AreLUEquivalentHypermatrices.trans {n : ℕ} {H₁ H₂ H₃ : (Fin n → Fin 2) → ℂ}
    (h₁₂ : AreLUEquivalentHypermatrices H₁ H₂) (h₂₃ : AreLUEquivalentHypermatrices H₂ H₃) :
    AreLUEquivalentHypermatrices H₁ H₃ := by
  rcases h₁₂ with ⟨U, rfl⟩
  rcases h₂₃ with ⟨V, rfl⟩
  refine ⟨fun k ↦ mulSU (V k) (U k), ?_⟩
  rw [Matrix.multilinearContract_multilinearContract]
  rfl

private lemma ketLexEquiv_kronProdMatrix_mulVec {n : ℕ}
    (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitStateSpace n) (i : Fin n → Fin 2) :
    (kronProdMatrix M *ᵥ (ketLexEquiv n ψ).ofLp) (lexEquiv n i) =
      Matrix.multilinearContract M (toHypermatrix ψ) i := by
  rw [Matrix.mulVec, dotProduct, ← (lexEquiv n).sum_comp, Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kronProdMatrix_apply_lexEquiv, Matrix.modeKronOp_apply, ketLexEquiv_apply,
    Equiv.symm_apply_apply, toHypermatrix_apply]

/-- Two pure or general $n$-qubit states are LU equivalent if and only if their corresponding
hypermatrices are LU equivalent. -/
theorem areLUEquivalentStates_iff_areLUEquivalentHypermatrices {n : ℕ}
    (ψ φ : QubitStateSpace n) :
    AreLUEquivalentStates ψ φ ↔
      AreLUEquivalentHypermatrices (toHypermatrix ψ) (toHypermatrix φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    refine ⟨U, funext fun i ↦ ?_⟩
    have hi := congr_fun hU (lexEquiv n i)
    rw [ketLexEquiv_apply, Equiv.symm_apply_apply, ← toHypermatrix_apply] at hi
    exact hi.trans (ketLexEquiv_kronProdMatrix_mulVec _ ψ i)
  · rintro ⟨U, hU⟩
    refine ⟨U, funext fun p ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (lexEquiv n).surjective p
    rw [ketLexEquiv_apply, Equiv.symm_apply_apply, ← toHypermatrix_apply,
      ketLexEquiv_kronProdMatrix_mulVec]
    exact congr_fun hU i

/-- Reflexivity of `AreLUEquivalentStates`. -/
theorem AreLUEquivalentStates.refl {n : ℕ} (ψ : QubitStateSpace n) :
    AreLUEquivalentStates ψ ψ :=
  (areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ ψ).mpr
    (AreLUEquivalentHypermatrices.refl (toHypermatrix ψ))

/-- Symmetry of `AreLUEquivalentStates`. -/
theorem AreLUEquivalentStates.symm {n : ℕ} {ψ φ : QubitStateSpace n}
    (h : AreLUEquivalentStates ψ φ) :
    AreLUEquivalentStates φ ψ :=
  (areLUEquivalentStates_iff_areLUEquivalentHypermatrices φ ψ).mpr
    ((areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ φ).mp h).symm

/-- Transitivity of `AreLUEquivalentStates`. -/
theorem AreLUEquivalentStates.trans {n : ℕ} {ψ₁ ψ₂ ψ₃ : QubitStateSpace n}
    (h₁₂ : AreLUEquivalentStates ψ₁ ψ₂) (h₂₃ : AreLUEquivalentStates ψ₂ ψ₃) :
    AreLUEquivalentStates ψ₁ ψ₃ :=
  (areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ₁ ψ₃).mpr
    (((areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ₁ ψ₂).mp h₁₂).trans
      ((areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ₂ ψ₃).mp h₂₃))

/-- LU-equivalent hypermatrices admit an HOSVD with the exact same core tensor. -/
theorem isHOSVD_of_luEquivalent {n : ℕ} {H K : (Fin n → Fin 2) → ℂ}
    {V : Fin n → Matrix.unitaryGroup (Fin 2) ℂ} {S : (Fin n → Fin 2) → ℂ}
    (hLU : AreLUEquivalentHypermatrices H K) (hHOSVD : Matrix.IsHOSVD H V S) :
    ∃ W : Fin n → Matrix.unitaryGroup (Fin 2) ℂ, Matrix.IsHOSVD K W S := by
  rcases hLU with ⟨U, rfl⟩
  let U' : Fin n → Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k ↦ ⟨U k, (Matrix.mem_specialUnitaryGroup_iff.mp (U k).2).1⟩
  exact ⟨fun k ↦ U' k * V k, Matrix.isHOSVD_multilinearContract_unitary U' hHOSVD⟩

/-- LU-equivalent hypermatrices have identical mode-$k$ singular values for every mode $k$ and
index $\alpha$. -/
theorem modeSliceNorm_eq_of_luEquivalent {n : ℕ} {H K : (Fin n → Fin 2) → ℂ}
    {V₁ V₂ : Fin n → Matrix.unitaryGroup (Fin 2) ℂ} {S₁ S₂ : (Fin n → Fin 2) → ℂ}
    (hLU : AreLUEquivalentHypermatrices H K)
    (h₁ : Matrix.IsHOSVD H V₁ S₁) (h₂ : Matrix.IsHOSVD K V₂ S₂)
    (k : Fin n) (α : Fin 2) :
    Matrix.modeSliceNorm S₁ k α = Matrix.modeSliceNorm S₂ k α := by
  rcases hLU with ⟨U, rfl⟩
  let U' : Fin n → Matrix.unitaryGroup (Fin 2) ℂ :=
    fun j ↦ ⟨U j, (Matrix.mem_specialUnitaryGroup_iff.mp (U j).2).1⟩
  exact (Matrix.modeSliceNorm_eq_of_isHOSVD_multilinearContract_unitary U' h₂ h₁ k α).symm

end LUEquivalence

/-! ### 5. Counterexample and sharp repairs for mode-permutation LU invariance -/

section ModePermutationRepair

private lemma det_modeUnfold_mul_conjTranspose_eq_of_luEquivalent {n : ℕ}
    {H K : (Fin n → Fin 2) → ℂ} (hLU : AreLUEquivalentHypermatrices H K) (k : Fin n) :
    (Matrix.modeUnfold k K * (Matrix.modeUnfold k K)ᴴ).det =
      (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ).det := by
  rcases hLU with ⟨U, rfl⟩
  let Uk : Matrix (Fin 2) (Fin 2) ℂ := U k
  let W : Matrix ((j : {j : Fin n // j ≠ k}) → Fin 2)
      ((j : {j : Fin n // j ≠ k}) → Fin 2) ℂ :=
    (Matrix.modeKronOp (fun j : {j : Fin n // j ≠ k} ↦ (U j.1 : Matrix (Fin 2) (Fin 2) ℂ)))ᵀ
  have hunf : Matrix.modeUnfold k
      (Matrix.multilinearContract (fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)) H) =
      Uk * Matrix.modeUnfold k H * W :=
    Matrix.modeUnfold_multilinearContract k
      (fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)) H
  have hW_mem := Matrix.transpose_modeKronOp_mem_unitaryGroup
    (fun j : {j : Fin n // j ≠ k} ↦
      (⟨U j.1, (Matrix.mem_specialUnitaryGroup_iff.mp (U j.1).2).1⟩ :
        Matrix.unitaryGroup (Fin 2) ℂ))
  have hW_mul : W * Wᴴ = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hU_mul : Uk * Ukᴴ = 1 := by
    simpa [Uk, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (U k).2).1
  have hgram : Matrix.modeUnfold k
      (Matrix.multilinearContract (fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)) H) *
      (Matrix.modeUnfold k
        (Matrix.multilinearContract (fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)) H))ᴴ =
      Uk * (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) * Ukᴴ := by
    calc Matrix.modeUnfold k
            (Matrix.multilinearContract (fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)) H) *
          (Matrix.modeUnfold k
            (Matrix.multilinearContract (fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)) H))ᴴ
        = (Uk * Matrix.modeUnfold k H * W) * (Uk * Matrix.modeUnfold k H * W)ᴴ := by
            rw [hunf]
      _ = Uk * Matrix.modeUnfold k H * (W * Wᴴ) * (Matrix.modeUnfold k H)ᴴ * Ukᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uk * (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) * Ukᴴ := by
            rw [hW_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
    Matrix.det_one, one_mul]

private def fin2CubeEquiv : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private lemma sum_fin3_fin2 {R : Type*} [AddCommMonoid R] (f : (Fin 3 → Fin 2) → R) :
    (∑ i : Fin 3 → Fin 2, f i) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  rw [← fin2CubeEquiv.sum_comp]
  have h0 : ∀ x y z : Fin 2, fin2CubeEquiv (x, y, z) = ![x, y, z] := fun _ _ _ ↦ rfl
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, h0, add_assoc]

private lemma fin3_vec_eq_iff (a b c d e f : Fin 2) :
    (![a, b, c] : Fin 3 → Fin 2) = ![d, e, f] ↔ a = d ∧ b = e ∧ c = f := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

@[simp]
private lemma update_fin3_zero (a b c x : Fin 2) :
    Function.update ![a, b, c] 0 x = ![x, b, c] := by
  ext k; fin_cases k <;> rfl

@[simp]
private lemma update_fin3_one (a b c x : Fin 2) :
    Function.update ![a, b, c] 1 x = ![a, x, c] := by
  ext k; fin_cases k <;> rfl

@[simp]
private lemma update_fin3_two (a b c x : Fin 2) :
    Function.update ![a, b, c] 2 x = ![a, b, x] := by
  ext k; fin_cases k <;> rfl

private lemma modeUnfold_gram_fin3 (H : (Fin 3 → Fin 2) → ℂ) (k : Fin 3) (α β : Fin 2) :
    (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) α β =
      ∑ i : Fin 3 → Fin 2,
        if i k = α then H i * star (H (Function.update i k β)) else 0 := by
  rw [Matrix.modeUnfold_mul_conjTranspose_apply, Matrix.modeSliceInner_apply]
  let e := Equiv.piSplitAt k (fun _ : Fin 3 ↦ Fin 2)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single α]
  · refine Finset.sum_congr rfl fun rest _ ↦ ?_
    have hk : e.symm (α, rest) k = α := by simp [e]
    rw [ite_eq_left hk]
    have h1 : Matrix.modeSlice H k α rest = H (e.symm (α, rest)) := by
      rw [Matrix.modeSlice_apply]
      congr 1
    have h2 : Matrix.modeSlice H k β rest = H (Function.update (e.symm (α, rest)) k β) := by
      rw [Matrix.modeSlice_apply]
      congr 1
      ext j
      by_cases hj : j = k <;> simp [e, hj]
    rw [h1, h2, mul_comm]
  · intro γ _ hγα
    refine Finset.sum_eq_zero fun rest _ ↦ ?_
    have hk : e.symm (γ, rest) k = γ := by simp [e]
    rw [hk, ite_eq_right hγα]
  · intro h
    exact False.elim (h (Finset.mem_univ α))

private lemma det_modeUnfold_gram_fin3 (H : (Fin 3 → Fin 2) → ℂ) (k : Fin 3) :
    (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ).det =
      (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) 0 0 *
        (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) 1 1 -
      (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) 0 1 *
        (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ) 1 0 :=
  Matrix.det_fin_two _

/-- Concrete three-qubit counterexample state
$\frac{1}{\sqrt{2}}(|000\rangle + |011\rangle)$ refuting unconditional mode-permutation LU
invariance. -/
noncomputable def counterexampleStateThree : QubitStateSpace 3 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (compBasisKet ![0, 0, 0] + compBasisKet ![0, 1, 1])

@[simp]
private lemma counterexampleStateThree_apply (i : Fin 3 → Fin 2) :
    counterexampleStateThree.ofLp i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if i = ![0, 0, 0] then 1 else 0) + (if i = ![0, 1, 1] then 1 else 0)) := by
  simp [counterexampleStateThree, mul_add]

/-- `counterexampleStateThree` is a normalized pure three-qubit state. -/
theorem isPureQubitState_counterexampleStateThree :
    IsPureQubitState counterexampleStateThree := by
  rw [isPureQubitState_iff_sum_norm_sq, sum_fin3_fin2]
  simp only [counterexampleStateThree_apply]
  norm_num [Fin.ext_iff]

/-- Counterexample to unconditional mode-permutation LU invariance for hypermatrices: swapping modes
$0$ and $1$ on `counterexampleStateThree` yields a hypermatrix that is not LU equivalent to
`toHypermatrix counterexampleStateThree`. -/
theorem not_areLUEquivalentHypermatrices_permute_counterexample :
    ¬ AreLUEquivalentHypermatrices (toHypermatrix counterexampleStateThree)
      (fun i ↦ toHypermatrix counterexampleStateThree (i ∘ Equiv.swap (0 : Fin 3) 1)) := by
  intro hLU
  have hdet := det_modeUnfold_mul_conjTranspose_eq_of_luEquivalent hLU 0
  rw [det_modeUnfold_gram_fin3, det_modeUnfold_gram_fin3] at hdet
  simp only [modeUnfold_gram_fin3, sum_fin3_fin2, toHypermatrix_apply,
    counterexampleStateThree_apply, update_fin3_zero, fin3_vec_eq_iff] at hdet
  norm_num at hdet

/-- Counterexample to unconditional mode-permutation LU invariance for quantum states: swapping
qubits $0$ and $1$ of `counterexampleStateThree` produces a non-LU-equivalent state. -/
theorem not_areLUEquivalentStates_permute_counterexample :
    ¬ AreLUEquivalentStates counterexampleStateThree
      (WithLp.toLp 2 (fun i ↦ counterexampleStateThree.ofLp (i ∘ Equiv.swap (0 : Fin 3) 1))) := by
  intro hLU
  exact not_areLUEquivalentHypermatrices_permute_counterexample
    ((areLUEquivalentStates_iff_areLUEquivalentHypermatrices _ _).mp hLU)

/-- Permuting the qubits of a pure $n$-qubit state preserves purity (`IsPureQubitState`). -/
theorem isPureQubitState_permute {n : ℕ} (π : Equiv.Perm (Fin n)) {ψ : QubitStateSpace n}
    (hψ : IsPureQubitState ψ) :
    IsPureQubitState (WithLp.toLp 2 (fun i ↦ ψ.ofLp (i ∘ π))) := by
  rw [isPureQubitState_iff_sum_norm_sq] at hψ ⊢
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun i ↦ i ∘ π
      invFun := fun i ↦ i ∘ π.symm
      left_inv := fun i ↦ funext fun k ↦ by simp
      right_inv := fun i ↦ funext fun k ↦ by simp }
  exact (e.sum_comp (fun i ↦ ‖ψ.ofLp i‖ ^ 2)).trans hψ

/-- **Mode-permutation equivariance of cuboid HOSVD**: if $(V, S)$ is an HOSVD of $H$ and
$\pi \in S_n$, then $(k \mapsto V_{\pi^{-1}(k)}, S^{\pi})$ is an HOSVD of $H^{\pi}$. -/
theorem isHOSVD_permute_of_isHOSVD {n : ℕ} (π : Equiv.Perm (Fin n))
    {H : (Fin n → Fin 2) → ℂ} {V : Fin n → Matrix.unitaryGroup (Fin 2) ℂ}
    {S : (Fin n → Fin 2) → ℂ} (h : Matrix.IsHOSVD H V S) :
    Matrix.IsHOSVD (fun i ↦ H (i ∘ π)) (fun k ↦ V (π.symm k)) (fun i ↦ S (i ∘ π)) := by
  have hperm := Matrix.isHOSVD_permuteModes_cuboid π.symm h
  have hH : Matrix.permuteModes ℂ π.symm H = fun i ↦ H (i ∘ π) := funext fun i ↦ by
    rw [Matrix.permuteModes_apply]
    congr 1
    funext k
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Fin 2) π.symm i (π k)
  have hS : Matrix.permuteModes ℂ π.symm S = fun i ↦ S (i ∘ π) := funext fun i ↦ by
    rw [Matrix.permuteModes_apply]
    congr 1
    funext k
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Fin 2) π.symm i (π k)
  rwa [hH, hS] at hperm

private noncomputable def sqrtUnit (z : ℂ) : ℂ :=
  Complex.exp (↑(Complex.arg z / 2) * Complex.I)

private lemma norm_sqrtUnit (z : ℂ) : ‖sqrtUnit z‖ = 1 := by
  simpa [sqrtUnit] using Complex.norm_exp_ofReal_mul_I (Complex.arg z / 2)

private lemma sq_sqrtUnit {z : ℂ} (hz : ‖z‖ = 1) : sqrtUnit z ^ 2 = z := by
  rw [sqrtUnit, ← Complex.exp_nat_mul]
  have hexp : (2 : ℕ) * (↑(Complex.arg z / 2) * Complex.I) = ↑(Complex.arg z) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  have harg := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at harg

private lemma norm_det_of_mem_unitary {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin m) ℂ) : ‖A.det‖ = 1 := by
  have hmul : star A.det * A.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul,
      show Aᴴ * A = 1 from by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA,
      Matrix.det_one]
  have hsq : (‖A.det‖ ^ 2 : ℂ) = 1 := by
    simpa [Complex.normSq_eq_norm_sq, Complex.mul_conj, mul_comm] using hmul
  have hsq' : ‖A.det‖ ^ 2 = 1 ^ 2 := by
    rw [one_pow]
    exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq'

private lemma exists_unit_roots_of_prod_eq_one {n : ℕ} (d : Fin n → ℂ)
    (hd_norm : ∀ k, ‖d k‖ = 1) (hd_prod : (∏ k, d k) = 1) :
    ∃ w : Fin n → ℂ, (∀ k, ‖w k‖ = 1) ∧ (∀ k, w k ^ 2 = d k) ∧ (∏ k, w k) = 1 := by
  cases n with
  | zero =>
      exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, Finset.prod_empty⟩
  | succ m =>
      let p : ℂ := ∏ j : Fin m, sqrtUnit (d (Fin.castSucc j))
      let w : Fin (m + 1) → ℂ := fun k ↦
        if h : k.1 < m then sqrtUnit (d ⟨k.1, Nat.lt_succ_of_lt h⟩) else p⁻¹
      have hp_norm : ‖p‖ = 1 := by
        simp only [p, norm_prod]
        exact Finset.prod_eq_one fun j _ ↦ norm_sqrtUnit _
      have hw_cast : ∀ j : Fin m, w (Fin.castSucc j) = sqrtUnit (d (Fin.castSucc j)) := fun j ↦ by
        simp [w, j.isLt]
      have hw_last : w (Fin.last m) = p⁻¹ := by
        simp [w]
      refine ⟨w, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k.1 < m
        · simp [w, hk, norm_sqrtUnit]
        · have hlast : k = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)
          rw [hlast, hw_last, norm_inv, hp_norm, inv_one]
      · intro k
        by_cases hk : k.1 < m
        · have hk' : (⟨k.1, Nat.lt_succ_of_lt hk⟩ : Fin (m + 1)) = k := Fin.ext rfl
          simp only [w, hk, dite_true, hk']
          exact sq_sqrtUnit (hd_norm k)
        · have hlast : k = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)
          rw [hlast, hw_last, inv_pow]
          have hp_sq : p ^ 2 = ∏ j : Fin m, d (Fin.castSucc j) := by
            simp only [p]
            rw [← Finset.prod_pow]
            exact Finset.prod_congr rfl fun j _ ↦ sq_sqrtUnit (hd_norm (Fin.castSucc j))
          rw [hp_sq]
          rw [Fin.prod_univ_castSucc] at hd_prod
          exact inv_eq_of_mul_eq_one_right hd_prod
      · rw [Fin.prod_univ_castSucc]
        have hprod_eq : (∏ j : Fin m, w (Fin.castSucc j)) = p :=
          Finset.prod_congr rfl fun j _ ↦ hw_cast j
        rw [hprod_eq, hw_last]
        have hp_ne : p ≠ 0 := fun hz ↦ by simp [hz] at hp_norm
        exact mul_inv_cancel₀ hp_ne

/-- **Shared-core criterion for LU equivalence**: if two order-$n$ cuboid hypermatrices $H$ and
$K$ admit HOSVDs with the exact same core tensor $S$ and matching determinant product
$\prod_k \det V_{2,k} = \prod_k \det V_{1,k}$ (automatic when $V_1, V_2 \in SU(2)^n$ or when
$V_2 = V_1 \circ \pi^{-1}$), then $H$ and $K$ are LU equivalent under $SU(2)^n$. -/
theorem areLUEquivalentHypermatrices_of_shared_core {n : ℕ}
    {H K : (Fin n → Fin 2) → ℂ}
    {V₁ V₂ : Fin n → Matrix.unitaryGroup (Fin 2) ℂ} {S : (Fin n → Fin 2) → ℂ}
    (h₁ : Matrix.IsHOSVD H V₁ S) (h₂ : Matrix.IsHOSVD K V₂ S)
    (hdet : (∏ k : Fin n, (V₂ k : Matrix (Fin 2) (Fin 2) ℂ).det) =
      ∏ k : Fin n, (V₁ k : Matrix (Fin 2) (Fin 2) ℂ).det) :
    AreLUEquivalentHypermatrices H K := by
  let W : Fin n → Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦ V₂ k * star (V₁ k)
  have hWH : Matrix.multilinearContract (fun k ↦ (W k : Matrix (Fin 2) (Fin 2) ℂ)) H = K := by
    conv_lhs => rw [((Matrix.isHOSVD_def _ _ _).mp h₁).1]
    rw [Matrix.multilinearContract_multilinearContract, ((Matrix.isHOSVD_def _ _ _).mp h₂).1]
    congr 1
    funext k
    simp only [W, Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
    have hVk : star (V₁ k : Matrix (Fin 2) (Fin 2) ℂ) * (V₁ k : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (V₁ k).2
    rw [hVk, Matrix.mul_one]
  have hprod_det : (∏ k : Fin n, (W k : Matrix (Fin 2) (Fin 2) ℂ).det) = 1 := by
    have hdetW : (∏ k : Fin n, (W k : Matrix (Fin 2) (Fin 2) ℂ).det) =
        (∏ k : Fin n, (V₂ k : Matrix (Fin 2) (Fin 2) ℂ).det) *
          (∏ k : Fin n, (star (V₁ k : Matrix (Fin 2) (Fin 2) ℂ)).det) := by
      simp only [W, Submonoid.coe_mul, Unitary.coe_star, Matrix.det_mul]
      exact Finset.prod_mul_distrib
    rw [hdetW, hdet, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Matrix.star_eq_conjTranspose, ← Matrix.det_mul]
    have hVk : (V₁ k : Matrix (Fin 2) (Fin 2) ℂ) * (V₁ k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (V₁ k).2
    rw [hVk, Matrix.det_one]
  obtain ⟨w, hw_norm, hw_sq, hw_prod⟩ := exists_unit_roots_of_prod_eq_one
    (fun k ↦ (W k : Matrix (Fin 2) (Fin 2) ℂ).det)
    (fun k ↦ norm_det_of_mem_unitary (W k).2) hprod_det
  let U : Fin n → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun k ↦
    ⟨(w k)⁻¹ • (W k : Matrix (Fin 2) (Fin 2) ℂ), by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hW_mul : (W k : Matrix (Fin 2) (Fin 2) ℂ) *
            (W k : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (W k).2
        have hscalar : (w k)⁻¹ * star (w k)⁻¹ = 1 := by
          have h1 : star (w k) * w k = 1 := by
            have hsq : (‖w k‖ ^ 2 : ℂ) = 1 := by rw [hw_norm k]; norm_num
            rw [mul_comm]
            simpa [Complex.normSq_eq_norm_sq, Complex.mul_conj] using hsq
          rw [star_inv₀, ← mul_inv, mul_comm (w k) (star (w k)), h1, inv_one]
        rw [hW_mul, hscalar, one_smul]
      · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hw_sq k]
        have hdet_ne : (W k : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := fun hz ↦ by
          have hn := norm_det_of_mem_unitary (W k).2
          simp [hz] at hn
        exact inv_mul_cancel₀ hdet_ne⟩
  refine ⟨U, ?_⟩
  rw [← hWH]
  ext i
  simp only [U, Matrix.multilinearContract_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, hw_prod, inv_one, one_mul]

/-- State-level version of `areLUEquivalentHypermatrices_of_shared_core`. -/
theorem areLUEquivalentStates_of_shared_core {n : ℕ}
    {ψ φ : QubitStateSpace n}
    {V₁ V₂ : Fin n → Matrix.unitaryGroup (Fin 2) ℂ} {S : (Fin n → Fin 2) → ℂ}
    (h₁ : Matrix.IsHOSVD (toHypermatrix ψ) V₁ S)
    (h₂ : Matrix.IsHOSVD (toHypermatrix φ) V₂ S)
    (hdet : (∏ k : Fin n, (V₂ k : Matrix (Fin 2) (Fin 2) ℂ).det) =
      ∏ k : Fin n, (V₁ k : Matrix (Fin 2) (Fin 2) ℂ).det) :
    AreLUEquivalentStates ψ φ :=
  (areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ φ).mpr
    (areLUEquivalentHypermatrices_of_shared_core h₁ h₂ hdet)

/-- **Sharp repaired Theorem 3.2 (core-invariance criterion)**: if $H$ admits an HOSVD $(V, S)$
whose core tensor $S$ is $\pi$-invariant ($S^{\pi} = S$), then $H$ and $H^{\pi}$ are LU
equivalent via $SU(2)^n$. -/
theorem areLUEquivalentHypermatrices_permute_of_core_invariant {n : ℕ}
    (π : Equiv.Perm (Fin n)) {H : (Fin n → Fin 2) → ℂ}
    {V : Fin n → Matrix.unitaryGroup (Fin 2) ℂ} {S : (Fin n → Fin 2) → ℂ}
    (hHOSVD : Matrix.IsHOSVD H V S) (hS : (fun i ↦ S (i ∘ π)) = S) :
    AreLUEquivalentHypermatrices H (fun i ↦ H (i ∘ π)) := by
  have hperm := isHOSVD_permute_of_isHOSVD π hHOSVD
  rw [hS] at hperm
  exact areLUEquivalentHypermatrices_of_shared_core hHOSVD hperm
    (π.symm.prod_comp (fun k ↦ (V k : Matrix (Fin 2) (Fin 2) ℂ).det))

/-- State-level version of `areLUEquivalentHypermatrices_permute_of_core_invariant`. -/
theorem areLUEquivalentStates_permute_of_core_invariant {n : ℕ}
    (π : Equiv.Perm (Fin n)) {ψ : QubitStateSpace n}
    {V : Fin n → Matrix.unitaryGroup (Fin 2) ℂ} {S : (Fin n → Fin 2) → ℂ}
    (hHOSVD : Matrix.IsHOSVD (toHypermatrix ψ) V S) (hS : (fun i ↦ S (i ∘ π)) = S) :
    AreLUEquivalentStates ψ (WithLp.toLp 2 (fun i ↦ ψ.ofLp (i ∘ π))) :=
  (areLUEquivalentStates_iff_areLUEquivalentHypermatrices _ _).mpr
    (areLUEquivalentHypermatrices_permute_of_core_invariant π hHOSVD hS)

private lemma exists_specialUnitary_mul_mul_specialUnitary_transpose
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      Mᵀ = (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq]
  refine ⟨?_, (Matrix.det_transpose M).symm⟩
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  have hMT : Mᵀ = ((V : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) *
      Matrix.diagonal (fun i : Fin 2 ↦ ((Matrix.toEuclideanLin M).singularValues i : ℂ)) *
      ((U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) := by
    conv_lhs => rw [hUV]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rfl
  refine Finsupp.ext fun j ↦ ?_
  by_cases hj : j < 2
  · exact (Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary Mᵀ
      (fun i : Fin 2 ↦ (Matrix.toEuclideanLin M).singularValues i)
      (fun k ↦ LinearMap.singularValues_nonneg _ k)
      (fun a b hab ↦ LinearMap.singularValues_antitone _ hab)
      ⟨_, Matrix.transpose_mem_unitaryGroup V.2⟩
      ⟨_, Matrix.transpose_mem_unitaryGroup U.2⟩ hMT ⟨j, hj⟩).symm
  · have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) ≤ j := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      omega
    rw [LinearMap.singularValues_of_finrank_le (T := Matrix.toEuclideanLin M) hle,
      LinearMap.singularValues_of_finrank_le (T := Matrix.toEuclideanLin Mᵀ) hle]

/-- **Sharp repaired Theorem 3.2 (low-order unconditional case)**: for $n \le 2$, every
hypermatrix $H$ is LU equivalent to $H^{\pi}$ for every permutation $\pi \in S_n$. -/
theorem areLUEquivalentHypermatrices_permute_of_le_two {n : ℕ} (hn : n ≤ 2)
    (H : (Fin n → Fin 2) → ℂ) (π : Equiv.Perm (Fin n)) :
    AreLUEquivalentHypermatrices H (fun i ↦ H (i ∘ π)) := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · have hpi : π = 1 := by ext x; exact Fin.elim0 x
    subst hpi
    exact AreLUEquivalentHypermatrices.refl H
  · have hpi : π = 1 := by
      ext x
      simp
    subst hpi
    exact AreLUEquivalentHypermatrices.refl H
  · generalize h0 : π 0 = a
    generalize h1 : π 1 = b
    fin_cases a <;> fin_cases b
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · have hpi : π = 1 := by
        ext x
        fin_cases x <;> simp [h0, h1]
      subst hpi
      exact AreLUEquivalentHypermatrices.refl H
    · have hpi : π = Equiv.swap 0 1 := by
        ext x
        fin_cases x <;> simp [h0, h1]
      subst hpi
      let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ H ![a, b]
      obtain ⟨U₀, V₀, hUV⟩ := exists_specialUnitary_mul_mul_specialUnitary_transpose M
      let U₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        ⟨(V₀ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, by
          rw [Matrix.mem_specialUnitaryGroup_iff]
          have hV := Matrix.mem_specialUnitaryGroup_iff.mp V₀.2
          exact ⟨Matrix.transpose_mem_unitaryGroup hV.1, (Matrix.det_transpose _).trans hV.2⟩⟩
      refine ⟨![U₀, U₁], funext fun i ↦ ?_⟩
      have hswap : (i ∘ Equiv.swap (0 : Fin 2) 1) = ![i 1, i 0] := by
        ext k; fin_cases k <;> simp
      rw [hswap]
      have hMT : Mᵀ (i 0) (i 1) = H ![i 1, i 0] := rfl
      rw [← hMT, hUV, Matrix.multilinearContract_apply]
      simp_rw [Fin.prod_univ_two]
      have hsum : (∑ θ : Fin 2 → Fin 2,
          ((![U₀, U₁] (0 : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ) (i 0) (θ 0) *
            (![U₀, U₁] (1 : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ) (i 1) (θ 1)) * H θ) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (i 0) a *
              (V₀ : Matrix (Fin 2) (Fin 2) ℂ) b (i 1) * H ![a, b] := by
        let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
          ⟨fun x ↦ ![x.1, x.2], fun f ↦ (f 0, f 1), fun _ ↦ rfl,
            fun f ↦ by ext k; fin_cases k <;> rfl⟩
        rw [← e.sum_comp, Fintype.sum_prod_type]
        rfl
      rw [hsum]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, M, Matrix.of_apply]
      ring
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

/-- State-level version of `areLUEquivalentHypermatrices_permute_of_le_two`: for $n \le 2$, every
$n$-qubit state $\psi$ is LU equivalent to $\psi^{\pi}$ for every permutation $\pi \in S_n$. -/
theorem areLUEquivalentStates_permute_of_le_two {n : ℕ} (hn : n ≤ 2)
    (ψ : QubitStateSpace n) (π : Equiv.Perm (Fin n)) :
    AreLUEquivalentStates ψ (WithLp.toLp 2 (fun i ↦ ψ.ofLp (i ∘ π))) :=
  (areLUEquivalentStates_iff_areLUEquivalentHypermatrices _ _).mpr
    (areLUEquivalentHypermatrices_permute_of_le_two hn (toHypermatrix ψ) π)

end ModePermutationRepair

/-! ### 6. Three-qubit entanglement classification example -/

section ExampleThreeQubit

/-- First three-qubit state in Example 3.3 of the source paper:
$|\psi\rangle = \frac{1}{2}|000\rangle - \frac{1}{2}|100\rangle + \frac{1}{\sqrt{2}}|101\rangle$. -/
noncomputable def examplePsi : QubitStateSpace 3 :=
  (1 / 2 : ℂ) • compBasisKet ![0, 0, 0] -
    (1 / 2 : ℂ) • compBasisKet ![1, 0, 0] +
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • compBasisKet ![1, 0, 1]

/-- Second three-qubit state in Example 3.3 of the source paper:
$|\varphi\rangle = \frac{1}{2}|000\rangle - \frac{1}{2}|010\rangle + \frac{1}{\sqrt{2}}|101\rangle$.
-/
noncomputable def examplePhi : QubitStateSpace 3 :=
  (1 / 2 : ℂ) • compBasisKet ![0, 0, 0] -
    (1 / 2 : ℂ) • compBasisKet ![0, 1, 0] +
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • compBasisKet ![1, 0, 1]

@[simp]
private lemma examplePsi_apply (i : Fin 3 → Fin 2) :
    examplePsi.ofLp i =
      (1 / 2 : ℂ) * (if i = ![0, 0, 0] then 1 else 0) -
      (1 / 2 : ℂ) * (if i = ![1, 0, 0] then 1 else 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if i = ![1, 0, 1] then 1 else 0) := by
  simp [examplePsi]

@[simp]
private lemma examplePhi_apply (i : Fin 3 → Fin 2) :
    examplePhi.ofLp i =
      (1 / 2 : ℂ) * (if i = ![0, 0, 0] then 1 else 0) -
      (1 / 2 : ℂ) * (if i = ![0, 1, 0] then 1 else 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if i = ![1, 0, 1] then 1 else 0) := by
  simp [examplePhi]

/-- `examplePsi` is a normalized pure three-qubit state. -/
theorem isPureQubitState_examplePsi : IsPureQubitState examplePsi := by
  rw [isPureQubitState_iff_sum_norm_sq, sum_fin3_fin2]
  simp only [examplePsi_apply]
  norm_num [Fin.ext_iff]

/-- `examplePhi` is a normalized pure three-qubit state. -/
theorem isPureQubitState_examplePhi : IsPureQubitState examplePhi := by
  rw [isPureQubitState_iff_sum_norm_sq, sum_fin3_fin2]
  simp only [examplePhi_apply]
  norm_num [Fin.ext_iff]

/-- Explicit computational-basis expansion of $|\psi\rangle^{\pi_1}$ for $\pi_1 = (0\,2)$:
$|\psi\rangle^{\pi_1} = \frac{1}{2}|000\rangle - \frac{1}{2}|001\rangle +
\frac{1}{\sqrt{2}}|101\rangle$. -/
theorem examplePsi_swap02_eq :
    WithLp.toLp 2 (fun i ↦ examplePsi.ofLp (i ∘ Equiv.swap (0 : Fin 3) 2)) =
      (1 / 2 : ℂ) • compBasisKet ![0, 0, 0] -
        (1 / 2 : ℂ) • compBasisKet ![0, 0, 1] +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • compBasisKet ![1, 0, 1] := by
  have hcomp : ∀ x y z : Fin 2,
      (![x, y, z] : Fin 3 → Fin 2) ∘ Equiv.swap (0 : Fin 3) 2 = ![z, y, x] := fun x y z ↦ by
    ext k
    fin_cases k
    · simp
    · simp [Equiv.swap_apply_of_ne_of_ne]
    · simp
  ext i
  have hi : i = ![i 0, i 1, i 2] := by ext k; fin_cases k <;> rfl
  rw [hi]
  generalize i 0 = a
  generalize i 1 = b
  generalize i 2 = c
  simp only [hcomp]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [examplePsi]

/-- Explicit computational-basis expansion of $|\psi\rangle^{\pi_2}$ for
$\pi_2 = (0\,1)(1\,2)$:
$|\psi\rangle^{\pi_2} = \frac{1}{2}|000\rangle - \frac{1}{2}|010\rangle +
\frac{1}{\sqrt{2}}|110\rangle$. -/
theorem examplePsi_cycle_eq :
    WithLp.toLp 2 (fun i ↦ examplePsi.ofLp
        (i ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2))) =
      (1 / 2 : ℂ) • compBasisKet ![0, 0, 0] -
        (1 / 2 : ℂ) • compBasisKet ![0, 1, 0] +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • compBasisKet ![1, 1, 0] := by
  have hcomp : ∀ x y z : Fin 2,
      (![x, y, z] : Fin 3 → Fin 2) ∘
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = ![y, z, x] := fun x y z ↦ by
    ext k
    fin_cases k <;> rfl
  ext i
  have hi : i = ![i 0, i 1, i 2] := by ext k; fin_cases k <;> rfl
  rw [hi]
  generalize i 0 = a
  generalize i 1 = b
  generalize i 2 = c
  simp only [hcomp]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [examplePsi]

private lemma det_modeUnfold_zero_examplePsi :
    (Matrix.modeUnfold 0 (toHypermatrix examplePsi) *
      (Matrix.modeUnfold 0 (toHypermatrix examplePsi))ᴴ).det = 1 / 8 := by
  rw [det_modeUnfold_gram_fin3]
  simp only [modeUnfold_gram_fin3, sum_fin3_fin2, toHypermatrix_apply, examplePsi_apply,
    update_fin3_zero, fin3_vec_eq_iff]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, h2]
    norm_num
  norm_num
  rw [h2mul]
  norm_num

private lemma det_modeUnfold_two_examplePsi :
    (Matrix.modeUnfold 2 (toHypermatrix examplePsi) *
      (Matrix.modeUnfold 2 (toHypermatrix examplePsi))ᴴ).det = 1 / 8 := by
  rw [det_modeUnfold_gram_fin3]
  simp only [modeUnfold_gram_fin3, sum_fin3_fin2, toHypermatrix_apply, examplePsi_apply,
    update_fin3_two, fin3_vec_eq_iff]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, h2]
    norm_num
  norm_num
  rw [h2mul, mul_assoc (1 / 2 : ℂ) _ _,
    ← mul_assoc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ (1 / 2), h2mul]
  norm_num

/-- The states `examplePsi` and `examplePhi` are not LU equivalent. -/
theorem not_areLUEquivalentStates_examplePsi_examplePhi :
    ¬ AreLUEquivalentStates examplePsi examplePhi := by
  intro hLU
  have hdet := det_modeUnfold_mul_conjTranspose_eq_of_luEquivalent
    ((areLUEquivalentStates_iff_areLUEquivalentHypermatrices _ _).mp hLU) 0
  rw [det_modeUnfold_zero_examplePsi, det_modeUnfold_gram_fin3] at hdet
  simp only [modeUnfold_gram_fin3, sum_fin3_fin2, toHypermatrix_apply, examplePhi_apply,
    update_fin3_zero, fin3_vec_eq_iff] at hdet
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, h2]
    norm_num
  norm_num at hdet
  rw [h2mul] at hdet
  norm_num at hdet

/-- Swapping qubits $0$ and $2$ on `examplePsi` produces an LU-equivalent three-qubit state. -/
theorem areLUEquivalentStates_examplePsi_swap02 :
    AreLUEquivalentStates examplePsi
      (WithLp.toLp 2 (fun i ↦ examplePsi.ofLp (i ∘ Equiv.swap (0 : Fin 3) 2))) := by
  rw [areLUEquivalentStates_iff_areLUEquivalentHypermatrices]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then (1 / 2 : ℂ) else 0)
    else (if b = 0 then (-1 / 2 : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ))
  have hH : ∀ i : Fin 3 → Fin 2,
      toHypermatrix examplePsi i = (if i 1 = 0 then (1 : ℂ) else 0) * M (i 0) (i 2) := by
    intro i
    have hi : i = ![i 0, i 1, i 2] := by ext k; fin_cases k <;> rfl
    rw [hi]
    generalize i 0 = a
    generalize i 1 = b
    generalize i 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [M]; norm_num
  obtain ⟨U₀, V₀, hUV⟩ := exists_specialUnitary_mul_mul_specialUnitary_transpose M
  let U₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨(V₀ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      have hV := Matrix.mem_specialUnitaryGroup_iff.mp V₀.2
      exact ⟨Matrix.transpose_mem_unitaryGroup hV.1, (Matrix.det_transpose _).trans hV.2⟩⟩
  refine ⟨![U₀, 1, U₂], funext fun i ↦ ?_⟩
  simp only [toHypermatrix_apply]
  have hswap : (i ∘ Equiv.swap (0 : Fin 3) 2) = ![i 2, i 1, i 0] := by
    ext k
    fin_cases k
    · simp
    · simp [Equiv.swap_apply_of_ne_of_ne]
    · simp
  have hex : examplePsi.ofLp (i ∘ Equiv.swap (0 : Fin 3) 2) =
      (if i 1 = 0 then (1 : ℂ) else 0) * Mᵀ (i 0) (i 2) := by
    have h1 : toHypermatrix examplePsi (i ∘ Equiv.swap (0 : Fin 3) 2) =
        (if (i ∘ Equiv.swap (0 : Fin 3) 2) 1 = 0 then (1 : ℂ) else 0) *
          M ((i ∘ Equiv.swap (0 : Fin 3) 2) 0) ((i ∘ Equiv.swap (0 : Fin 3) 2) 2) :=
      hH (i ∘ Equiv.swap (0 : Fin 3) 2)
    rw [hswap, toHypermatrix_apply] at h1
    rw [hswap, h1]
    simp [M]
    split_ifs <;> simp_all
  rw [hex, hUV]
  simp only [Matrix.multilinearContract_apply, hH, Fin.prod_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, OneMemClass.coe_one, U₂,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [sum_fin3_fin2]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  generalize h1 : i 1 = b
  fin_cases b
  · simp
    ring
  · simp

private lemma det_modeUnfold_gram_eq_of_isHOSVD {n : ℕ}
    {H : (Fin n → Fin 2) → ℂ} {V : Fin n → Matrix.unitaryGroup (Fin 2) ℂ}
    {S : (Fin n → Fin 2) → ℂ} (h : Matrix.IsHOSVD H V S) (k : Fin n) :
    (Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ).det =
      (Matrix.modeUnfold k S * (Matrix.modeUnfold k S)ᴴ).det := by
  let Vk : Matrix (Fin 2) (Fin 2) ℂ := V k
  let W := (Matrix.modeKronOp (fun j : {j : Fin n // j ≠ k} ↦
    (V j.1 : Matrix (Fin 2) (Fin 2) ℂ)))ᵀ
  have hunf := Matrix.modeUnfold_eq_of_isHOSVD h k
  have hW_mem := Matrix.transpose_modeKronOp_mem_unitaryGroup
    (fun j : {j : Fin n // j ≠ k} ↦ V j.1)
  have hW_mul : W * Wᴴ = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hV_mul : Vk * Vkᴴ = 1 := by
    simpa [Vk, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (V k).2
  have hgram : Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ =
      Vk * (Matrix.modeUnfold k S * (Matrix.modeUnfold k S)ᴴ) * Vkᴴ := by
    calc Matrix.modeUnfold k H * (Matrix.modeUnfold k H)ᴴ
        = (Vk * Matrix.modeUnfold k S * W) * (Vk * Matrix.modeUnfold k S * W)ᴴ := by
            rw [hunf]
      _ = Vk * Matrix.modeUnfold k S * (W * Wᴴ) * (Matrix.modeUnfold k S)ᴴ * Vkᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vk * (Matrix.modeUnfold k S * (Matrix.modeUnfold k S)ᴴ) * Vkᴴ := by
            rw [hW_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hV_mul,
    Matrix.det_one, one_mul]

private lemma modeUnfold_two_gram_row1_examplePsi_cycle (β : Fin 2) :
    let π₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    (Matrix.modeUnfold 2 (fun i ↦ toHypermatrix examplePsi (i ∘ π₂)) *
      (Matrix.modeUnfold 2 (fun i ↦ toHypermatrix examplePsi (i ∘ π₂)))ᴴ) 1 β = 0 := by
  intro π₂
  rw [modeUnfold_gram_fin3]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · have h21 : π₂ 1 = 2 := by decide
    have hi1 : (i ∘ π₂) 1 = 1 := by
      rw [Function.comp_apply, h21]
      exact hi
    have hzero : examplePsi.ofLp (i ∘ π₂) = 0 := by
      simp only [examplePsi_apply]
      have hne1 : i ∘ π₂ ≠ ![0, 0, 0] := fun h ↦ by
        have h1 := congr_fun h 1
        rw [hi1] at h1
        exact absurd h1 (by decide)
      have hne2 : i ∘ π₂ ≠ ![1, 0, 0] := fun h ↦ by
        have h1 := congr_fun h 1
        rw [hi1] at h1
        exact absurd h1 (by decide)
      have hne3 : i ∘ π₂ ≠ ![1, 0, 1] := fun h ↦ by
        have h1 := congr_fun h 1
        rw [hi1] at h1
        exact absurd h1 (by decide)
      simp [hne1, hne2, hne3]
    rw [toHypermatrix_apply, hzero, zero_mul]
  · rfl

/-- Applying the 3-cycle $\pi_2 = (0\,1)(1\,2)$ to `examplePsi` does not preserve the HOSVD core
tensor (disproving the shared-core claim in Example 3.3 of the source paper). -/
theorem not_exists_shared_core_examplePsi_cycle :
    ¬ ∃ (V₁ V₂ : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ) (S : (Fin 3 → Fin 2) → ℂ),
      Matrix.IsHOSVD (toHypermatrix examplePsi) V₁ S ∧
        Matrix.IsHOSVD
          (fun i ↦ toHypermatrix examplePsi
            (i ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2))) V₂ S := by
  rintro ⟨V₁, V₂, S, h₁, h₂⟩
  have hdet := (det_modeUnfold_gram_eq_of_isHOSVD h₁ 2).trans
    (det_modeUnfold_gram_eq_of_isHOSVD h₂ 2).symm
  rw [det_modeUnfold_two_examplePsi, det_modeUnfold_gram_fin3,
    modeUnfold_two_gram_row1_examplePsi_cycle 0,
    modeUnfold_two_gram_row1_examplePsi_cycle 1] at hdet
  norm_num at hdet

/-- Applying the 3-cycle $\pi_2 = (0\,1)(1\,2)$ to `examplePsi` yields a state that is not LU
equivalent to `examplePsi` (disproving the cycle claim in Example 3.3 of the source paper). -/
theorem not_areLUEquivalentStates_examplePsi_cycle :
    ¬ AreLUEquivalentStates examplePsi
      (WithLp.toLp 2
        (fun i ↦ examplePsi.ofLp
          (i ∘ ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)))))) := by
  intro hLU
  set π₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hdet := det_modeUnfold_mul_conjTranspose_eq_of_luEquivalent
    ((areLUEquivalentStates_iff_areLUEquivalentHypermatrices _ _).mp hLU) 2
  have hK : toHypermatrix (WithLp.toLp 2 (fun i ↦ examplePsi.ofLp (i ∘ π₂))) =
      fun i ↦ toHypermatrix examplePsi (i ∘ π₂) := rfl
  rw [hK, det_modeUnfold_two_examplePsi, det_modeUnfold_gram_fin3,
    modeUnfold_two_gram_row1_examplePsi_cycle 0,
    modeUnfold_two_gram_row1_examplePsi_cycle 1] at hdet
  norm_num at hdet

end ExampleThreeQubit

end Papers.arxiv_2312_06944
