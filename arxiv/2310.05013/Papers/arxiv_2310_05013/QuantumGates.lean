module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v1), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum Registers and Elementary Quantum Gates

Formalization of the multi-qubit Hilbert space conventions and elementary quantum gates (`NOT`,
`CNOT`, `MCX`, `Z`, `MCZ`, `H`, and `H^{⊗ n}`) from `arXiv:2310.05013v1` (Section 2.1), built on
the canonical `QuantumInformation.QubitSpace`, `QuantumInformation.ket`,
`QuantumInformation.pauliXLinearIsometryEquiv`, `QuantumInformation.pauliZLinearIsometryEquiv`, and
`QuantumQuery.phaseFlip` carriers.

## Main declarations

- `bitsToFinEquiv`, `qubitSpaceEquivFin`, `computationalBasis`, `splitBitsEquiv`,
  `jointRegisterEquiv`, `jointKet`: big-endian basis ordering on `Fin n → Bool`, isometric
  identification with `EuclideanSpace ℂ (Fin (2 ^ n))`, and joint system–ancilla registers
  `QubitSpace (n + m)`.
- `permUnitary`, `cnotEquiv`, `cnotGate`, `mcxEquiv`, `mcxGate`, `mczGate`, `hadamardGate`,
  `hadamardTensor`: permutation and controlled quantum gates (`CNOT`, `MCX`, `MCZ`, `H`, `H^{⊗ n}`),
  matrix and superposition characterizations (`pauliX_one_qubit_superposition`,
  `pauliZ_one_qubit_superposition`, `cnotGate_two_qubit_superposition`,
  `mczGate_two_qubit_superposition`), Bell-state entanglement (`cnotGate_entangles_bell_state`),
  commutativity and self-involutivity laws (`mcxGate_comm`, `mcxGate_self`), and the 3-qubit
  gate-sequence verification (`figureGateExample_trace`).

## Source correspondence

- Section 2.1 (`\label{sec:notation}`), Figure 2 (`\label{fig:gate-example}`):
  `bitsToFinEquiv`, `qubitSpaceEquivFin`, `pauliX_one_qubit_superposition`,
  `pauliZ_one_qubit_superposition`, `cnotGate`, `cnotGate_two_qubit_matrix`,
  `cnotGate_two_qubit_superposition`, `cnotGate_entangles_bell_state`, `mcxGate`, `mczGate`,
  `mczGate_two_qubit_matrix`, `mczGate_two_qubit_superposition`, `hadamardGate`,
  `hadamardOne_apply`, `hadamardTensor`, `hadamardTensor_zero`, `figureGateExample_trace`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation
open scoped InnerProductSpace

/-! ### Big-Endian Indexing and Joint Register Splitting -/

/-- Big-endian equivalence between `n`-bit strings `Fin n → Bool` and `Fin (2 ^ n)`. -/
def bitsToFinEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans
    ((Equiv.piCongrRight fun _ ↦ finTwoEquiv.symm).trans finFunctionFinEquiv)

/-- Definitional expansion of `bitsToFinEquiv`. -/
theorem bitsToFinEquiv_def (n : ℕ) :
    bitsToFinEquiv n =
      (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans
        ((Equiv.piCongrRight fun _ ↦ finTwoEquiv.symm).trans finFunctionFinEquiv) := by
  rfl

@[simp]
theorem bitsToFinEquiv_apply (n : ℕ) (x : Fin n → Bool) :
    (bitsToFinEquiv n x : ℕ) =
      ∑ i : Fin n, (if x (Fin.rev i) then 1 else 0) * 2 ^ (i : ℕ) := by
  rw [bitsToFinEquiv_def, Equiv.trans_apply, Equiv.trans_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (finTwoEquiv.symm (x (Fin.rev i)) : ℕ) * 2 ^ (i : ℕ) =
    (if x (Fin.rev i) then 1 else 0) * 2 ^ (i : ℕ)
  cases x (Fin.rev i) <;> simp [finTwoEquiv]

@[simp]
theorem bitsToFinEquiv_symm_apply (n : ℕ) (a : Fin (2 ^ n)) (i : Fin n) :
    (bitsToFinEquiv n).symm a i = decide (((a : ℕ) / 2 ^ ((Fin.rev i : Fin n) : ℕ)) % 2 = 1) := by
  suffices h : (bitsToFinEquiv n).symm a = fun j : Fin n ↦
      decide (((a : ℕ) / 2 ^ ((Fin.rev j : Fin n) : ℕ)) % 2 = 1) from congrFun h i
  rw [Equiv.symm_apply_eq]
  ext
  rw [bitsToFinEquiv_apply]
  have hbit : ∀ k : Fin n,
      (if decide (((a : ℕ) / 2 ^ ((Fin.rev (Fin.rev k) : Fin n) : ℕ)) % 2 = 1) then 1 else 0) *
        2 ^ (k : ℕ) = ((a : ℕ) / 2 ^ (k : ℕ) % 2) * 2 ^ (k : ℕ) := fun k ↦ by
    rw [Fin.rev_rev]
    have hlt : (a : ℕ) / 2 ^ (k : ℕ) % 2 = 0 ∨ (a : ℕ) / 2 ^ (k : ℕ) % 2 = 1 := by omega
    rcases hlt with h | h <;> simp [h]
  simp_rw [hbit]
  have hfn : (finFunctionFinEquiv (fun k : Fin n ↦
      (⟨(a : ℕ) / 2 ^ (k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) : ℕ) = a :=
    congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply a)
  simpa [finFunctionFinEquiv_apply] using hfn.symm

/-- Linear isometric equivalence between `QubitSpace n` and `EuclideanSpace ℂ (Fin (2 ^ n))`. -/
noncomputable def qubitSpaceEquivFin (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsToFinEquiv n)

/-- Definitional expansion of `qubitSpaceEquivFin`. -/
theorem qubitSpaceEquivFin_def (n : ℕ) :
    qubitSpaceEquivFin n = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsToFinEquiv n) := by
  rfl

@[simp]
theorem qubitSpaceEquivFin_apply (n : ℕ) (v : QubitSpace n) (i : Fin (2 ^ n)) :
    (qubitSpaceEquivFin n v).ofLp i = v.ofLp ((bitsToFinEquiv n).symm i) := by
  rfl

@[simp]
theorem qubitSpaceEquivFin_symm_apply (n : ℕ) (w : EuclideanSpace ℂ (Fin (2 ^ n)))
    (x : Fin n → Bool) :
    ((qubitSpaceEquivFin n).symm w).ofLp x = w.ofLp (bitsToFinEquiv n x) := by
  rw [qubitSpaceEquivFin_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

@[simp]
theorem qubitSpaceEquivFin_ket (n : ℕ) (x : Fin n → Bool) :
    qubitSpaceEquivFin n (ket x) = EuclideanSpace.single (bitsToFinEquiv n x) 1 := by
  rw [qubitSpaceEquivFin_def, ket_def, LinearIsometryEquiv.piLpCongrLeft_single]

/-- Standard computational basis on `EuclideanSpace ℂ (Fin (2 ^ n))`. -/
noncomputable def computationalBasis (n : ℕ) :
    Module.Basis (Fin (2 ^ n)) ℂ (EuclideanSpace ℂ (Fin (2 ^ n))) :=
  (EuclideanSpace.basisFun (Fin (2 ^ n)) ℂ).toBasis

/-- Definitional expansion of `computationalBasis`. -/
theorem computationalBasis_def (n : ℕ) :
    computationalBasis n = (EuclideanSpace.basisFun (Fin (2 ^ n)) ℂ).toBasis := by
  rfl

@[simp]
theorem computationalBasis_apply (n : ℕ) (i : Fin (2 ^ n)) :
    computationalBasis n i = EuclideanSpace.single i 1 := by
  rw [computationalBasis_def]
  simp

@[simp]
theorem computationalBasis_repr (n : ℕ) (w : EuclideanSpace ℂ (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    (computationalBasis n).repr w i = w.ofLp i := by
  rw [computationalBasis_def]
  rfl

/-- Splitting equivalence between `(n + m)`-bit strings and variable-ancilla bitstring pairs. -/
def splitBitsEquiv (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun z := (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    ext k
    dsimp only
    by_cases hk : (k : ℕ) < n
    · have hk' : k = Fin.castAdd m ⟨k, hk⟩ := rfl
      rw [hk', Fin.append_left]
    · have hk' : k = Fin.natAdd n ⟨k - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk', Fin.append_right]
  right_inv p := by
    ext k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Definitional expansion of `splitBitsEquiv`. -/
theorem splitBitsEquiv_def (n m : ℕ) (z : Fin (n + m) → Bool) :
    splitBitsEquiv n m z = (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j)) := by
  rfl

@[simp]
theorem splitBitsEquiv_apply (n m : ℕ) (z : Fin (n + m) → Bool) :
    splitBitsEquiv n m z = (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j)) := by
  rfl

@[simp]
theorem splitBitsEquiv_symm_apply (n m : ℕ) (x : Fin n → Bool) (a : Fin m → Bool) :
    (splitBitsEquiv n m).symm (x, a) = Fin.append x a := by
  rfl

/-- Isometric splitting of a joint `(n + m)`-qubit space into variable and ancilla factors. -/
noncomputable def jointRegisterEquiv (n m : ℕ) :
    QubitSpace (n + m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitBitsEquiv n m)

/-- Definitional expansion of `jointRegisterEquiv`. -/
theorem jointRegisterEquiv_def (n m : ℕ) :
    jointRegisterEquiv n m = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitBitsEquiv n m) := by
  rfl

@[simp]
theorem jointRegisterEquiv_apply (n m : ℕ) (v : QubitSpace (n + m))
    (p : (Fin n → Bool) × (Fin m → Bool)) :
    (jointRegisterEquiv n m v).ofLp p = v.ofLp (Fin.append p.1 p.2) := by
  rfl

@[simp]
theorem jointRegisterEquiv_symm_apply (n m : ℕ)
    (w : EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool))) (z : Fin (n + m) → Bool) :
    ((jointRegisterEquiv n m).symm w).ofLp z = w.ofLp (splitBitsEquiv n m z) := by
  rw [jointRegisterEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Joint computational basis state `|x⟩|a⟩` in `QubitSpace (n + m)`. -/
noncomputable def jointKet {n m : ℕ} (x : Fin n → Bool) (a : Fin m → Bool) :
    QubitSpace (n + m) :=
  ket (Fin.append x a)

/-- Definitional expansion of `jointKet`. -/
theorem jointKet_def {n m : ℕ} (x : Fin n → Bool) (a : Fin m → Bool) :
    jointKet x a = ket (Fin.append x a) := by
  rfl

@[simp, grind =]
theorem jointKet_apply {n m : ℕ} (x : Fin n → Bool) (a : Fin m → Bool)
    (z : Fin (n + m) → Bool) :
    (jointKet x a).ofLp z = if z = Fin.append x a then 1 else 0 := by
  rw [jointKet_def, ket_apply]

@[simp]
theorem jointRegisterEquiv_jointKet {n m : ℕ} (x : Fin n → Bool) (a : Fin m → Bool) :
    jointRegisterEquiv n m (jointKet x a) = EuclideanSpace.single (x, a) 1 := by
  rw [jointRegisterEquiv_def, jointKet_def, ket_def, LinearIsometryEquiv.piLpCongrLeft_single]
  have hp : splitBitsEquiv n m (Fin.append x a) = (x, a) := by
    rw [← splitBitsEquiv_symm_apply, Equiv.apply_symm_apply]
  rw [hp]

/-! ### Permutation Unitaries and `NOT`, `CNOT`, `MCX`, `Z`, `MCZ` Gates -/

/-- Unitary operator induced by a basis permutation `σ : Equiv.Perm ι`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ

/-- Definitional expansion of `permUnitary`. -/
theorem permUnitary_def {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    permUnitary σ = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ := by
  rfl

@[simp]
theorem permUnitary_apply {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    (permUnitary σ v).ofLp i = v.ofLp (σ.symm i) := by
  rfl

@[simp, grind =]
theorem permUnitary_single {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (i : ι) (c : ℂ) :
    permUnitary σ (EuclideanSpace.single i c) = EuclideanSpace.single (σ i) c := by
  rw [permUnitary_def, LinearIsometryEquiv.piLpCongrLeft_single]

private lemma permGate_matrix_entry {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (hσ : σ.symm = σ) (i j : Fin (2 ^ n)) :
    LinearMap.toMatrix (computationalBasis n) (computationalBasis n)
      (((qubitSpaceEquivFin n).symm.trans (permUnitary σ)).trans
        (qubitSpaceEquivFin n)).toLinearMap i j =
      if bitsToFinEquiv n (σ ((bitsToFinEquiv n).symm i)) = j then 1 else 0 := by
  rw [LinearMap.toMatrix_apply, computationalBasis_repr, computationalBasis_apply]
  change (qubitSpaceEquivFin n
    (permUnitary σ ((qubitSpaceEquivFin n).symm (EuclideanSpace.single j 1)))).ofLp i = _
  rw [qubitSpaceEquivFin_apply, permUnitary_apply, hσ, qubitSpaceEquivFin_symm_apply,
    PiLp.single_apply]

private lemma diagGate_matrix_entry {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (i j : Fin (2 ^ n)) :
    LinearMap.toMatrix (computationalBasis n) (computationalBasis n)
      (((qubitSpaceEquivFin n).symm.trans (QuantumQuery.phaseFlip P)).trans
        (qubitSpaceEquivFin n)).toLinearMap i j =
      if i = j then (if P ((bitsToFinEquiv n).symm i) then (-1 : ℂ) else 1) else 0 := by
  rw [LinearMap.toMatrix_apply, computationalBasis_repr, computationalBasis_apply]
  change (qubitSpaceEquivFin n (QuantumQuery.phaseFlip P
    ((qubitSpaceEquivFin n).symm (EuclideanSpace.single j 1)))).ofLp i = _
  rw [qubitSpaceEquivFin_apply, QuantumQuery.phaseFlip_apply, qubitSpaceEquivFin_symm_apply,
    Equiv.apply_symm_apply, PiLp.single_apply]
  split_ifs <;> simp

private lemma cnot_involutive {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (x : Fin n → Bool) :
    (fun y ↦ if y ctrl then bitFlip targ y else y)
      (if x ctrl then bitFlip targ x else x) = x := by
  dsimp only
  by_cases hc : x ctrl = true
  · have hc' : bitFlip targ x ctrl = true := by rw [bitFlip_ne x hne, hc]
    simp [hc, hc']
  · simp [hc]

/-- Controlled-`NOT` (`CNOT`) permutation with control `ctrl` and target `targ`. -/
def cnotEquiv {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    Equiv.Perm (Fin n → Bool) where
  toFun x := if x ctrl then bitFlip targ x else x
  invFun x := if x ctrl then bitFlip targ x else x
  left_inv := cnot_involutive ctrl targ hne
  right_inv := cnot_involutive ctrl targ hne

/-- Definitional expansion of `cnotEquiv`. -/
theorem cnotEquiv_def {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) (x : Fin n → Bool) :
    cnotEquiv ctrl targ hne x = if x ctrl then bitFlip targ x else x := by
  rfl

@[simp]
theorem cnotEquiv_apply {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) (x : Fin n → Bool) :
    cnotEquiv ctrl targ hne x = if x ctrl then bitFlip targ x else x := by
  rfl

@[simp]
theorem cnotEquiv_symm {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    (cnotEquiv ctrl targ hne).symm = cnotEquiv ctrl targ hne := by
  rfl

/-- Two-qubit controlled-`NOT` (`CNOT`) gate on `QubitSpace n`. -/
noncomputable def cnotGate (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  permUnitary (cnotEquiv ctrl targ hne)

/-- Definitional expansion of `cnotGate`. -/
theorem cnotGate_def (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    cnotGate n ctrl targ hne = permUnitary (cnotEquiv ctrl targ hne) := by
  rfl

@[simp]
theorem cnotGate_apply (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (v : QubitSpace n) (x : Fin n → Bool) :
    (cnotGate n ctrl targ hne v).ofLp x =
      v.ofLp (if x ctrl then bitFlip targ x else x) := by
  rfl

@[simp, grind =]
theorem cnotGate_ket (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ) (x : Fin n → Bool) :
    cnotGate n ctrl targ hne (ket x) =
      if x ctrl then ket (bitFlip targ x) else ket x := by
  rw [cnotGate_def, ket_def, permUnitary_single, cnotEquiv_apply]
  split_ifs <;> rfl

@[simp]
theorem cnotGate_self (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ) (v : QubitSpace n) :
    cnotGate n ctrl targ hne (cnotGate n ctrl targ hne v) = v := by
  ext x; exact congrArg v.ofLp (cnot_involutive ctrl targ hne x)

/-- Squaring `cnotGate` yields the identity operator. -/
theorem cnotGate_sq (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    cnotGate n ctrl targ hne ^ 2 = 1 := by
  ext v x; simp [sq]

/-- Matrix representation of the two-qubit `CNOT` gate in the standard computational basis. -/
theorem cnotGate_two_qubit_matrix :
    LinearMap.toMatrix (computationalBasis 2) (computationalBasis 2)
      (((qubitSpaceEquivFin 2).symm.trans (cnotGate 2 0 1 (by decide))).trans
        (qubitSpaceEquivFin 2)).toLinearMap =
      (Matrix.of fun
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 1
        | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 0 :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) := by
  ext i j
  rw [cnotGate_def, permGate_matrix_entry (cnotEquiv 0 1 (by decide))
    (cnotEquiv_symm 0 1 (by decide)) i j]
  have h0 : bitsToFinEquiv 2 (cnotEquiv 0 1 (by decide) ((bitsToFinEquiv 2).symm 0)) = 0 := by
    decide
  have h1 : bitsToFinEquiv 2 (cnotEquiv 0 1 (by decide) ((bitsToFinEquiv 2).symm 1)) = 1 := by
    decide
  have h2 : bitsToFinEquiv 2 (cnotEquiv 0 1 (by decide) ((bitsToFinEquiv 2).symm 2)) = 3 := by
    decide
  have h3 : bitsToFinEquiv 2 (cnotEquiv 0 1 (by decide) ((bitsToFinEquiv 2).symm 3)) = 2 := by
    decide
  simp only [cnotEquiv_apply] at h0 h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]

private lemma mcx_involutive {n : ℕ} (ctrls : Finset (Fin n)) (targ : Fin n)
    (htarg : targ ∉ ctrls) (x : Fin n → Bool) :
    (fun y ↦ if ∀ c ∈ ctrls, y c = true then bitFlip targ y else y)
      (if ∀ c ∈ ctrls, x c = true then bitFlip targ x else x) = x := by
  dsimp only
  split_ifs with h1 h2
  · exact bitFlip_bitFlip targ x
  · exfalso; apply h2; intro c hc
    rw [bitFlip_ne x (fun h : c = targ ↦ htarg (h ▸ hc))]; exact h1 c hc
  · rfl

/-- Multi-controlled `NOT` (`MCX`) permutation with control set `ctrls` and target `targ`. -/
def mcxEquiv {n : ℕ} (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls) :
    Equiv.Perm (Fin n → Bool) where
  toFun x := if ∀ c ∈ ctrls, x c = true then bitFlip targ x else x
  invFun x := if ∀ c ∈ ctrls, x c = true then bitFlip targ x else x
  left_inv := mcx_involutive ctrls targ htarg
  right_inv := mcx_involutive ctrls targ htarg

/-- Definitional expansion of `mcxEquiv`. -/
theorem mcxEquiv_def {n : ℕ} (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls)
    (x : Fin n → Bool) :
    mcxEquiv ctrls targ htarg x =
      if ∀ c ∈ ctrls, x c = true then bitFlip targ x else x := by
  rfl

@[simp]
theorem mcxEquiv_apply {n : ℕ} (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls)
    (x : Fin n → Bool) :
    mcxEquiv ctrls targ htarg x =
      if ∀ c ∈ ctrls, x c = true then bitFlip targ x else x := by
  rfl

@[simp]
theorem mcxEquiv_symm {n : ℕ} (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls) :
    (mcxEquiv ctrls targ htarg).symm = mcxEquiv ctrls targ htarg := by
  rfl

/-- Multi-controlled `NOT` (`MCX`) gate acting on `targ` controlled by `ctrls`. -/
noncomputable def mcxGate (n : ℕ) (ctrls : Finset (Fin n)) (targ : Fin n)
    (htarg : targ ∉ ctrls) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  permUnitary (mcxEquiv ctrls targ htarg)

/-- Definitional expansion of `mcxGate`. -/
theorem mcxGate_def (n : ℕ) (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls) :
    mcxGate n ctrls targ htarg = permUnitary (mcxEquiv ctrls targ htarg) := by
  rfl

@[simp]
theorem mcxGate_apply (n : ℕ) (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls)
    (v : QubitSpace n) (x : Fin n → Bool) :
    (mcxGate n ctrls targ htarg v).ofLp x =
      v.ofLp (if ∀ c ∈ ctrls, x c = true then bitFlip targ x else x) := by
  rfl

@[simp, grind =]
theorem mcxGate_ket (n : ℕ) (ctrls : Finset (Fin n)) (targ : Fin n)
    (htarg : targ ∉ ctrls) (x : Fin n → Bool) :
    mcxGate n ctrls targ htarg (ket x) =
      if ∀ c ∈ ctrls, x c = true then ket (bitFlip targ x) else ket x := by
  rw [mcxGate_def, ket_def, permUnitary_single, mcxEquiv_apply]
  split_ifs <;> rfl

/-- `MCX` with empty control set reduces to the single-qubit Pauli-`X` gate. -/
theorem mcxGate_empty_eq_pauliX (n : ℕ) (targ : Fin n) :
    mcxGate n ∅ targ (Finset.notMem_empty targ) = pauliXLinearIsometryEquiv targ := by
  ext v x; simp [pauliXLinearIsometryEquiv_apply]

/-- `MCX` with a singleton control set reduces to `cnotGate`. -/
theorem mcxGate_singleton_eq_cnotGate (n : ℕ) (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    mcxGate n {ctrl} targ (Finset.notMem_singleton.mpr hne.symm) =
      cnotGate n ctrl targ hne := by
  ext v x; simp

@[simp]
theorem mcxGate_self (n : ℕ) (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls)
    (v : QubitSpace n) :
    mcxGate n ctrls targ htarg (mcxGate n ctrls targ htarg v) = v := by
  ext x; exact congrArg v.ofLp (mcx_involutive ctrls targ htarg x)

/-- Squaring `mcxGate` yields the identity operator. -/
theorem mcxGate_sq (n : ℕ) (ctrls : Finset (Fin n)) (targ : Fin n) (htarg : targ ∉ ctrls) :
    mcxGate n ctrls targ htarg ^ 2 = 1 := by
  ext v x; simp [sq]

/-- Two `MCX` gates commute whenever neither target lies in the other's control set. -/
theorem mcxGate_comm {n : ℕ} (ctrls₁ : Finset (Fin n)) (targ₁ : Fin n) (htarg₁ : targ₁ ∉ ctrls₁)
    (ctrls₂ : Finset (Fin n)) (targ₂ : Fin n) (htarg₂ : targ₂ ∉ ctrls₂)
    (h12 : targ₁ ∉ ctrls₂) (h21 : targ₂ ∉ ctrls₁) (v : QubitSpace n) :
    mcxGate n ctrls₁ targ₁ htarg₁ (mcxGate n ctrls₂ targ₂ htarg₂ v) =
      mcxGate n ctrls₂ targ₂ htarg₂ (mcxGate n ctrls₁ targ₁ htarg₁ v) := by
  ext x
  simp only [mcxGate_apply]
  have hcond1 : (∀ c ∈ ctrls₂,
      (if ∀ d ∈ ctrls₁, x d = true then bitFlip targ₁ x else x) c = true) ↔
      (∀ c ∈ ctrls₂, x c = true) := by
    refine forall₂_congr fun c hc ↦ ?_
    have hne : c ≠ targ₁ := fun h ↦ by subst h; exact h12 hc
    split_ifs <;> simp [bitFlip_ne x hne]
  have hcond2 : (∀ c ∈ ctrls₁,
      (if ∀ d ∈ ctrls₂, x d = true then bitFlip targ₂ x else x) c = true) ↔
      (∀ c ∈ ctrls₁, x c = true) := by
    refine forall₂_congr fun c hc ↦ ?_
    have hne : c ≠ targ₂ := fun h ↦ by subst h; exact h21 hc
    split_ifs <;> simp [bitFlip_ne x hne]
  simp only [hcond1, hcond2]
  split_ifs with h1 h2
  · rw [bitFlip_comm]
  · rfl
  · rfl
  · rfl

/-- Multi-controlled `Z` (`MCZ`) gate flipping phase when all qubits in `qubits` are `true`. -/
noncomputable def mczGate (n : ℕ) (qubits : Finset (Fin n)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.phaseFlip (fun x ↦ ∀ q ∈ qubits, x q = true)

/-- Definitional expansion of `mczGate`. -/
theorem mczGate_def (n : ℕ) (qubits : Finset (Fin n)) :
    mczGate n qubits = QuantumQuery.phaseFlip (fun x ↦ ∀ q ∈ qubits, x q = true) := by
  rfl

@[simp]
theorem mczGate_apply (n : ℕ) (qubits : Finset (Fin n)) (v : QubitSpace n)
    (x : Fin n → Bool) :
    (mczGate n qubits v).ofLp x =
      if ∀ q ∈ qubits, x q = true then -v.ofLp x else v.ofLp x := by
  rfl

@[simp, grind =]
theorem mczGate_ket (n : ℕ) (qubits : Finset (Fin n)) (x : Fin n → Bool) :
    mczGate n qubits (ket x) =
      if ∀ q ∈ qubits, x q = true then -ket x else ket x := by
  ext y
  rw [mczGate_apply]
  by_cases hy : y = x
  · subst hy; split_ifs <;> simp
  · split_ifs <;> simp [ket_apply, hy]

/-- Singleton `MCZ` equals the single-qubit Pauli-`Z` gate `pauliZLinearIsometryEquiv`. -/
theorem mczGate_singleton_eq_pauliZ (n : ℕ) (k : Fin n) :
    mczGate n {k} = pauliZLinearIsometryEquiv k := by
  ext v x
  rw [mczGate_apply, pauliZLinearIsometryEquiv_apply, pauliZOp_apply]
  cases hx : x k <;> simp [hx]

/-- Matrix representation of the two-qubit `MCZ` gate in the standard computational basis. -/
theorem mczGate_two_qubit_matrix :
    LinearMap.toMatrix (computationalBasis 2) (computationalBasis 2)
      (((qubitSpaceEquivFin 2).symm.trans (mczGate 2 Finset.univ)).trans
        (qubitSpaceEquivFin 2)).toLinearMap =
      (Matrix.of fun
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0
        | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => -1 :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) := by
  ext i j
  rw [mczGate_def, diagGate_matrix_entry (fun x : Fin 2 → Bool ↦ ∀ q ∈ Finset.univ, x q = true)
    i j]
  have h0 : (bitsToFinEquiv 2).symm 0 = ![false, false] := by decide
  have h1 : (bitsToFinEquiv 2).symm 1 = ![false, true] := by decide
  have h2 : (bitsToFinEquiv 2).symm 2 = ![true, false] := by decide
  have h3 : (bitsToFinEquiv 2).symm 3 = ![true, true] := by decide
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]

@[simp]
theorem mczGate_self (n : ℕ) (qubits : Finset (Fin n)) (v : QubitSpace n) :
    mczGate n qubits (mczGate n qubits v) = v := by
  ext x
  rw [mczGate_apply, mczGate_apply]
  split_ifs <;> simp

/-- Squaring `mczGate` yields the identity operator. -/
theorem mczGate_sq (n : ℕ) (qubits : Finset (Fin n)) : mczGate n qubits ^ 2 = 1 := by
  ext v x; simp [sq]

/-- Single-qubit `NOT` action on a superposition `α |0⟩ + β |1⟩`. -/
theorem pauliX_one_qubit_superposition (α β : ℂ) :
    pauliXLinearIsometryEquiv (0 : Fin 1) (α • ket ![false] + β • ket ![true]) =
      β • ket ![false] + α • ket ![true] := by
  have hb0 : bitFlip (0 : Fin 1) ![false] = ![true] := by decide
  have hb1 : bitFlip (0 : Fin 1) ![true] = ![false] := by decide
  simp [pauliXLinearIsometryEquiv_apply, pauliXOp_ket, hb0, hb1, add_comm]

/-- Single-qubit `Z` action on a superposition `α |0⟩ + β |1⟩`. -/
theorem pauliZ_one_qubit_superposition (α β : ℂ) :
    pauliZLinearIsometryEquiv (0 : Fin 1) (α • ket ![false] + β • ket ![true]) =
      α • ket ![false] - β • ket ![true] := by
  simp [pauliZLinearIsometryEquiv_apply, pauliZOp_ket, bitSpin_false, bitSpin_true, sub_eq_add_neg]

/-- Two-qubit `CNOT` action on a general 2-qubit state. -/
theorem cnotGate_two_qubit_superposition (a00 a01 a10 a11 : ℂ) :
    cnotGate 2 0 1 (by decide)
      (a00 • ket ![false, false] + a01 • ket ![false, true] +
        a10 • ket ![true, false] + a11 • ket ![true, true]) =
      a00 • ket ![false, false] + a01 • ket ![false, true] +
        a11 • ket ![true, false] + a10 • ket ![true, true] := by
  have hc00 : (![false, false] : Fin 2 → Bool) 0 = false := rfl
  have hc01 : (![false, true] : Fin 2 → Bool) 0 = false := rfl
  have hc10 : (![true, false] : Fin 2 → Bool) 0 = true := rfl
  have hc11 : (![true, true] : Fin 2 → Bool) 0 = true := rfl
  have hb10 : bitFlip (1 : Fin 2) ![true, false] = ![true, true] := by decide
  have hb11 : bitFlip (1 : Fin 2) ![true, true] = ![true, false] := by decide
  simp only [map_add, map_smul, cnotGate_ket, hc00, hc01, hc10, hc11, hb10, hb11,
    Bool.false_eq_true, ↓reduceIte]
  abel

/-- Two-qubit `MCZ` action on a general 2-qubit state. -/
theorem mczGate_two_qubit_superposition (a00 a01 a10 a11 : ℂ) :
    mczGate 2 Finset.univ
      (a00 • ket ![false, false] + a01 • ket ![false, true] +
        a10 • ket ![true, false] + a11 • ket ![true, true]) =
      a00 • ket ![false, false] + a01 • ket ![false, true] +
        a10 • ket ![true, false] - a11 • ket ![true, true] := by
  have h00 : ¬ ∀ q ∈ (Finset.univ : Finset (Fin 2)), (![false, false] : Fin 2 → Bool) q = true := by
    decide
  have h01 : ¬ ∀ q ∈ (Finset.univ : Finset (Fin 2)), (![false, true] : Fin 2 → Bool) q = true := by
    decide
  have h10 : ¬ ∀ q ∈ (Finset.univ : Finset (Fin 2)), (![true, false] : Fin 2 → Bool) q = true := by
    decide
  have h11 : ∀ q ∈ (Finset.univ : Finset (Fin 2)), (![true, true] : Fin 2 → Bool) q = true := by
    decide
  simp only [map_add, map_smul, mczGate_ket, h00, h01, h10, eq_true h11, ↓reduceIte, smul_neg,
    sub_eq_add_neg]

/-! ### Hadamard Gates and Tensor-Product Walsh–Hadamard Transform -/

private lemma update_update_same {n : ℕ} (x : Fin n → Bool) (k : Fin n) (a b : Bool) :
    Function.update (Function.update x k a) k b = Function.update x k b := by
  ext i; by_cases h : i = k <;> simp [h]

private lemma update_self_eq {n : ℕ} {x : Fin n → Bool} {k : Fin n} {a : Bool}
    (hk : x k = a) : Function.update x k a = x := by
  ext i
  by_cases hi : i = k
  · subst hi; simp [hk]
  · simp [hi]

private noncomputable def hadamardRaw {n : ℕ} (k : Fin n) (v : QubitSpace n) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (v.ofLp (Function.update x k false) + (if x k then (-1 : ℂ) else 1) *
        v.ofLp (Function.update x k true))

private lemma hadamardRaw_involutive {n : ℕ} (k : Fin n) (v : QubitSpace n) :
    hadamardRaw k (hadamardRaw k v) = v := by
  ext x
  have h0 : Function.update x k false k = false := Function.update_self k false x
  have h1 : Function.update x k true k = true := Function.update_self k true x
  have hs : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [hadamardRaw, WithLp.ofLp_toLp, h0, h1, update_update_same,
    Bool.false_eq_true, ↓reduceIte]
  cases hk : x k
  · rw [update_self_eq hk]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (v.ofLp x + v.ofLp (Function.update x k true)) +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v.ofLp x + -1 * v.ofLp (Function.update x k true)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (2 * v.ofLp x) := by ring
      _ = v.ofLp x := by rw [hs]; ring
  · rw [update_self_eq hk]
    simp only [↓reduceIte, one_mul, neg_one_mul]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (v.ofLp (Function.update x k false) + v.ofLp x) +
            -(((1 / Real.sqrt 2 : ℝ) : ℂ) * (v.ofLp (Function.update x k false) + -v.ofLp x)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (2 * v.ofLp x) := by ring
      _ = v.ofLp x := by rw [hs]; ring

/-- Single-qubit Hadamard gate acting on qubit `k : Fin n`. -/
noncomputable def hadamardGate (n : ℕ) (k : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    { toFun := hadamardRaw k
      map_add' := fun u v ↦ by
        ext x
        simp only [hadamardRaw, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
        ring
      map_smul' := fun c v ↦ by
        ext x
        simp only [hadamardRaw, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring
      invFun := hadamardRaw k
      left_inv := hadamardRaw_involutive k
      right_inv := hadamardRaw_involutive k }
  norm_map' v := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    have hsum :
        (∑ x : Fin n → Bool, ‖v.ofLp x‖ ^ 2) + (∑ x : Fin n → Bool, ‖v.ofLp x‖ ^ 2) =
          (∑ x : Fin n → Bool, ‖(hadamardRaw k v).ofLp x‖ ^ 2) +
          (∑ x : Fin n → Bool, ‖(hadamardRaw k v).ofLp x‖ ^ 2) := by
      conv_lhs => arg 2; rw [← Equiv.sum_comp (bitFlipEquiv k)]
      conv_rhs => arg 2; rw [← Equiv.sum_comp (bitFlipEquiv k)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_pow,
          Real.sq_sqrt (by norm_num)]
      have hbf : bitFlipEquiv k x = bitFlip k x := bitFlipEquiv_apply k x
      have hbf_self : bitFlip k x k = !x k := bitFlip_same k x
      have hbf_upd : ∀ b : Bool, Function.update (bitFlip k x) k b = Function.update x k b :=
        fun b ↦ by rw [bitFlip_apply, update_update_same]
      simp only [hadamardRaw, WithLp.ofLp_toLp, hbf, hbf_self, hbf_upd]
      cases hk : x k
      · have hbf_eq : bitFlip k x = Function.update x k true := by
          rw [bitFlip_apply, hk, Bool.not_false]
        rw [update_self_eq hk, hbf_eq]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
          norm_mul, mul_pow, hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
        ring
      · have hbf_eq : bitFlip k x = Function.update x k false := by
          rw [bitFlip_apply, hk, Bool.not_true]
        rw [update_self_eq hk, hbf_eq]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
          norm_mul, mul_pow, hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
        ring
    have hnorm : ∀ w : QubitSpace n,
        ∑ x : Fin n → Bool, ‖w.ofLp x‖ ^ 2 = ∑ x : Fin n → Bool, ‖w.ofLp x‖ ^ 2 := fun _ ↦ rfl
    change ∑ i : Fin n → Bool, ‖(hadamardRaw k v).ofLp i‖ ^ 2 =
      ∑ i : Fin n → Bool, ‖v.ofLp i‖ ^ 2
    linarith

/-- Definitional coordinate formula for `hadamardGate`. -/
theorem hadamardGate_def (n : ℕ) (k : Fin n) (v : QubitSpace n) (x : Fin n → Bool) :
    (hadamardGate n k v).ofLp x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (v.ofLp (Function.update x k false) + (if x k then (-1 : ℂ) else 1) *
          v.ofLp (Function.update x k true)) := by
  rfl

@[simp]
theorem hadamardGate_apply (n : ℕ) (k : Fin n) (v : QubitSpace n) (x : Fin n → Bool) :
    (hadamardGate n k v).ofLp x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (v.ofLp (Function.update x k false) + (if x k then (-1 : ℂ) else 1) *
          v.ofLp (Function.update x k true)) := by
  rfl

@[simp]
theorem hadamardGate_self (n : ℕ) (k : Fin n) (v : QubitSpace n) :
    hadamardGate n k (hadamardGate n k v) = v :=
  hadamardRaw_involutive k v

/-- Squaring `hadamardGate` yields the identity operator. -/
theorem hadamardGate_sq (n : ℕ) (k : Fin n) : hadamardGate n k ^ 2 = 1 := by
  ext v x; simp [sq]

/-- Single-qubit Hadamard transformation on `α |0⟩ + β |1⟩`. -/
theorem hadamardOne_apply (α β : ℂ) :
    hadamardGate 1 0 (α • ket ![false] + β • ket ![true]) =
      (α / Real.sqrt 2) • (ket ![false] + ket ![true]) +
        (β / Real.sqrt 2) • (ket ![false] - ket ![true]) := by
  have hu00 : Function.update (![false] : Fin 1 → Bool) 0 false = ![false] := by decide
  have hu01 : Function.update (![false] : Fin 1 → Bool) 0 true = ![true] := by decide
  have hu10 : Function.update (![true] : Fin 1 → Bool) 0 false = ![false] := by decide
  have hu11 : Function.update (![true] : Fin 1 → Bool) 0 true = ![true] := by decide
  have hne : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  ext x
  cases hx0 : x 0
  · have hx : x = ![false] := by ext i; fin_cases i; exact hx0
    subst hx; simp [hu00, hu01, hne, hne.symm, div_eq_mul_inv]
  · have hx : x = ![true] := by ext i; fin_cases i; exact hx0
    subst hx; simp [hu10, hu11, hne, hne.symm, div_eq_mul_inv]

/-- Entanglement of the two-qubit Bell state produced by `H` followed by `CNOT`. -/
theorem cnotGate_entangles_bell_state :
    ¬ ∃ (a b : Bool → ℂ), ∀ x : Fin 2 → Bool,
      (cnotGate 2 0 1 (by decide) (hadamardGate 2 0 (ket (fun _ ↦ false)))).ofLp x =
        a (x 0) * b (x 1) := by
  rintro ⟨a, b, hab⟩
  have hzero : (fun _ : Fin 2 ↦ false) = ![false, false] := by ext i; fin_cases i <;> rfl
  have h00 : a false * b false = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have h := (hab ![false, false]).symm; rw [hzero] at h
    have hu0 : Function.update (![false, false] : Fin 2 → Bool) 0 false =
        ![false, false] := by decide
    have hu1 : Function.update (![false, false] : Fin 2 → Bool) 0 true =
        ![true, false] := by decide
    have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, false] := by decide
    simpa [hu0, hu1, hne] using h
  have h01 : a false * b true = 0 := by
    have h := (hab ![false, true]).symm; rw [hzero] at h
    have hu0 : Function.update (![false, true] : Fin 2 → Bool) 0 false =
        ![false, true] := by decide
    have hu1 : Function.update (![false, true] : Fin 2 → Bool) 0 true =
        ![true, true] := by decide
    have hne1 : (![false, true] : Fin 2 → Bool) ≠ ![false, false] := by decide
    have hne2 : (![true, true] : Fin 2 → Bool) ≠ ![false, false] := by decide
    simpa [hu0, hu1, hne1, hne2] using h
  have h11 : a true * b true = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have h := (hab ![true, true]).symm; rw [hzero] at h
    have hc : bitFlip 1 (![true, true] : Fin 2 → Bool) = ![true, false] := by decide
    have hu0 : Function.update (![true, false] : Fin 2 → Bool) 0 false =
        ![false, false] := by decide
    have hu1 : Function.update (![true, false] : Fin 2 → Bool) 0 true =
        ![true, false] := by decide
    have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, false] := by decide
    simpa [hc, hu0, hu1, hne] using h
  have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have ha0 : a false ≠ 0 := fun h ↦ hne (by simpa [h] using h00.symm)
  have hb1 : b true ≠ 0 := fun h ↦ hne (by simpa [h] using h11.symm)
  exact mul_ne_zero ha0 hb1 h01

/-- Walsh–Hadamard sign character `(-1)^{⟨x, y⟩}` on `Fin n → Bool`. -/
def hadamardSign {n : ℕ} (x y : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1

/-- Definitional expansion of `hadamardSign`. -/
theorem hadamardSign_def {n : ℕ} (x y : Fin n → Bool) :
    hadamardSign x y = ∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1 := by
  rfl

@[simp]
theorem hadamardSign_false_left {n : ℕ} (y : Fin n → Bool) :
    hadamardSign (fun _ ↦ false) y = 1 := by
  simp [hadamardSign]

@[simp]
theorem hadamardSign_false_right {n : ℕ} (x : Fin n → Bool) :
    hadamardSign x (fun _ ↦ false) = 1 := by
  simp [hadamardSign]

private lemma hadamardSign_bit_xor (a b c : Bool) :
    (if (a ^^ b) && c then (-1 : ℂ) else 1) =
      (if a && c then (-1 : ℂ) else 1) * (if b && c then (-1 : ℂ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

private lemma hadamardSign_xor_left {n : ℕ} (x x' y : Fin n → Bool) :
    hadamardSign (fun i ↦ x i ^^ x' i) y = hadamardSign x y * hadamardSign x' y := by
  simp only [hadamardSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ hadamardSign_bit_xor (x i) (x' i) (y i)

private lemma hadamardSign_bitFlip {n : ℕ} (k : Fin n) (x y : Fin n → Bool) (hx : x k = true) :
    hadamardSign x (bitFlip k y) = -hadamardSign x y := by
  have hfactor : ∀ z : Fin n → Bool,
      hadamardSign x z = (if x k && z k then (-1 : ℂ) else 1) *
        ∏ i ∈ Finset.univ.erase k, if x i && z i then (-1 : ℂ) else 1 := fun z ↦ by
    rw [hadamardSign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [hfactor (bitFlip k y), hfactor y]
  have hprod :
      (∏ i ∈ Finset.univ.erase k, if x i && bitFlip k y i then (-1 : ℂ) else 1) =
      (∏ i ∈ Finset.univ.erase k, if x i && y i then (-1 : ℂ) else 1) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [bitFlip_ne y (Finset.ne_of_mem_erase hi)]
  rw [hprod, bitFlip_same, hx]
  cases y k <;> simp

private lemma sum_hadamardSign {n : ℕ} (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, hadamardSign x y) =
      if x = (fun _ ↦ false) then (2 ^ n : ℂ) else 0 := by
  by_cases hx : x = fun _ ↦ false
  · subst hx; simp [hadamardSign]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    have hex : ∃ k : Fin n, x k = true := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
    rcases hex with ⟨k, hk⟩
    have hneg : -(∑ y : Fin n → Bool, hadamardSign x y) =
        ∑ y : Fin n → Bool, hadamardSign x y := by
      symm
      conv_lhs => rw [← Equiv.sum_comp (bitFlipEquiv k)]
      simp_rw [bitFlipEquiv_apply, hadamardSign_bitFlip k x _ hk, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ y : Fin n → Bool, hadamardSign x y = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma inv_sqrt_two_pow_sq (n : ℕ) :
    ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) =
      (1 / (2 ^ n : ℂ)) := by
  have hnn : (0 : ℝ) ≤ (2 ^ n : ℕ) := Nat.cast_nonneg _
  have hpow : ((2 ^ n : ℕ) : ℝ) = (2 ^ n : ℝ) := by push_cast; rfl
  rw [← Complex.ofReal_mul, one_div_mul_one_div, ← hpow, Real.mul_self_sqrt hnn, hpow]
  push_cast; rfl

private lemma bool_xor_eq_false_iff {n : ℕ} (y z : Fin n → Bool) :
    (fun i ↦ y i ^^ z i) = (fun _ ↦ false) ↔ y = z := by
  simp only [funext_iff]
  exact forall_congr' fun i ↦ by cases y i <;> cases z i <;> simp

private noncomputable def hadamardTensorRaw (n : ℕ) (v : QubitSpace n) : QubitSpace n :=
  WithLp.toLp 2 fun y ↦
    ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ∑ x : Fin n → Bool, hadamardSign x y * v.ofLp x

private lemma hadamardTensorRaw_involutive (n : ℕ) (v : QubitSpace n) :
    hadamardTensorRaw n (hadamardTensorRaw n v) = v := by
  ext z
  simp only [hadamardTensorRaw, WithLp.ofLp_toLp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ x y : Fin n → Bool,
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * (hadamardSign x z *
        (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * (hadamardSign y x * v.ofLp y))) =
      (1 / (2 ^ n : ℂ)) * hadamardSign (fun i ↦ y i ^^ z i) x * v.ofLp y := by
    intro x y
    have hsymm : hadamardSign x z = hadamardSign z x := by
      simp only [hadamardSign, Bool.and_comm]
    calc ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * (hadamardSign x z *
          (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * (hadamardSign y x * v.ofLp y)))
      _ = (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)) *
          (hadamardSign y x * hadamardSign z x) * v.ofLp y := by rw [hsymm]; ring
      _ = (1 / (2 ^ n : ℂ)) * hadamardSign (fun i ↦ y i ^^ z i) x * v.ofLp y := by
          rw [inv_sqrt_two_pow_sq n, ← hadamardSign_xor_left]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_hadamardSign, bool_xor_eq_false_iff]
  have hne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  simp [hne]

/-- `n`-qubit tensor-product Hadamard gate `H^{⊗ n}`. -/
noncomputable def hadamardTensor (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    { toFun := hadamardTensorRaw n
      map_add' := fun u v ↦ by
        ext y
        simp only [hadamardTensorRaw, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext y
        simp only [hadamardTensorRaw, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      invFun := hadamardTensorRaw n
      left_inv := hadamardTensorRaw_involutive n
      right_inv := hadamardTensorRaw_involutive n }
  norm_map' v := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z := fun z ↦ by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    apply Complex.ofReal_injective
    push_cast
    change ∑ y : Fin n → Bool, ((‖(hadamardTensorRaw n v).ofLp y‖ : ℂ) ^ 2) =
      ∑ x : Fin n → Bool, ((‖v.ofLp x‖ : ℂ) ^ 2)
    simp only [hnorm, hadamardTensorRaw, WithLp.ofLp_toLp, map_mul, Complex.conj_ofReal, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    have hconjSign : ∀ x y : Fin n → Bool, starRingEnd ℂ (hadamardSign x y) = hadamardSign x y :=
      fun x y ↦ by
        simp only [hadamardSign, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> norm_num
    have hterm : ∀ x x' y : Fin n → Bool,
        ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) *
          (starRingEnd ℂ (hadamardSign x' y) * starRingEnd ℂ (v.ofLp x')) *
          (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * (hadamardSign x y * v.ofLp x)) =
        (1 / (2 ^ n : ℂ)) * hadamardSign (fun i ↦ x' i ^^ x i) y *
          (starRingEnd ℂ (v.ofLp x') * v.ofLp x) :=
      fun x x' y ↦ calc
        ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) *
          (starRingEnd ℂ (hadamardSign x' y) * starRingEnd ℂ (v.ofLp x')) *
            (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * (hadamardSign x y * v.ofLp x))
          = (((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ)) *
              (hadamardSign x' y * hadamardSign x y) * (starRingEnd ℂ (v.ofLp x') * v.ofLp x) := by
              rw [hconjSign]; ring
        _ = (1 / (2 ^ n : ℂ)) * hadamardSign (fun i ↦ x' i ^^ x i) y *
              (starRingEnd ℂ (v.ofLp x') * v.ofLp x) := by
              rw [inv_sqrt_two_pow_sq n, ← hadamardSign_xor_left]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_hadamardSign, bool_xor_eq_false_iff]
    have hne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, one_div_mul_cancel hne, one_mul]

/-- Definitional coordinate expansion of `hadamardTensor`. -/
theorem hadamardTensor_def (n : ℕ) (v : QubitSpace n) (y : Fin n → Bool) :
    (hadamardTensor n v).ofLp y =
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ∑ x : Fin n → Bool, hadamardSign x y * v.ofLp x := by
  rfl

@[simp]
theorem hadamardTensor_apply (n : ℕ) (v : QubitSpace n) (y : Fin n → Bool) :
    (hadamardTensor n v).ofLp y =
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) * ∑ x : Fin n → Bool, hadamardSign x y * v.ofLp x := by
  rfl

@[simp]
theorem hadamardTensor_self (n : ℕ) (v : QubitSpace n) :
    hadamardTensor n (hadamardTensor n v) = v :=
  hadamardTensorRaw_involutive n v

/-- Squaring `hadamardTensor` yields the identity operator. -/
theorem hadamardTensor_sq (n : ℕ) : hadamardTensor n ^ 2 = 1 := by
  ext v x; simp [sq]

/-- Applying `H^{⊗ n}` to `|0⋯0⟩` produces the uniform superposition over all basis states. -/
theorem hadamardTensor_zero (n : ℕ) :
    hadamardTensor n (ket (fun _ ↦ false)) =
      ((1 / Real.sqrt (2 ^ n) : ℝ) : ℂ) • ∑ x : Fin n → Bool, ket x := by
  ext y
  simp only [hadamardTensor_apply, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hadamardSign_false_left, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ x : Fin n → Bool, (ket x).ofLp y) = 1 := by
    simp [ket_apply]
  have hsum' : (∑ x : Fin n → Bool, ket x).ofLp y = 1 := by
    rw [← hsum]
    clear hsum
    induction (Finset.univ : Finset (Fin n → Bool)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
  rw [hsum', mul_one]

/-- Verification of the 3-qubit `NOT`, `CNOT`, `CCNOT`, `Z`, and `MCZ` gate sequence starting
from `|000⟩`. -/
theorem figureGateExample_trace :
    mczGate 3 {0, 1, 2}
      (pauliZLinearIsometryEquiv (0 : Fin 3)
        (mcxGate 3 {0, 1} 2 (by decide)
          (cnotGate 3 0 2 (by decide)
            (pauliXLinearIsometryEquiv (0 : Fin 3) (ket (fun _ ↦ false)))))) =
      -ket ![true, false, true] := by
  have h0 : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by
    ext i; fin_cases i <;> rfl
  have h1 : pauliXLinearIsometryEquiv (0 : Fin 3) (ket ![false, false, false]) =
      ket ![true, false, false] := by
    rw [pauliXLinearIsometryEquiv_apply, pauliXOp_ket]
    congr 1; decide
  have h2 : cnotGate 3 0 2 (by decide) (ket ![true, false, false]) =
      ket ![true, false, true] := by
    rw [cnotGate_ket]
    have hc : (![true, false, false] : Fin 3 → Bool) 0 = true := rfl
    simp only [hc, ↓reduceIte]
    congr 1; decide
  have h3 : mcxGate 3 {0, 1} 2 (by decide) (ket ![true, false, true]) =
      ket ![true, false, true] := by
    rw [mcxGate_ket]
    have hnf : ¬ ∀ c ∈ ({0, 1} : Finset (Fin 3)),
        (![true, false, true] : Fin 3 → Bool) c = true := by decide
    simp only [hnf, ↓reduceIte]
  have h4 : pauliZLinearIsometryEquiv (0 : Fin 3) (ket ![true, false, true]) =
      -ket ![true, false, true] := by
    rw [pauliZLinearIsometryEquiv_apply, pauliZOp_ket]
    have hz : bitSpin ((![true, false, true] : Fin 3 → Bool) 0) = -1 := by simp [bitSpin_true]
    rw [hz]; simp
  have h5 : mczGate 3 {0, 1, 2} (-ket ![true, false, true]) = -ket ![true, false, true] := by
    rw [map_neg, mczGate_ket]
    have hnf : ¬ ∀ q ∈ ({0, 1, 2} : Finset (Fin 3)),
        (![true, false, true] : Fin 3 → Bool) q = true := by decide
    simp only [hnf, ↓reduceIte]
  rw [h0, h1, h2, h3, h4, h5]

end Papers.arxiv_2310_05013
