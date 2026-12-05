module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben DalFavero, Rahul Sarkar, Jeremiah
   Rowland, Daan Camps, Nicolas Sawaya, Ryan LaRose, "Measurement reduction for expectation
   values via fine-grained commutativity", arXiv:2312.11840, https://arxiv.org/abs/2312.11840.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fine-Grained ($k$-)Commutativity and Clifford Diagonalization

This module defines the shared mathematical objects used across the Lean 4 formalization of
DalFavero, Sarkar, Rowland, Camps, Sawaya, and LaRose, *Measurement reduction for expectation
values via fine-grained commutativity* (`arXiv:2312.11840`):

1. Phase equivalence (`SameModPhase`), coordinate-slice Pauli restrictions (`restrictSlice`),
   qubit reindexing (`reindexPauli`), $k$-commutativity (`KCommute`, Definition 1,
   `main.tex:216-218`), and variable-block $(k_1, \dots, k_m)$-commutativity
   (`BlockTupleCommute`, `main.tex:236`) built directly on `InformationTheory.Coding.PauliOp`
   from `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`.
2. The Boolean-indexed computational-basis Pauli matrix representation (`pauliBoolMatrix`),
   the $n$-qubit Clifford group (`CliffordGroup`, `main.tex:503`), the single-qubit phase gate
   `gateS`, the Clifford gate basis `cliffordGateBasis` = $\{\mathrm{CNOT}, H, S, I\}$,
   and the set `cliffordReachable n d` of $n$-qubit unitaries realized by $d$-gate circuits
   (`Cslib.Quantum.Circuit`), together with simultaneous diagonalization (`IsDiagonalizedBy`).

## Main definitions

* `Papers.arxiv_2312_11840.phaseShift`, `Papers.arxiv_2312_11840.SameModPhase`
* `Papers.arxiv_2312_11840.restrictSlice`, `Papers.arxiv_2312_11840.reindexPauli`
* `Papers.arxiv_2312_11840.KCommute`, `Papers.arxiv_2312_11840.BlockTupleCommute`
* `Papers.arxiv_2312_11840.pauliBoolMatrix`, `Papers.arxiv_2312_11840.CliffordGroup`
* `Papers.arxiv_2312_11840.gateS`, `Papers.arxiv_2312_11840.cliffordGateBasis`,
  `Papers.arxiv_2312_11840.cliffordReachable`, `Papers.arxiv_2312_11840.IsDiagonalizedBy`
-/

public section

namespace Papers.arxiv_2312_11840

open InformationTheory.Coding Cslib.Quantum
open scoped Matrix

section PauliPhaseAndSlice

variable {ι κ : Type*}

/-- Global quarter-turn phase operator `i ^ α • I` in the Pauli group `PauliOp ι`. -/
def phaseShift (α : ZMod 4) : PauliOp ι := ⟨α, 0, 0⟩

@[simp]
theorem phase_phaseShift (α : ZMod 4) : (phaseShift (ι := ι) α).phase = α := by rfl

@[simp]
theorem xVec_phaseShift (α : ZMod 4) : (phaseShift (ι := ι) α).xVec = 0 := by rfl

@[simp]
theorem zVec_phaseShift (α : ZMod 4) : (phaseShift (ι := ι) α).zVec = 0 := by rfl

@[simp]
theorem symplecticVec_phaseShift (α : ZMod 4) :
    (phaseShift (ι := ι) α).symplecticVec = 0 := by
  ext q <;> simp [PauliOp.symplecticVec_apply]

@[simp]
theorem phaseShift_zero : (phaseShift 0 : PauliOp ι) = 1 := by rfl

@[simp]
theorem phaseShift_two : (phaseShift 2 : PauliOp ι) = PauliOp.negOne := by
  ext q <;> simp

/-- Two Pauli operators are equal modulo global phase factors (`±1, ±i`) iff they share the same
binary symplectic vector. -/
def SameModPhase (P Q : PauliOp ι) : Prop :=
  P.symplecticVec = Q.symplecticVec

theorem sameModPhase_iff (P Q : PauliOp ι) : SameModPhase P Q ↔ P.symplecticVec = Q.symplecticVec :=
  by rfl

theorem sameModPhase_refl (P : PauliOp ι) : SameModPhase P P := by rfl

theorem sameModPhase_symm {P Q : PauliOp ι} (h : SameModPhase P Q) : SameModPhase Q P :=
  h.symm

theorem sameModPhase_trans {P Q R : PauliOp ι} (h₁ : SameModPhase P Q)
    (h₂ : SameModPhase Q R) : SameModPhase P R :=
  h₁.trans h₂

theorem xVec_eq_of_symplecticVec_eq {P Q : PauliOp ι} (h : P.symplecticVec = Q.symplecticVec) :
    P.xVec = Q.xVec := by
  funext q
  have hq := congrFun h q
  simp only [PauliOp.symplecticVec_apply, Prod.mk.injEq] at hq
  exact hq.1

theorem zVec_eq_of_symplecticVec_eq {P Q : PauliOp ι} (h : P.symplecticVec = Q.symplecticVec) :
    P.zVec = Q.zVec := by
  funext q
  have hq := congrFun h q
  simp only [PauliOp.symplecticVec_apply, Prod.mk.injEq] at hq
  exact hq.2

theorem xVec_eq_of_sameModPhase {P Q : PauliOp ι} (h : SameModPhase P Q) : P.xVec = Q.xVec :=
  xVec_eq_of_symplecticVec_eq ((sameModPhase_iff P Q).mp h)

theorem zVec_eq_of_sameModPhase {P Q : PauliOp ι} (h : SameModPhase P Q) : P.zVec = Q.zVec :=
  zVec_eq_of_symplecticVec_eq ((sameModPhase_iff P Q).mp h)

section FinitePhase

variable [Fintype ι]

@[simp]
theorem xVec_ofLocalFactors (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) (q : ι) :
    (PauliOp.ofLocalFactors α f).xVec q = (f q).1 := by
  have h := congrFun (PauliOp.symplecticVec_ofLocalFactors α f) q
  simp only [PauliOp.symplecticVec_apply] at h
  exact congrArg Prod.fst h

@[simp]
theorem zVec_ofLocalFactors (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) (q : ι) :
    (PauliOp.ofLocalFactors α f).zVec q = (f q).2 := by
  have h := congrFun (PauliOp.symplecticVec_ofLocalFactors α f) q
  simp only [PauliOp.symplecticVec_apply] at h
  exact congrArg Prod.snd h

@[simp]
theorem phaseShift_mul (α : ZMod 4) (P : PauliOp ι) :
    phaseShift α * P = ⟨α + P.phase, P.xVec, P.zVec⟩ := by
  ext q <;> simp [phaseShift]

@[simp]
theorem mul_phaseShift (P : PauliOp ι) (α : ZMod 4) :
    P * phaseShift α = ⟨P.phase + α, P.xVec, P.zVec⟩ := by
  ext q <;> simp [phaseShift]

theorem phaseShift_mul_comm (α : ZMod 4) (P : PauliOp ι) :
    phaseShift α * P = P * phaseShift α := by
  ext q <;> simp [add_comm]

theorem phaseShift_mul_phaseShift (α β : ZMod 4) :
    (phaseShift α : PauliOp ι) * phaseShift β = phaseShift (α + β) := by
  ext q <;> simp [phaseShift]

/-- Two Pauli operators share the same binary symplectic vector iff they differ by a global phase
factor `i ^ α` (`α : ZMod 4`). -/
theorem sameModPhase_iff_exists_phase (P Q : PauliOp ι) :
    SameModPhase P Q ↔ ∃ α : ZMod 4, P = phaseShift α * Q := by
  constructor
  · intro h
    refine ⟨P.phase - Q.phase, ?_⟩
    have hx := xVec_eq_of_sameModPhase h
    have hz := zVec_eq_of_sameModPhase h
    ext q
    · simp [sub_add_cancel]
    · simp [hx]
    · simp [hz]
  · rintro ⟨α, rfl⟩
    change (phaseShift α * Q).symplecticVec = Q.symplecticVec
    rw [PauliOp.symplecticVec_mul, symplecticVec_phaseShift, zero_add]

/-- Commutativity of Pauli operators depends only on their classes modulo phase factors. -/
theorem commute_congr_sameModPhase {P₁ P₂ Q₁ Q₂ : PauliOp ι}
    (hP : SameModPhase P₁ P₂) (hQ : SameModPhase Q₁ Q₂) :
    Commute P₁ Q₁ ↔ Commute P₂ Q₂ := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.commute_iff_symplecticInner_eq_zero,
    hP, hQ]

end FinitePhase

/-- Reindex the qubit register of a Pauli operator along an equivalence `e : ι ≃ κ`. -/
def reindexPauli (e : ι ≃ κ) (P : PauliOp ι) : PauliOp κ :=
  ⟨P.phase, P.xVec ∘ e.symm, P.zVec ∘ e.symm⟩

@[simp]
theorem phase_reindexPauli (e : ι ≃ κ) (P : PauliOp ι) :
    (reindexPauli e P).phase = P.phase := by rfl

@[simp]
theorem xVec_reindexPauli (e : ι ≃ κ) (P : PauliOp ι) (k : κ) :
    (reindexPauli e P).xVec k = P.xVec (e.symm k) := by rfl

@[simp]
theorem zVec_reindexPauli (e : ι ≃ κ) (P : PauliOp ι) (k : κ) :
    (reindexPauli e P).zVec k = P.zVec (e.symm k) := by rfl

theorem symplecticVec_reindexPauli (e : ι ≃ κ) (P : PauliOp ι) (k : κ) :
    (reindexPauli e P).symplecticVec k = P.symplecticVec (e.symm k) := by
  simp [PauliOp.symplecticVec_apply]

@[simp]
theorem reindexPauli_one (e : ι ≃ κ) : reindexPauli e (1 : PauliOp ι) = 1 := by
  ext k <;> rfl

@[simp]
theorem reindexPauli_symm_reindexPauli (e : ι ≃ κ) (P : PauliOp ι) :
    reindexPauli e.symm (reindexPauli e P) = P := by
  ext q <;> simp

@[simp]
theorem reindexPauli_reindexPauli_symm (e : ι ≃ κ) (P : PauliOp κ) :
    reindexPauli e (reindexPauli e.symm P) = P := by
  ext q <;> simp

/-- `reindexPauli e` is a multiplicative group isomorphism `PauliOp ι ≃* PauliOp κ`. -/
def reindexPauliMulEquiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) : PauliOp ι ≃* PauliOp κ where
  toFun := reindexPauli e
  invFun := reindexPauli e.symm
  left_inv := reindexPauli_symm_reindexPauli e
  right_inv := reindexPauli_reindexPauli_symm e
  map_mul' P Q := by
    ext k
    · simp only [phase_reindexPauli, PauliOp.phase_mul, xVec_reindexPauli, zVec_reindexPauli]
      have hsum : (∑ q : ι, P.zVec q * Q.xVec q) = ∑ k : κ, P.zVec (e.symm k) * Q.xVec (e.symm k) :=
        (Fintype.sum_equiv e.symm (fun k ↦ P.zVec (e.symm k) * Q.xVec (e.symm k))
          (fun q ↦ P.zVec q * Q.xVec q) fun _ ↦ rfl).symm
      rw [hsum]
    · rfl
    · rfl

theorem commute_reindexPauli_iff [Fintype ι] [Fintype κ] (e : ι ≃ κ) (P Q : PauliOp ι) :
    Commute (reindexPauli e P) (reindexPauli e Q) ↔ Commute P Q := by
  change Commute (reindexPauliMulEquiv e P) (reindexPauliMulEquiv e Q) ↔ Commute P Q
  exact ⟨fun h ↦ by
    have h' := h.map (reindexPauliMulEquiv e).symm.toMonoidHom
    simpa [reindexPauliMulEquiv] using h',
    fun h ↦ h.map (reindexPauliMulEquiv e).toMonoidHom⟩

/-- Restriction `P_{a:b}` of an `n`-qubit Pauli string `P` to qubit indices `a, a + 1, ..., b - 1`,
padding indices `≥ n` with the single-qubit identity `I` (as specified in `main.tex:214,220`). -/
def restrictSlice {n : ℕ} (a b : ℕ) (P : PauliOp (Fin n)) : PauliOp (Fin (b - a)) :=
  PauliOp.ofLocalFactors 0 fun j ↦
    if h : a + j.1 < n then P.symplecticVec ⟨a + j.1, h⟩ else (0, 0)

theorem symplecticVec_restrictSlice {n : ℕ} (a b : ℕ) (P : PauliOp (Fin n))
    (j : Fin (b - a)) :
    (restrictSlice a b P).symplecticVec j =
      if h : a + j.1 < n then P.symplecticVec ⟨a + j.1, h⟩ else (0, 0) := by
  unfold restrictSlice
  exact congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) j

theorem symplecticInner_restrictSlice {n : ℕ} (a b : ℕ) (P Q : PauliOp (Fin n)) :
    PauliOp.symplecticInner (restrictSlice a b P).symplecticVec
        (restrictSlice a b Q).symplecticVec =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ a ≤ q.1 ∧ q.1 < b),
        (P.xVec q * Q.zVec q + P.zVec q * Q.xVec q) := by
  rw [PauliOp.symplecticInner_def]
  have hterm : ∀ j : Fin (b - a),
      ((restrictSlice a b P).symplecticVec j).1 * ((restrictSlice a b Q).symplecticVec j).2 +
        ((restrictSlice a b P).symplecticVec j).2 * ((restrictSlice a b Q).symplecticVec j).1 =
      if h : a + j.1 < n then
        P.xVec ⟨a + j.1, h⟩ * Q.zVec ⟨a + j.1, h⟩ + P.zVec ⟨a + j.1, h⟩ * Q.xVec ⟨a + j.1, h⟩
      else 0 := by
    intro j
    rw [symplecticVec_restrictSlice, symplecticVec_restrictSlice]
    by_cases h : a + j.1 < n
    · simp [h, PauliOp.symplecticVec_apply]
    · simp [h]
  simp_rw [hterm]
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin (b - a) ↦ a + j.1 < n)]
  swap
  · intro j _ hne
    by_contra hnot
    exact hne (dite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
  refine Finset.sum_bij (fun j hj ↦ ⟨a + j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨Nat.le_add_right a j.1, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    ext
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨⟨q.1 - a, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · ext; exact Nat.add_sub_of_le hq.1
  · intro j hj
    have hlt : a + j.1 < n := (Finset.mem_filter.mp hj).2
    simp [hlt]

/-- Two Pauli strings commute on slice `[a, b)` iff the binary symplectic inner product over
qubits `q ∈ [a, b)` vanishes. -/
theorem commute_restrictSlice_iff {n : ℕ} (a b : ℕ) (P Q : PauliOp (Fin n)) :
    Commute (restrictSlice a b P) (restrictSlice a b Q) ↔
      ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ a ≤ q.1 ∧ q.1 < b),
        (P.xVec q * Q.zVec q + P.zVec q * Q.xVec q) = 0 := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, symplecticInner_restrictSlice]

theorem commute_restrictSlice_of_le_left {n : ℕ} {a b : ℕ} (h : n ≤ a) (P Q : PauliOp (Fin n)) :
    Commute (restrictSlice a b P) (restrictSlice a b Q) := by
  rw [commute_restrictSlice_iff]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  omega

theorem commute_restrictSlice_zero_of_le {n : ℕ} {b : ℕ} (h : n ≤ b) (P Q : PauliOp (Fin n)) :
    Commute (restrictSlice 0 b P) (restrictSlice 0 b Q) ↔ Commute P Q := by
  rw [commute_restrictSlice_iff, PauliOp.commute_iff_symplecticInner_eq_zero,
    PauliOp.symplecticInner_def]
  have hfilt : Finset.univ.filter (fun q : Fin n ↦ 0 ≤ q.1 ∧ q.1 < b) = Finset.univ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨Nat.zero_le _, lt_of_lt_of_le q.2 h⟩
  rw [hfilt]
  simp [PauliOp.symplecticVec_apply]

theorem commute_restrictSlice_split {n : ℕ} {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    {P Q : PauliOp (Fin n)}
    (h₁ : Commute (restrictSlice a c P) (restrictSlice a c Q))
    (h₂ : Commute (restrictSlice c b P) (restrictSlice c b Q)) :
    Commute (restrictSlice a b P) (restrictSlice a b Q) := by
  rw [commute_restrictSlice_iff] at h₁ h₂ ⊢
  have hunion : Finset.univ.filter (fun q : Fin n ↦ a ≤ q.1 ∧ q.1 < b) =
      Finset.univ.filter (fun q : Fin n ↦ a ≤ q.1 ∧ q.1 < c) ∪
        Finset.univ.filter (fun q : Fin n ↦ c ≤ q.1 ∧ q.1 < b) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun q : Fin n ↦ a ≤ q.1 ∧ q.1 < c))
      (Finset.univ.filter (fun q : Fin n ↦ c ≤ q.1 ∧ q.1 < b)) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    omega
  rw [hunion, Finset.sum_union hdisj, h₁, h₂, add_zero]

end PauliPhaseAndSlice

section KCommutativityDefs

/-- **Definition 1 (`def:k-commutativity`, `main.tex:216-218,220`)**:
Two `n`-qubit Pauli strings `P` and `Q` `$k$-commute` (`[P, Q]_k = 0`) if and only if their
restrictions to every consecutive `k`-qubit block `[i * k, (i + 1) * k)` commute (with indices
`≥ n` padded by identity `I` per `main.tex:214,220`). -/
def KCommute {n : ℕ} (k : ℕ) (P Q : PauliOp (Fin n)) : Prop :=
  ∀ i : ℕ, Commute (restrictSlice (i * k) ((i + 1) * k) P)
    (restrictSlice (i * k) ((i + 1) * k) Q)

theorem kCommute_iff {n : ℕ} (k : ℕ) (P Q : PauliOp (Fin n)) :
    KCommute k P Q ↔
      ∀ i : ℕ, Commute (restrictSlice (i * k) ((i + 1) * k) P)
        (restrictSlice (i * k) ((i + 1) * k) Q) := by rfl

/-- Cumulative upper endpoint `b_j = ∑_{l ≤ j} k_l` of block `j` in a block-size tuple `ks`. -/
def blockEnd {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ l : Fin m, if l ≤ j then ks l else 0

theorem blockEnd_eq_sum {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) :
    blockEnd ks j = ∑ l : Fin m, if l ≤ j then ks l else 0 := by rfl

/-- Lower endpoint `a_j = b_j - k_j` of block `j` in a block-size tuple `ks`. -/
def blockStart {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) : ℕ :=
  blockEnd ks j - ks j

theorem blockStart_eq_sub {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) :
    blockStart ks j = blockEnd ks j - ks j := by rfl

theorem ks_le_blockEnd {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) : ks j ≤ blockEnd ks j := by
  unfold blockEnd
  calc ks j = (if j ≤ j then ks j else 0) := by simp
    _ ≤ ∑ l : Fin m, if l ≤ j then ks l else 0 :=
      Finset.single_le_sum (f := fun l : Fin m ↦ if l ≤ j then ks l else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

theorem blockStart_add_eq_blockEnd {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) :
    blockStart ks j + ks j = blockEnd ks j :=
  Nat.sub_add_cancel (ks_le_blockEnd ks j)

theorem blockStart_le_blockEnd {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) :
    blockStart ks j ≤ blockEnd ks j :=
  Nat.sub_le _ _

theorem blockStart_eq_sum_lt {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) :
    blockStart ks j = ∑ l : Fin m, if l < j then ks l else 0 := by
  have hsplit : blockEnd ks j = (∑ l : Fin m, if l < j then ks l else 0) + ks j := by
    unfold blockEnd
    have hpt : ∀ l : Fin m,
        (if l ≤ j then ks l else 0) =
          (if l < j then ks l else 0) + (if l = j then ks l else 0) := by
      intro l
      rcases lt_trichotomy l j with hlt | rfl | hgt
      · simp [hlt, le_of_lt hlt, ne_of_lt hlt]
      · simp
      · simp [not_le.mpr hgt, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  rw [blockStart, hsplit, Nat.add_sub_cancel]

theorem blockEnd_le_sum {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) :
    blockEnd ks j ≤ ∑ l : Fin m, ks l := by
  unfold blockEnd
  refine Finset.sum_le_sum fun l _ ↦ ?_
  split_ifs <;> omega

theorem blockEnd_le_blockStart_of_lt {m : ℕ} (ks : Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    blockEnd ks i ≤ blockStart ks j := by
  rw [blockEnd, blockStart_eq_sum_lt]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  by_cases hli : l ≤ i
  · simp [hli, lt_of_le_of_lt hli hij]
  · simp [hli]

theorem blockStart_zero {m : ℕ} (hm : 0 < m) (ks : Fin m → ℕ) :
    blockStart ks ⟨0, hm⟩ = 0 := by
  rw [blockStart_eq_sum_lt]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hnot : ¬ l < ⟨0, hm⟩ := by change ¬ l.1 < 0; omega
  simp [hnot]

theorem blockEnd_last {m : ℕ} (hm : 0 < m) (ks : Fin m → ℕ) :
    blockEnd ks ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = ∑ l : Fin m, ks l := by
  unfold blockEnd
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hle : l ≤ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
    change l.1 ≤ m - 1; omega
  simp [hle]

/-- Every index `q < ∑ l, ks l` lies in a unique block `[blockStart ks j, blockEnd ks j)`. -/
theorem existsUnique_block_of_lt_sum {m : ℕ} (ks : Fin m → ℕ) {q : ℕ}
    (hq : q < ∑ l : Fin m, ks l) :
    ∃! j : Fin m, blockStart ks j ≤ q ∧ q < blockEnd ks j := by
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hq
  have hex : ∃ j : Fin m, q < blockEnd ks j :=
    ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, by rwa [blockEnd_last hm]⟩
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ q < blockEnd ks j
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ := s.min' hs
  have hj₀_lt : q < blockEnd ks j₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hj₀_le : blockStart ks j₀ ≤ q := by
    by_cases h0 : j₀.1 = 0
    · have hj0eq : j₀ = ⟨0, hm⟩ := Fin.ext h0
      rw [hj0eq, blockStart_zero hm]
      exact Nat.zero_le q
    · let jprev : Fin m := ⟨j₀.1 - 1, by omega⟩
      have hprev_lt : jprev < j₀ := by change j₀.1 - 1 < j₀.1; omega
      have hnotmem : jprev ∉ s := fun hmem ↦ not_lt.mpr (Finset.min'_le s jprev hmem) hprev_lt
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
      have hstart_eq : blockStart ks j₀ = blockEnd ks jprev := by
        rw [blockStart_eq_sum_lt, blockEnd]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hiff : l < j₀ ↔ l ≤ jprev := by
          change l.1 < j₀.1 ↔ l.1 ≤ j₀.1 - 1; omega
        simp [hiff]
      omega
  refine ⟨j₀, ⟨hj₀_le, hj₀_lt⟩, ?_⟩
  intro j ⟨hlo, hhi⟩
  rcases lt_trichotomy j j₀ with hlt | rfl | hgt
  · have := blockEnd_le_blockStart_of_lt ks hlt; omega
  · rfl
  · have := blockEnd_le_blockStart_of_lt ks hgt; omega

/-- Canonical equivalence `(Σ j : Fin m, Fin (ks j)) ≃ Fin n` decomposing `Fin n` into contiguous
blocks of sizes `ks 0, ..., ks (m - 1)` when `∑ j, ks j = n`. -/
noncomputable def blockEquiv {m n : ℕ} (ks : Fin m → ℕ) (hsum : ∑ j, ks j = n) :
    (Σ j : Fin m, Fin (ks j)) ≃ Fin n :=
  Equiv.ofBijective
    (fun p ↦ ⟨blockStart ks p.1 + p.2.1, by
      have h1 : blockStart ks p.1 + p.2.1 < blockEnd ks p.1 := by
        have := blockStart_add_eq_blockEnd ks p.1
        have := p.2.2
        omega
      have h2 := blockEnd_le_sum ks p.1
      omega⟩)
    ⟨by
      rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      have hval : blockStart ks j₁ + i₁.1 = blockStart ks j₂ + i₂.1 := congrArg Fin.val heq
      have hj : j₁ = j₂ := by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · have h1 := blockEnd_le_blockStart_of_lt ks hlt
          have h2 := blockStart_add_eq_blockEnd ks j₁
          omega
        · rfl
        · have h1 := blockEnd_le_blockStart_of_lt ks hgt
          have h2 := blockStart_add_eq_blockEnd ks j₂
          omega
      subst hj
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hi; rfl,
     by
      intro q
      have hq : q.1 < ∑ l, ks l := by rw [hsum]; exact q.2
      obtain ⟨j, ⟨hlo, hhi⟩, _⟩ := existsUnique_block_of_lt_sum ks hq
      have hdiff : q.1 - blockStart ks j < ks j := by
        have := blockStart_add_eq_blockEnd ks j; omega
      refine ⟨⟨j, ⟨q.1 - blockStart ks j, hdiff⟩⟩, ?_⟩
      ext; exact Nat.add_sub_of_le hlo⟩

theorem blockEquiv_apply_val {m n : ℕ} (ks : Fin m → ℕ) (hsum : ∑ j, ks j = n)
    (j : Fin m) (i : Fin (ks j)) :
    (blockEquiv ks hsum ⟨j, i⟩).1 = blockStart ks j + i.1 := by rfl

/-- **Variable-block `(k_1, ..., k_m)`-commutativity (`main.tex:236`)**:
Two `n`-qubit Pauli strings `P` and `Q` `(k_1, ..., k_m)`-commute iff they commute on every block
`[a_j, b_j)` where `b_j = ∑_{l ≤ j} k_l` and `a_j = b_j - k_j`. -/
def BlockTupleCommute {m n : ℕ} (ks : Fin m → ℕ) (P Q : PauliOp (Fin n)) : Prop :=
  ∀ j : Fin m, Commute (restrictSlice (blockStart ks j) (blockEnd ks j) P)
    (restrictSlice (blockStart ks j) (blockEnd ks j) Q)

theorem blockTupleCommute_iff {m n : ℕ} (ks : Fin m → ℕ) (P Q : PauliOp (Fin n)) :
    BlockTupleCommute ks P Q ↔
      ∀ j : Fin m, Commute (restrictSlice (blockStart ks j) (blockEnd ks j) P)
        (restrictSlice (blockStart ks j) (blockEnd ks j) Q) := by rfl

theorem blockTupleCommute_refl {m n : ℕ} (ks : Fin m → ℕ) (P : PauliOp (Fin n)) :
    BlockTupleCommute ks P P :=
  fun _ ↦ Commute.refl _

theorem blockTupleCommute_symm {m n : ℕ} {ks : Fin m → ℕ} {P Q : PauliOp (Fin n)}
    (h : BlockTupleCommute ks P Q) : BlockTupleCommute ks Q P :=
  fun j ↦ (h j).symm

theorem blockTupleCommute_congr_sameModPhase {m n : ℕ} (ks : Fin m → ℕ)
    {P₁ P₂ Q₁ Q₂ : PauliOp (Fin n)} (hP : SameModPhase P₁ P₂) (hQ : SameModPhase Q₁ Q₂) :
    BlockTupleCommute ks P₁ Q₁ ↔ BlockTupleCommute ks P₂ Q₂ := by
  have hxP := xVec_eq_of_sameModPhase hP
  have hzP := zVec_eq_of_sameModPhase hP
  have hxQ := xVec_eq_of_sameModPhase hQ
  have hzQ := zVec_eq_of_sameModPhase hQ
  simp only [BlockTupleCommute, commute_restrictSlice_iff, hxP, hzP, hxQ, hzQ]

/-- Any pair of `(k_1, ..., k_m)`-commuting Paulis (with `∑ j, ks j = n`) commutes globally. -/
theorem commute_of_blockTupleCommute {m n : ℕ} {ks : Fin m → ℕ} (hsum : ∑ j, ks j = n)
    {P Q : PauliOp (Fin n)} (h : BlockTupleCommute ks P Q) : Commute P Q := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp only [PauliOp.symplecticVec_apply]
  have heq : (∑ q : Fin n, (P.xVec q * Q.zVec q + P.zVec q * Q.xVec q)) =
      ∑ j : Fin m, ∑ q ∈ Finset.univ.filter
          (fun q : Fin n ↦ blockStart ks j ≤ q.1 ∧ q.1 < blockEnd ks j),
        (P.xVec q * Q.zVec q + P.zVec q * Q.xVec q) := by
    have h1 := (Fintype.sum_equiv (blockEquiv ks hsum)
      (fun p ↦ P.xVec (blockEquiv ks hsum p) * Q.zVec (blockEquiv ks hsum p) +
        P.zVec (blockEquiv ks hsum p) * Q.xVec (blockEquiv ks hsum p))
      (fun q ↦ P.xVec q * Q.zVec q + P.zVec q * Q.xVec q)
      (fun _ ↦ rfl)).symm
    rw [h1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_bij (fun i _ ↦ blockEquiv ks hsum ⟨j, i⟩) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockEquiv_apply_val]
      have := blockStart_add_eq_blockEnd ks j
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · intro i₁ _ i₂ _ heq
      have hval : blockStart ks j + i₁.1 = blockStart ks j + i₂.1 := congrArg Fin.val heq
      ext; omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hstart := blockStart_add_eq_blockEnd ks j
      refine ⟨⟨q.1 - blockStart ks j, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; simp [blockEquiv_apply_val, Nat.add_sub_of_le hq.1]
    · intro _ _; rfl
  rw [heq]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact (commute_restrictSlice_iff _ _ P Q).mp (h j)

/-- Restrict a Pauli operator to block `j` of a block-size tuple `ks`, typed in
`PauliOp (Fin (ks j))`. -/
def blockRestrict {m n : ℕ} (ks : Fin m → ℕ) (j : Fin m) (P : PauliOp (Fin n)) :
    PauliOp (Fin (ks j)) :=
  PauliOp.ofLocalFactors 0 fun i ↦
    if h : blockStart ks j + i.1 < n then P.symplecticVec ⟨blockStart ks j + i.1, h⟩ else (0, 0)

theorem symplecticVec_blockRestrict {m n : ℕ} (ks : Fin m → ℕ) (j : Fin m)
    (P : PauliOp (Fin n)) (i : Fin (ks j)) :
    (blockRestrict ks j P).symplecticVec i =
      if h : blockStart ks j + i.1 < n then P.symplecticVec ⟨blockStart ks j + i.1, h⟩
      else (0, 0) := by
  unfold blockRestrict
  exact congrFun (PauliOp.symplecticVec_ofLocalFactors 0 _) i

theorem blockRestrict_eq_of_symplecticVec_eq {m n : ℕ} (ks : Fin m → ℕ) (j : Fin m)
    {P Q : PauliOp (Fin n)}
    (h : (blockRestrict ks j P).symplecticVec = (blockRestrict ks j Q).symplecticVec) :
    blockRestrict ks j P = blockRestrict ks j Q := by
  unfold blockRestrict at h ⊢
  rw [PauliOp.symplecticVec_ofLocalFactors, PauliOp.symplecticVec_ofLocalFactors] at h
  rw [h]

theorem commute_blockRestrict_iff {m n : ℕ} (ks : Fin m → ℕ) (j : Fin m)
    (P Q : PauliOp (Fin n)) :
    Commute (blockRestrict ks j P) (blockRestrict ks j Q) ↔
      Commute (restrictSlice (blockStart ks j) (blockEnd ks j) P)
        (restrictSlice (blockStart ks j) (blockEnd ks j) Q) := by
  have hlen : blockEnd ks j - blockStart ks j = ks j := by
    have := blockStart_add_eq_blockEnd ks j; omega
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.commute_iff_symplecticInner_eq_zero,
    PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
  have hsum :
      (∑ i : Fin (ks j),
        (((blockRestrict ks j P).symplecticVec i).1 * ((blockRestrict ks j Q).symplecticVec i).2 +
          ((blockRestrict ks j P).symplecticVec i).2 *
            ((blockRestrict ks j Q).symplecticVec i).1)) =
      ∑ i : Fin (blockEnd ks j - blockStart ks j),
        (((restrictSlice (blockStart ks j) (blockEnd ks j) P).symplecticVec i).1 *
            ((restrictSlice (blockStart ks j) (blockEnd ks j) Q).symplecticVec i).2 +
          ((restrictSlice (blockStart ks j) (blockEnd ks j) P).symplecticVec i).2 *
            ((restrictSlice (blockStart ks j) (blockEnd ks j) Q).symplecticVec i).1) :=
    Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i ↦ by
      simp only [symplecticVec_blockRestrict, symplecticVec_restrictSlice, finCongr_apply,
        Fin.val_cast]
  rw [hsum]

theorem blockTupleCommute_iff_blockRestrict {m n : ℕ} (ks : Fin m → ℕ)
    (P Q : PauliOp (Fin n)) :
    BlockTupleCommute ks P Q ↔
      ∀ j : Fin m, Commute (blockRestrict ks j P) (blockRestrict ks j Q) := by
  simp only [BlockTupleCommute, commute_blockRestrict_iff]

end KCommutativityDefs

section BooleanMatrixAndClifford

/-- Canonical bijection `Bool ≃ ZMod 2` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    have hz : z = 0 ∨ z = 1 := by revert z; decide
    rcases hz with rfl | rfl <;> decide

@[simp]
theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

@[simp]
theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

/-- Canonical bijection `(Fin n → Bool) ≃ (Fin n → ZMod 2)` on computational-basis bitstrings. -/
def bitStringEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZMod2

@[simp]
theorem bitStringEquiv_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitStringEquiv n x i = boolEquivZMod2 (x i) := by rfl

/-- Computational-basis `2^n × 2^n` complex matrix of a Pauli operator `P : PauliOp (Fin n)`,
indexed by `Fin n → Bool` to match `Cslib.Quantum.Circuit n` directly. -/
noncomputable def pauliBoolMatrix {n : ℕ} (P : PauliOp (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  P.toMatrix.submatrix (bitStringEquiv n) (bitStringEquiv n)

theorem pauliBoolMatrix_apply {n : ℕ} (P : PauliOp (Fin n)) (y x : Fin n → Bool) :
    pauliBoolMatrix P y x = P.toMatrix (bitStringEquiv n y) (bitStringEquiv n x) := by rfl

@[simp]
theorem pauliBoolMatrix_one {n : ℕ} :
    pauliBoolMatrix (1 : PauliOp (Fin n)) = 1 := by
  ext y x
  simp only [pauliBoolMatrix_apply, PauliOp.toMatrix_one, Matrix.one_apply]
  rw [if_congr (bitStringEquiv n).injective.eq_iff rfl rfl]

@[simp]
theorem pauliBoolMatrix_mul {n : ℕ} (P Q : PauliOp (Fin n)) :
    pauliBoolMatrix (P * Q) = pauliBoolMatrix P * pauliBoolMatrix Q := by
  ext y x
  simp only [pauliBoolMatrix_apply, PauliOp.toMatrix_mul, Matrix.mul_apply]
  exact (Fintype.sum_equiv (bitStringEquiv n) _ _ fun _ ↦ rfl).symm

@[simp]
theorem pauliBoolMatrix_conjTranspose {n : ℕ} (P : PauliOp (Fin n)) :
    (pauliBoolMatrix P)ᴴ = pauliBoolMatrix P⁻¹ := by
  have h1 : (pauliBoolMatrix P)ᴴ * pauliBoolMatrix P = 1 := by
    ext y x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliBoolMatrix_apply,
      Matrix.one_apply]
    have hsum : (∑ z : Fin n → Bool,
        star (P.toMatrix (bitStringEquiv n z) (bitStringEquiv n y)) *
          P.toMatrix (bitStringEquiv n z) (bitStringEquiv n x)) =
        (P.toMatrixᴴ * P.toMatrix) (bitStringEquiv n y) (bitStringEquiv n x) := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_equiv (bitStringEquiv n) _ _ fun _ ↦ rfl
    rw [hsum, PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_apply,
      if_congr (bitStringEquiv n).injective.eq_iff rfl rfl]
  calc (pauliBoolMatrix P)ᴴ
      = (pauliBoolMatrix P)ᴴ * pauliBoolMatrix (P * P⁻¹) := by simp
    _ = ((pauliBoolMatrix P)ᴴ * pauliBoolMatrix P) * pauliBoolMatrix P⁻¹ := by
      rw [pauliBoolMatrix_mul, Matrix.mul_assoc]
    _ = pauliBoolMatrix P⁻¹ := by rw [h1, Matrix.one_mul]

theorem pauliBoolMatrix_injective {n : ℕ} :
    Function.Injective (pauliBoolMatrix (n := n)) := by
  intro P Q hPQ
  apply PauliOp.toMatrix_injective
  ext u v
  have h := congrFun₂ hPQ ((bitStringEquiv n).symm u) ((bitStringEquiv n).symm v)
  simpa [pauliBoolMatrix_apply] using h

theorem pauliBoolMatrix_mem_unitaryGroup {n : ℕ} (P : PauliOp (Fin n)) :
    pauliBoolMatrix P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliBoolMatrix P * (pauliBoolMatrix P)ᴴ = 1
  rw [pauliBoolMatrix_conjTranspose, ← pauliBoolMatrix_mul, mul_inv_cancel, pauliBoolMatrix_one]

/-- A Pauli matrix `pauliBoolMatrix P` is diagonal in the computational basis iff `P.xVec = 0`. -/
theorem pauliBoolMatrix_isDiag_iff {n : ℕ} (P : PauliOp (Fin n)) :
    (pauliBoolMatrix P).IsDiag ↔ P.xVec = 0 := by
  constructor
  · intro hdiag
    by_contra hx
    let v0 : Fin n → Bool := fun _ ↦ false
    let u0 : Fin n → Bool := (bitStringEquiv n).symm P.xVec
    have hv0 : bitStringEquiv n v0 = 0 := by ext i; rfl
    have hne : u0 ≠ v0 := by
      intro heq
      apply hx
      have h1 := congrArg (bitStringEquiv n) heq
      rw [Equiv.apply_symm_apply, hv0] at h1
      exact h1
    have hzero : pauliBoolMatrix P u0 v0 = 0 := hdiag hne
    have hval : pauliBoolMatrix P u0 v0 = Complex.I ^ P.phase.val := by
      simp [pauliBoolMatrix_apply, u0, hv0]
    rw [hval] at hzero
    exact pow_ne_zero _ Complex.I_ne_zero hzero
  · intro hx y x hyx
    have hne : bitStringEquiv n y ≠ bitStringEquiv n x :=
      (bitStringEquiv n).injective.ne hyx
    simp [pauliBoolMatrix_apply, hx, hne]

/-- **Clifford group $\mathcal{C}_n$ (`main.tex:503`)**: the subgroup of the `2^n`-dimensional
unitary group normalizing the `n`-qubit Pauli group `PauliOp (Fin n)` under conjugation
`U P U†`. -/
noncomputable def CliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {U | ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
    (U : Matrix _ _ ℂ) * pauliBoolMatrix P * star (U : Matrix _ _ ℂ) = pauliBoolMatrix Q}
  one_mem' P := ⟨P, by simp⟩
  mul_mem' {U V} hU hV P := by
    obtain ⟨Q, hQ⟩ := hV P
    obtain ⟨R, hR⟩ := hU Q
    refine ⟨R, ?_⟩
    have hstar : star ((U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ).val) =
        star (V.val) * star (U.val) :=
      star_mul U.val V.val
    calc (U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ).val * pauliBoolMatrix P *
          star (U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ).val
        = U.val * (V.val * pauliBoolMatrix P * star V.val) * star U.val := by
          rw [hstar]; simp [Matrix.mul_assoc]
      _ = U.val * pauliBoolMatrix Q * star U.val := by rw [hQ]
      _ = pauliBoolMatrix R := hR
  inv_mem' {U} hU R := by
    classical
    let f : PauliOp (Fin n) → PauliOp (Fin n) := fun P ↦ (hU P).choose
    have hf_spec : ∀ P, U.val * pauliBoolMatrix P * star U.val =
        pauliBoolMatrix (f P) := fun P ↦ (hU P).choose_spec
    have hU_mul' : star U.val * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hconj_inv : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        star U.val * (U.val * M * star U.val) * U.val = M := fun M ↦ by
      calc star U.val * (U.val * M * star U.val) * U.val
          = ((star U.val * U.val) * M) * (star U.val * U.val) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
    have hfinj : Function.Injective f := by
      intro P₁ P₂ hEq
      apply pauliBoolMatrix_injective
      have h1 : U.val * pauliBoolMatrix P₁ * star U.val =
          U.val * pauliBoolMatrix P₂ * star U.val := by
        rw [hf_spec P₁, hf_spec P₂, hEq]
      calc pauliBoolMatrix P₁
          = star U.val * (U.val * pauliBoolMatrix P₁ * star U.val) * U.val :=
            (hconj_inv _).symm
        _ = star U.val * (U.val * pauliBoolMatrix P₂ * star U.val) * U.val := by rw [h1]
        _ = pauliBoolMatrix P₂ := hconj_inv _
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    obtain ⟨P, hP⟩ := hfsurj R
    refine ⟨P, ?_⟩
    have hinv_coe : (U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ).val = star U.val := rfl
    rw [hinv_coe, star_star, ← hP, ← hf_spec P]
    exact hconj_inv _

theorem mem_cliffordGroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ CliffordGroup n ↔ ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
      U.val * pauliBoolMatrix P * star U.val = pauliBoolMatrix Q := by rfl

/-- A Pauli operator `P` is diagonalized upon conjugation by a unitary `U` iff `U P U†` is a
diagonal matrix in the computational basis. -/
def IsDiagonalizedBy {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : PauliOp (Fin n)) : Prop :=
  ((U : Matrix _ _ ℂ) * pauliBoolMatrix P * star (U : Matrix _ _ ℂ)).IsDiag

theorem isDiagonalizedBy_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : PauliOp (Fin n)) :
    IsDiagonalizedBy U P ↔ (U.val * pauliBoolMatrix P * star U.val).IsDiag := by rfl

/-- Single-qubit Clifford phase gate `S = diag(1, i)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.I else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.I else 1) else 0) *
            star (if x 0 = b then (if b then Complex.I else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp⟩

@[simp]
theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by rfl

/-- The Clifford gate set `{CNOT, H, S, I}` from Theorem 4 (`thm:lower-bound`, `main.tex:294`). -/
noncomputable def cliffordGateBasis : Set (Σ k, Gate k) :=
  {⟨2, Gate.cnot⟩, ⟨1, Gate.hadamard⟩, ⟨1, gateS⟩, ⟨1, 1⟩}

theorem mem_cliffordGateBasis_iff (x : Σ k, Gate k) :
    x ∈ cliffordGateBasis ↔
      x = ⟨2, Gate.cnot⟩ ∨ x = ⟨1, Gate.hadamard⟩ ∨ x = ⟨1, gateS⟩ ∨ x = ⟨1, 1⟩ := by rfl

/-- The set `𝒰` of distinct `n`-qubit unitaries obtainable by `d` applications of gates from
`{CNOT, H, S, I}` (`main.tex:294`). -/
def cliffordReachable (n d : ℕ) : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  {U | ∃ C : Circuit n, C.length = d ∧ C.IsOver cliffordGateBasis ∧ C.matrix = U}

theorem mem_cliffordReachable_iff {n d : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordReachable n d ↔
      ∃ C : Circuit n, C.length = d ∧ C.IsOver cliffordGateBasis ∧ C.matrix = U := by rfl

end BooleanMatrixAndClifford

end Papers.arxiv_2312_11840
