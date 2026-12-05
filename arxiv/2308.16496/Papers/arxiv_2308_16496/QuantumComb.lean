module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewan Murphy, Aleks Kissinger, "Global
   Synthesis of CNOT Circuits with Holes", arXiv:2308.16496, https://arxiv.org/abs/2308.16496,
   DOI: https://doi.org/10.4204/EPTCS.384.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16496.ParityMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel

/-!
# Quantum Combs, Gate Commutation, and Comb Composition (Algorithm 2 & Definition 2.1)

Formalizes Section 2.3 (`sec:combs`), Algorithm 2 (`alg:plugging`), and Definition 2.1 (`def:comb`)
of Ewan Murphy and Aleks Kissinger, *Global Synthesis of CNOT Circuits with Holes*
(`arXiv:2308.16496`, DOI `10.4204/EPTCS.384.5`).

This module defines mixed circuits of CNOT and arbitrary single-qubit unitary gates (`GateOp`,
`MixedCircuit`), commutation equivalence of non-interacting gates (`CommuteEquiv`), constructive
causal splitting (`splitCausalAfter`), Algorithm 2 (`combCompose`), Definition 2.1 (`IsComb`),
explicit failure witnesses for cyclic dependencies, and the matrix-level hole-contraction theorem
(`natCircuitMatrix_plug_eq_contract`).

## Main definitions

* `Papers.arxiv_2308_16496.GateOp`, `Papers.arxiv_2308_16496.MixedCircuit`: circuits of CNOT
  and single-qubit unitary gates `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2308_16496.CommuteEquiv`: equivalence under swapping adjacent disjoint-wire
  gates.
* `Papers.arxiv_2308_16496.splitCausalAfter`: forward causal-cone reordering (Algorithm 2 Step 1).
* `Papers.arxiv_2308_16496.combCompose`: Algorithm 2 (`alg:plugging`), comb composition.
* `Papers.arxiv_2308_16496.IsComb`: Definition 2.1 (`def:comb`), validity of a comb pair
  `(C, H)`.
* `Papers.arxiv_2308_16496.contractHoleMatrix`, `Papers.arxiv_2308_16496.contractHolesMatrix`:
  matrix-level contraction of single-qubit holes.

## Main results

* `Papers.arxiv_2308_16496.CommuteEquiv.natCircuitMatrix_eq`: reordering non-interacting gates
  preserves the quantum unitary.
* `Papers.arxiv_2308_16496.direct_cycle_not_isComb`,
  `Papers.arxiv_2308_16496.causal_cycle_not_isComb`: concrete cyclic pairs failing Algorithm 2.
* `Papers.arxiv_2308_16496.natCircuitMatrix_plug_eq_contract`: plugging a hole `(a, b)` with
  `W` acts on the circuit unitary purely via `contractHoleMatrix N a b W`.
-/

public section

namespace Papers.arxiv_2308_16496

open Cslib.Quantum Matrix Finset

/-! ### Mixed CNOT + Single-Qubit Circuits -/

/-- A quantum gate on wire index type `α`: either a 2-qubit `CNOT(ctrl, target)` with distinct
wires or an arbitrary 1-qubit unitary `U ∈ U(2)`. -/
inductive GateOp (α : Type*) where
  /-- Controlled-NOT gate with distinct control and target wires. -/
  | cnot (ctrl target : α) (ne : ctrl ≠ target)
  /-- Arbitrary single-qubit unitary gate `U : Cslib.Quantum.Gate 1`. -/
  | single (q : α) (U : Gate 1)

/-- A circuit of CNOT and single-qubit unitary gates on wire index type `α`. -/
abbrev MixedCircuit (α : Type*) := List (GateOp α)

namespace GateOp

/-- The finite set of wires touched by a gate. -/
def wiresSet {α : Type*} [DecidableEq α] : GateOp α → Finset α
  | cnot c t _ => {c, t}
  | single q _ => {q}

@[simp] theorem wiresSet_cnot {α : Type*} [DecidableEq α] (c t : α) (h : c ≠ t) :
    (GateOp.cnot c t h).wiresSet = {c, t} := by rfl

@[simp] theorem wiresSet_single {α : Type*} [DecidableEq α] (q : α) (U : Gate 1) :
    (GateOp.single q U).wiresSet = {q} := by rfl

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n` selecting qubit `q`. -/
def singleWireEmb {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := q
  inj' a b _ := Subsingleton.elim a b

@[simp] theorem singleWireEmb_apply {n : ℕ} (q : Fin n) (i : Fin 1) :
    singleWireEmb q i = q := by rfl

/-- Embed a `GateOp (Fin n)` into `Cslib.Quantum.PlacedGate n`. -/
noncomputable def toPlacedGate {n : ℕ} : GateOp (Fin n) → PlacedGate n
  | cnot c t h => (CnotGate.mk c t h).toPlacedGate
  | single q U => ⟨1, U, singleWireEmb q⟩

@[simp] theorem toPlacedGate_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (GateOp.cnot c t h).toPlacedGate = (CnotGate.mk c t h).toPlacedGate := by rfl

@[simp] theorem toPlacedGate_single {n : ℕ} (q : Fin n) (U : Gate 1) :
    (GateOp.single q U).toPlacedGate = ⟨1, U, singleWireEmb q⟩ := by rfl

/-- Totalized embedding of `GateOp ℕ` into `PlacedGate n` (identity when a wire is `≥ n`). -/
noncomputable def toPlacedGateNat (n : ℕ) : GateOp ℕ → PlacedGate n
  | cnot c t h =>
    if hc : c < n then
      if ht : t < n then
        (CnotGate.mk ⟨c, hc⟩ ⟨t, ht⟩ (fun heq => h (congrArg Fin.val heq))).toPlacedGate
      else ⟨0, 1, ⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩
    else ⟨0, 1, ⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩
  | single q U =>
    if hq : q < n then ⟨1, U, singleWireEmb ⟨q, hq⟩⟩
    else ⟨0, 1, ⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩

theorem toPlacedGateNat_cnot_of_lt {n c t : ℕ} (hne : c ≠ t) (hc : c < n) (ht : t < n) :
    (GateOp.cnot c t hne).toPlacedGateNat n =
      (CnotGate.mk ⟨c, hc⟩ ⟨t, ht⟩ (fun h => hne (congrArg Fin.val h))).toPlacedGate := by
  simp [toPlacedGateNat, hc, ht]

theorem toPlacedGateNat_single_of_lt {n q : ℕ} (U : Gate 1) (hq : q < n) :
    (GateOp.single q U).toPlacedGateNat n = ⟨1, U, singleWireEmb ⟨q, hq⟩⟩ := by
  simp [toPlacedGateNat, hq]

/-- Every wire index touched by `g.toPlacedGateNat n` belongs to `g.wiresSet`. -/
theorem wires_toPlacedGateNat_mem (n : ℕ) (g : GateOp ℕ) (i : Fin (g.toPlacedGateNat n).arity) :
    ((g.toPlacedGateNat n).wires i : ℕ) ∈ g.wiresSet := by
  cases g with
  | cnot c t hne =>
    by_cases hc : c < n
    · by_cases ht : t < n
      · revert i
        rw [toPlacedGateNat_cnot_of_lt hne hc ht, CnotGate.toPlacedGate_eq]
        intro i
        fin_cases i
        · simp [CnotGate.wires_zero]
        · simp [CnotGate.wires_one]
      · revert i
        have h0 : (GateOp.cnot c t hne).toPlacedGateNat n =
            ⟨0, 1, ⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩ := by simp [toPlacedGateNat, hc, ht]
        rw [h0]
        exact fun i => Fin.elim0 i
    · revert i
      have h0 : (GateOp.cnot c t hne).toPlacedGateNat n =
          ⟨0, 1, ⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩ := by simp [toPlacedGateNat, hc]
      rw [h0]
      exact fun i => Fin.elim0 i
  | single q U =>
    by_cases hq : q < n
    · revert i
      rw [toPlacedGateNat_single_of_lt U hq]
      intro i
      simp
    · revert i
      have h0 : (GateOp.single q U).toPlacedGateNat n =
          ⟨0, 1, ⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩ := by simp [toPlacedGateNat, hq]
      rw [h0]
      exact fun i => Fin.elim0 i

/-- Lift a `GateOp (Fin n)` to `GateOp ℕ` via `Fin.val`. -/
def toNat {n : ℕ} : GateOp (Fin n) → GateOp ℕ
  | cnot c t h => cnot c.1 t.1 (fun heq => h (Fin.ext heq))
  | single q U => single q.1 U

@[simp] theorem toNat_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (GateOp.cnot c t h).toNat = GateOp.cnot c.1 t.1 (fun heq => h (Fin.ext heq)) := by rfl

@[simp] theorem toNat_single {n : ℕ} (q : Fin n) (U : Gate 1) :
    (GateOp.single q U).toNat = GateOp.single q.1 U := by rfl

/-- Convert a bounded `GateOp ℕ` to `GateOp (Fin n)`. -/
def toFin {n : ℕ} : (g : GateOp ℕ) → (∀ q ∈ g.wiresSet, q < n) → GateOp (Fin n)
  | cnot c t h, hlt =>
    cnot ⟨c, hlt c (by simp)⟩ ⟨t, hlt t (by simp)⟩ (fun heq => h (congrArg Fin.val heq))
  | single q U, hlt =>
    single ⟨q, hlt q (by simp)⟩ U

theorem toPlacedGateNat_toNat {n : ℕ} (g : GateOp (Fin n)) :
    g.toNat.toPlacedGateNat n = g.toPlacedGate := by
  cases g with
  | cnot c t h => simp [toNat, toPlacedGateNat, c.2, t.2]
  | single q U => simp [toNat, toPlacedGateNat, q.2]

theorem toPlacedGateNat_eq_toPlacedGate_toFin {n : ℕ} (g : GateOp ℕ)
    (hlt : ∀ q ∈ g.wiresSet, q < n) :
    g.toPlacedGateNat n = (g.toFin hlt).toPlacedGate := by
  cases g with
  | cnot c t h =>
    have hc : c < n := hlt c (by simp)
    have ht : t < n := hlt t (by simp)
    simp [toFin, toPlacedGateNat, hc, ht]
  | single q U =>
    have hq : q < n := hlt q (by simp)
    simp [toFin, toPlacedGateNat, hq]

/-- Helper renaming `q₂ ↦ q₁` on a single `ℕ` wire label. -/
def renameNat (q₂ q₁ x : ℕ) : ℕ := if x = q₂ then q₁ else x

@[simp] theorem renameNat_self (q₂ q₁ : ℕ) : renameNat q₂ q₁ q₂ = q₁ := by
  simp [renameNat]

theorem renameNat_of_ne {q₂ q₁ x : ℕ} (h : x ≠ q₂) : renameNat q₂ q₁ x = x := by
  simp [renameNat, h]

/-- Totalized wire renaming `q₂ ↦ q₁` on a `GateOp ℕ`: whenever `q₁` and `q₂` do not both occur
in `g`, replaces every occurrence of `q₂` by `q₁` (leaving `g` unchanged in the unreachable
self-loop case). -/
def renameQubit (q₂ q₁ : ℕ) : GateOp ℕ → GateOp ℕ
  | cnot c t h =>
    let r := renameNat q₂ q₁
    if hne : r c ≠ r t then cnot (r c) (r t) hne else cnot c t h
  | single q U => single (renameNat q₂ q₁ q) U

theorem renameQubit_cnot {q₂ q₁ c t : ℕ} (h : c ≠ t)
    (hne : renameNat q₂ q₁ c ≠ renameNat q₂ q₁ t) :
    renameQubit q₂ q₁ (.cnot c t h) = .cnot (renameNat q₂ q₁ c) (renameNat q₂ q₁ t) hne := by
  simp [renameQubit, hne]

@[simp] theorem renameQubit_single (q₂ q₁ q : ℕ) (U : Gate 1) :
    renameQubit q₂ q₁ (.single q U) = .single (renameNat q₂ q₁ q) U := by rfl

theorem renameQubit_cnot_of_not_both {q₂ q₁ c t : ℕ} (h : c ≠ t)
    (hnb : ¬(q₁ ∈ ({c, t} : Finset ℕ) ∧ q₂ ∈ ({c, t} : Finset ℕ))) :
    renameNat q₂ q₁ c ≠ renameNat q₂ q₁ t := by
  intro heq
  dsimp only [renameNat] at heq
  by_cases hc : c = q₂
  · by_cases ht : t = q₂
    · exact h (hc.trans ht.symm)
    · rw [ite_eq_left hc, ite_eq_right ht] at heq
      exact hnb ⟨by simp [heq], by simp [hc]⟩
  · by_cases ht : t = q₂
    · rw [ite_eq_right hc, ite_eq_left ht] at heq
      exact hnb ⟨by simp [heq], by simp [ht]⟩
    · rw [ite_eq_right hc, ite_eq_right ht] at heq
      exact h heq

theorem wiresSet_renameQubit_subset {q₂ q₁ : ℕ} {g : GateOp ℕ}
    (hnb : ¬(q₁ ∈ g.wiresSet ∧ q₂ ∈ g.wiresSet)) {S : Finset ℕ}
    (hg : g.wiresSet ⊆ S) :
    (g.renameQubit q₂ q₁).wiresSet ⊆ insert q₁ (S.erase q₂) := by
  cases g with
  | cnot c t h =>
    have hne := renameQubit_cnot_of_not_both h hnb
    simp only [renameQubit, dite_eq_left hne, wiresSet_cnot]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · dsimp only [renameNat]
      split_ifs with hc
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_erase.mpr ⟨hc, hg (by simp)⟩)
    · dsimp only [renameNat]
      split_ifs with ht
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_erase.mpr ⟨ht, hg (by simp)⟩)
  | single q U =>
    intro x hx
    simp only [renameQubit, wiresSet_single, Finset.mem_singleton] at hx
    subst hx
    simp only [renameNat, Finset.mem_insert, Finset.mem_erase]
    split_ifs with hq
    · exact Or.inl rfl
    · exact Or.inr ⟨hq, hg (by simp)⟩

end GateOp

namespace MixedCircuit

/-- Embed a `MixedCircuit (Fin n)` into `Cslib.Quantum.Circuit n`. -/
noncomputable def toQuantumCircuit {n : ℕ} (C : MixedCircuit (Fin n)) : Circuit n :=
  C.map GateOp.toPlacedGate

@[simp] theorem toQuantumCircuit_nil {n : ℕ} :
    toQuantumCircuit ([] : MixedCircuit (Fin n)) = [] := by rfl

@[simp] theorem toQuantumCircuit_cons {n : ℕ} (g : GateOp (Fin n)) (C : MixedCircuit (Fin n)) :
    toQuantumCircuit (g :: C) = g.toPlacedGate :: toQuantumCircuit C := by rfl

@[simp] theorem toQuantumCircuit_append {n : ℕ} (C D : MixedCircuit (Fin n)) :
    toQuantumCircuit (C ++ D) = toQuantumCircuit C ++ toQuantumCircuit D :=
  List.map_append

/-- Lift a `MixedCircuit (Fin n)` to `MixedCircuit ℕ`. -/
def toNat {n : ℕ} (C : MixedCircuit (Fin n)) : MixedCircuit ℕ :=
  C.map GateOp.toNat

@[simp] theorem toNat_nil {n : ℕ} : toNat ([] : MixedCircuit (Fin n)) = [] := by rfl

@[simp] theorem toNat_cons {n : ℕ} (g : GateOp (Fin n)) (C : MixedCircuit (Fin n)) :
    toNat (g :: C) = g.toNat :: toNat C := by rfl

@[simp] theorem toNat_append {n : ℕ} (C D : MixedCircuit (Fin n)) :
    toNat (C ++ D) = toNat C ++ toNat D :=
  List.map_append

theorem mem_toNat_wires_lt {n : ℕ} (C : MixedCircuit (Fin n)) :
    ∀ g ∈ C.toNat, ∀ x ∈ g.wiresSet, x < n := by
  intro g hg x hx
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
  cases g₀ with
  | cnot c t h =>
    simp only [GateOp.toNat_cnot, GateOp.wiresSet_cnot, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Fin.isLt _
  | single q U =>
    simp only [GateOp.toNat_single, GateOp.wiresSet_single, Finset.mem_singleton] at hx
    subst hx; exact q.2

/-- Convert a bounded `MixedCircuit ℕ` back to `MixedCircuit (Fin n)`. -/
def toFin {n : ℕ} : (C : MixedCircuit ℕ) → (∀ g ∈ C, ∀ q ∈ g.wiresSet, q < n) →
    MixedCircuit (Fin n)
  | [], _ => []
  | g :: C, h =>
    g.toFin (h g List.mem_cons_self) :: toFin C (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- Embed a `MixedCircuit ℕ` into `Cslib.Quantum.Circuit n` via `toPlacedGateNat`. -/
noncomputable def toQuantumCircuitNat (n : ℕ) (C : MixedCircuit ℕ) : Circuit n :=
  C.map (GateOp.toPlacedGateNat n)

/-- Unitary matrix of a `MixedCircuit ℕ` on `n` qubits. -/
noncomputable def natCircuitMatrix (n : ℕ) (C : MixedCircuit ℕ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix (toQuantumCircuitNat n C)

@[simp] theorem natCircuitMatrix_nil (n : ℕ) : natCircuitMatrix n [] = 1 := by
  simp [natCircuitMatrix, toQuantumCircuitNat]

@[simp] theorem natCircuitMatrix_cons (n : ℕ) (g : GateOp ℕ) (C : MixedCircuit ℕ) :
    natCircuitMatrix n (g :: C) = natCircuitMatrix n C * (g.toPlacedGateNat n).matrix := by
  simp [natCircuitMatrix, toQuantumCircuitNat]

@[simp] theorem natCircuitMatrix_append (n : ℕ) (C D : MixedCircuit ℕ) :
    natCircuitMatrix n (C ++ D) = natCircuitMatrix n D * natCircuitMatrix n C := by
  simp [natCircuitMatrix, toQuantumCircuitNat]

theorem natCircuitMatrix_toNat {n : ℕ} (C : MixedCircuit (Fin n)) :
    natCircuitMatrix n C.toNat = C.toQuantumCircuit.matrix := by
  unfold natCircuitMatrix toQuantumCircuitNat toNat toQuantumCircuit
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun g _ => GateOp.toPlacedGateNat_toNat g

theorem natCircuitMatrix_eq_toFin {n : ℕ} (C : MixedCircuit ℕ)
    (hlt : ∀ g ∈ C, ∀ q ∈ g.wiresSet, q < n) :
    natCircuitMatrix n C = (C.toFin hlt).toQuantumCircuit.matrix := by
  induction C with
  | nil => simp [toFin]
  | cons g C ih =>
    rw [toFin, toQuantumCircuit_cons, Circuit.matrix_cons, natCircuitMatrix_cons,
      ih (fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')),
      GateOp.toPlacedGateNat_eq_toPlacedGate_toFin g (hlt g List.mem_cons_self)]

/-- Lifting a circuit whose wires are `< L` from an `L`-qubit register to an `N`-qubit register
(`L ≤ N`) preserves the unitary on the first `L` qubits (via `Cslib.Quantum.Circuit.mapWires`). -/
theorem toQuantumCircuitNat_castLE {L N : ℕ} (hLN : L ≤ N) (C : MixedCircuit ℕ)
    (hlt : ∀ g ∈ C, ∀ q ∈ g.wiresSet, q < L) :
    toQuantumCircuitNat N C =
      Circuit.mapWires (Fin.castLEEmb hLN) (toQuantumCircuitNat L C) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    simp only [toQuantumCircuitNat, List.map_cons, Circuit.mapWires_cons]
    have hglt : ∀ q ∈ g.wiresSet, q < L := hlt g List.mem_cons_self
    congr 1
    · cases g with
      | cnot c t h =>
        have hcL : c < L := hglt c (by simp)
        have htL : t < L := hglt t (by simp)
        have hcN : c < N := lt_of_lt_of_le hcL hLN
        have htN : t < N := lt_of_lt_of_le htL hLN
        rw [GateOp.toPlacedGateNat_cnot_of_lt h hcN htN,
          GateOp.toPlacedGateNat_cnot_of_lt h hcL htL,
          CnotGate.toPlacedGate_eq, CnotGate.toPlacedGate_eq]
        simp only [PlacedGate.mapWires]
        congr 1
        apply Function.Embedding.ext
        intro i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · simp [CnotGate.wires_zero]
        · simp [CnotGate.wires_one]
      | single q U =>
        have hqL : q < L := hglt q (by simp)
        have hqN : q < N := lt_of_lt_of_le hqL hLN
        rw [GateOp.toPlacedGateNat_single_of_lt U hqN,
          GateOp.toPlacedGateNat_single_of_lt U hqL]
        simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
        apply Function.Embedding.ext
        intro i
        rfl
    · exact ih fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')

/-- Two circuits whose wires lie in `{0, ..., L-1}` have equal `L`-qubit unitaries whenever they
have equal `N`-qubit unitaries (`L ≤ N`). -/
theorem natCircuitMatrix_eq_of_castLE {L N : ℕ} (hLN : L ≤ N) {C₁ C₂ : MixedCircuit ℕ}
    (h₁ : ∀ g ∈ C₁, ∀ q ∈ g.wiresSet, q < L) (h₂ : ∀ g ∈ C₂, ∀ q ∈ g.wiresSet, q < L)
    (heq : natCircuitMatrix N C₁ = natCircuitMatrix N C₂) :
    natCircuitMatrix L C₁ = natCircuitMatrix L C₂ := by
  apply Subtype.ext
  ext y x
  let pad (w : Fin L → Bool) : Fin N → Bool := fun j =>
    if hj : j.1 < L then w ⟨j.1, hj⟩ else false
  have hcomp : ∀ w, pad w ∘ (Fin.castLEEmb hLN) = w := fun w => funext fun i => by
    simp [pad, i.2]
  have hagree : AgreeOff (Fin.castLEEmb hLN) (pad y) (pad x) := by
    intro j hj
    have hnot : ¬ j.1 < L := fun hlt => hj ⟨j.1, hlt⟩ (Fin.ext rfl)
    simp [pad, hnot]
  have hL₁ : (natCircuitMatrix N C₁ : Matrix _ _ ℂ) (pad y) (pad x) =
      (natCircuitMatrix L C₁ : Matrix _ _ ℂ) y x := by
    unfold natCircuitMatrix
    rw [toQuantumCircuitNat_castLE hLN C₁ h₁, Circuit.matrix_mapWires, ite_eq_left hagree,
      hcomp y, hcomp x]
  have hL₂ : (natCircuitMatrix N C₂ : Matrix _ _ ℂ) (pad y) (pad x) =
      (natCircuitMatrix L C₂ : Matrix _ _ ℂ) y x := by
    unfold natCircuitMatrix
    rw [toQuantumCircuitNat_castLE hLN C₂ h₂, Circuit.matrix_mapWires, ite_eq_left hagree,
      hcomp y, hcomp x]
  rw [← hL₁, ← hL₂, heq]

/-- A mixed circuit on `Fin L` respects topology `G` if every CNOT gate acts along an edge of `G`.
-/
def RespectsTopology {L : ℕ} (G : SimpleGraph (Fin L)) (C : MixedCircuit (Fin L)) : Prop :=
  ∀ g ∈ C, match g with
    | .cnot c t _ => G.Adj c t
    | .single _ _ => True

theorem respectsTopology_iff {L : ℕ} {G : SimpleGraph (Fin L)} {C : MixedCircuit (Fin L)} :
    RespectsTopology G C ↔ ∀ g ∈ C, match g with
      | .cnot c t _ => G.Adj c t
      | .single _ _ => True :=
  Iff.rfl

theorem respectsTopology_toFin {L : ℕ} {G : SimpleGraph (Fin L)} (C : MixedCircuit ℕ)
    (hlt : ∀ g ∈ C, ∀ q ∈ g.wiresSet, q < L)
    (hG : ∀ g ∈ C, match g with
      | .cnot c t _ => ∀ (hc : c < L) (ht : t < L), G.Adj ⟨c, hc⟩ ⟨t, ht⟩
      | .single _ _ => True) :
    (C.toFin hlt).RespectsTopology G := by
  induction C with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons g C ih =>
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · cases g with
      | cnot c t hne => exact hG _ List.mem_cons_self _ _
      | single q U => trivial
    · exact ih _ (fun x hx => hG x (List.mem_cons_of_mem _ hx)) g' hg'

end MixedCircuit

/-- Lift a `CnotCircuit n` into `MixedCircuit (Fin n)`. -/
def CnotCircuit.toMixed {n : ℕ} (C : CnotCircuit n) : MixedCircuit (Fin n) :=
  C.map fun g => GateOp.cnot g.ctrl g.target g.ne

/-- Lift a `CnotCircuit n` directly into `MixedCircuit ℕ`. -/
def CnotCircuit.toNatCircuit {n : ℕ} (C : CnotCircuit n) : MixedCircuit ℕ :=
  C.toMixed.toNat

@[simp] theorem CnotCircuit.toNatCircuit_nil {n : ℕ} :
    CnotCircuit.toNatCircuit ([] : CnotCircuit n) = [] := by rfl

@[simp] theorem CnotCircuit.toNatCircuit_cons {n : ℕ} (g : CnotGate n) (C : CnotCircuit n) :
    CnotCircuit.toNatCircuit (g :: C) =
      GateOp.cnot g.ctrl.1 g.target.1 (fun h => g.ne (Fin.ext h)) :: C.toNatCircuit := by rfl

@[simp] theorem CnotCircuit.toNatCircuit_append {n : ℕ} (C D : CnotCircuit n) :
    CnotCircuit.toNatCircuit (C ++ D) = C.toNatCircuit ++ D.toNatCircuit := by
  simp [CnotCircuit.toNatCircuit, CnotCircuit.toMixed]

theorem CnotCircuit.toQuantumCircuit_toMixed {n : ℕ} (C : CnotCircuit n) :
    C.toMixed.toQuantumCircuit = C.toQuantumCircuit := by
  rw [CnotCircuit.toQuantumCircuit_eq]
  unfold CnotCircuit.toMixed MixedCircuit.toQuantumCircuit
  rw [List.map_map]
  rfl

theorem CnotCircuit.natCircuitMatrix_toNatCircuit {n : ℕ} (C : CnotCircuit n) :
    MixedCircuit.natCircuitMatrix n C.toNatCircuit = C.toQuantumCircuit.matrix := by
  rw [CnotCircuit.toNatCircuit, MixedCircuit.natCircuitMatrix_toNat,
    CnotCircuit.toQuantumCircuit_toMixed]

/-! ### Commutation of non-interacting gates -/

/-- Two `PlacedGate n` acting on disjoint wire sets have commuting unitaries. -/
theorem PlacedGate.matrix_mul_comm_of_disjoint {n : ℕ} (g₁ g₂ : PlacedGate n)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  have hformula : ∀ (a b : PlacedGate n), (∀ i j, a.wires i ≠ b.wires j) →
      ∀ (y x : Fin n → Bool),
        ((a.matrix * b.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) y x =
          if ∀ j, (¬∃ i, a.wires i = j) → (¬∃ k, b.wires k = j) → y j = x j then
            (a.gate : Matrix _ _ ℂ) (y ∘ a.wires) (x ∘ a.wires) *
              (b.gate : Matrix _ _ ℂ) (y ∘ b.wires) (x ∘ b.wires)
          else 0 := by
    intro a b hab y x
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin n → Bool := fun j => if ∃ i, a.wires i = j then x j else y j
    rw [Finset.sum_eq_single z₀]
    · rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hz₁ : ∀ j, (¬∃ i, a.wires i = j) → y j = z₀ j := fun j hj => by
        simp [z₀, hj]
      have hz₂_iff : (∀ j, (¬∃ k, b.wires k = j) → z₀ j = x j) ↔
          ∀ j, (¬∃ i, a.wires i = j) → (¬∃ k, b.wires k = j) → y j = x j := by
        constructor
        · intro h j hja hjb
          have := h j hjb
          simpa [z₀, hja] using this
        · intro h j hjb
          by_cases hja : ∃ i, a.wires i = j
          · simp [z₀, hja]
          · simp [z₀, hja, h j hja hjb]
      rw [ite_eq_left hz₁]
      by_cases hcond : ∀ j, (¬∃ i, a.wires i = j) → (¬∃ k, b.wires k = j) → y j = x j
      · rw [ite_eq_left hcond, ite_eq_left (hz₂_iff.mpr hcond)]
        have hza : z₀ ∘ a.wires = x ∘ a.wires := funext fun i => by simp [z₀]
        have hzb : z₀ ∘ b.wires = y ∘ b.wires := funext fun k => by
          have hnot : ¬∃ i, a.wires i = b.wires k := fun ⟨i, hi⟩ => hab i k hi
          simp [z₀, hnot]
        rw [hza, hzb]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hz₂_iff.mp h)), mul_zero]
    · intro z _ hz
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      split_ifs with h1 h2
      · exfalso
        apply hz
        funext j
        by_cases hja : ∃ i, a.wires i = j
        · obtain ⟨i, rfl⟩ := hja
          have hjb : ¬∃ k, b.wires k = a.wires i := fun ⟨k, hk⟩ => hab i k hk.symm
          simp [z₀, h2 (a.wires i) hjb]
        · simp [z₀, hja, (h1 j hja).symm]
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  apply Subtype.ext
  ext y x
  rw [hformula g₁ g₂ hdisj y x, hformula g₂ g₁ (fun j i h => hdisj i j h.symm) y x]
  have hcond : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ k, g₂.wires k = j) → y j = x j) ↔
      (∀ j, (¬∃ k, g₂.wires k = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  rw [if_congr hcond (mul_comm _ _) rfl]

theorem GateOp.toPlacedGateNat_disjoint {n : ℕ} {g₁ g₂ : GateOp ℕ}
    (h : Disjoint g₁.wiresSet g₂.wiresSet) :
    ∀ i j, (g₁.toPlacedGateNat n).wires i ≠ (g₂.toPlacedGateNat n).wires j := by
  intro i j heq
  have hi := GateOp.wires_toPlacedGateNat_mem n g₁ i
  have hj := GateOp.wires_toPlacedGateNat_mem n g₂ j
  rw [heq] at hi
  exact Finset.disjoint_left.mp h hi hj

/-- Single adjacent swap of two non-interacting gates in a `MixedCircuit ℕ`. -/
inductive AdjSwap : MixedCircuit ℕ → MixedCircuit ℕ → Prop where
  | swap (C₁ C₂ : MixedCircuit ℕ) (g₁ g₂ : GateOp ℕ)
      (h : Disjoint g₁.wiresSet g₂.wiresSet) :
      AdjSwap (C₁ ++ g₁ :: g₂ :: C₂) (C₁ ++ g₂ :: g₁ :: C₂)

/-- Reordering equivalence by swapping adjacent non-interacting gates (Algorithm 2 Step 1). -/
def CommuteEquiv : MixedCircuit ℕ → MixedCircuit ℕ → Prop :=
  Relation.EqvGen AdjSwap

namespace CommuteEquiv

theorem refl (C : MixedCircuit ℕ) : CommuteEquiv C C :=
  Relation.EqvGen.refl C

theorem symm {C₁ C₂ : MixedCircuit ℕ} (h : CommuteEquiv C₁ C₂) : CommuteEquiv C₂ C₁ :=
  Relation.EqvGen.symm _ _ h

theorem trans {C₁ C₂ C₃ : MixedCircuit ℕ} (h₁ : CommuteEquiv C₁ C₂) (h₂ : CommuteEquiv C₂ C₃) :
    CommuteEquiv C₁ C₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

theorem cons_congr (g : GateOp ℕ) {C₁ C₂ : MixedCircuit ℕ} (h : CommuteEquiv C₁ C₂) :
    CommuteEquiv (g :: C₁) (g :: C₂) := by
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | swap pre suf a b hab =>
      exact Relation.EqvGen.rel _ _ (AdjSwap.swap (g :: pre) suf a b hab)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

theorem append_left_congr (C : MixedCircuit ℕ) {D₁ D₂ : MixedCircuit ℕ} (h : CommuteEquiv D₁ D₂) :
    CommuteEquiv (C ++ D₁) (C ++ D₂) := by
  induction C with
  | nil => exact h
  | cons g C ih => exact cons_congr g ih

theorem swap_past_list (g : GateOp ℕ) (pre suf : MixedCircuit ℕ)
    (hdisj : ∀ h ∈ pre, Disjoint g.wiresSet h.wiresSet) :
    CommuteEquiv (g :: (pre ++ suf)) (pre ++ g :: suf) := by
  induction pre with
  | nil => exact refl _
  | cons h pre ih =>
    have hstep : CommuteEquiv (g :: h :: (pre ++ suf)) (h :: g :: (pre ++ suf)) :=
      Relation.EqvGen.rel _ _ (AdjSwap.swap [] (pre ++ suf) g h (hdisj h List.mem_cons_self))
    exact trans hstep (cons_congr h (ih fun x hx => hdisj x (List.mem_cons_of_mem _ hx)))

/-- Reordering non-interacting gates preserves the exact quantum unitary matrix. -/
theorem natCircuitMatrix_eq (n : ℕ) {C₁ C₂ : MixedCircuit ℕ} (h : CommuteEquiv C₁ C₂) :
    MixedCircuit.natCircuitMatrix n C₁ = MixedCircuit.natCircuitMatrix n C₂ := by
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | swap pre suf g₁ g₂ hdisj =>
      simp only [MixedCircuit.natCircuitMatrix_append, MixedCircuit.natCircuitMatrix_cons,
        mul_assoc]
      congr 1
      rw [← mul_assoc (g₂.toPlacedGateNat n).matrix,
        PlacedGate.matrix_mul_comm_of_disjoint _ _ (GateOp.toPlacedGateNat_disjoint hdisj.symm),
        mul_assoc]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CommuteEquiv

/-! ### Step 1 of Algorithm 2: Causal Splitting -/

/-- Auxiliary forward pass partitioning `C` into `(pre, suf, after')` where `suf` collects every
gate in the forward causal cone of `after` and `pre` collects all remaining gates. -/
def splitCausalGo : MixedCircuit ℕ → Finset ℕ → MixedCircuit ℕ × MixedCircuit ℕ × Finset ℕ
  | [], after => ([], [], after)
  | g :: rest, after =>
    if Disjoint g.wiresSet after then
      let res := splitCausalGo rest after
      (g :: res.1, res.2.1, res.2.2)
    else
      let res := splitCausalGo rest (after ∪ g.wiresSet)
      (res.1, g :: res.2.1, res.2.2)

/-- Partition `C` into `(pre, suf, after')` by moving every gate not causally after `q₂` into
`pre` and every gate causally after `q₂` into `suf`. -/
def splitCausalAfter (C : MixedCircuit ℕ) (q₂ : ℕ) :
    MixedCircuit ℕ × MixedCircuit ℕ × Finset ℕ :=
  splitCausalGo C {q₂}

@[simp] theorem splitCausalGo_nil (after : Finset ℕ) :
    splitCausalGo [] after = ([], [], after) := by rfl

theorem splitCausalGo_cons (g : GateOp ℕ) (rest : MixedCircuit ℕ) (after : Finset ℕ) :
    splitCausalGo (g :: rest) after =
      if Disjoint g.wiresSet after then
        let res := splitCausalGo rest after
        (g :: res.1, res.2.1, res.2.2)
      else
        let res := splitCausalGo rest (after ∪ g.wiresSet)
        (res.1, g :: res.2.1, res.2.2) := by rfl

theorem splitCausalAfter_eq (C : MixedCircuit ℕ) (q₂ : ℕ) :
    splitCausalAfter C q₂ = splitCausalGo C {q₂} := by rfl

theorem splitCausalGo_spec :
    ∀ (C : MixedCircuit ℕ) (after : Finset ℕ),
      let res := splitCausalGo C after
      after ⊆ res.2.2 ∧
        (∀ g ∈ res.1, Disjoint g.wiresSet after) ∧
        (∀ g ∈ res.2.1, g.wiresSet ⊆ res.2.2) ∧
        (∀ g ∈ res.1, g ∈ C) ∧
        (∀ g ∈ res.2.1, g ∈ C) ∧
        CommuteEquiv C (res.1 ++ res.2.1) := by
  intro C
  induction C with
  | nil =>
    intro after
    exact ⟨Finset.Subset.refl _, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, CommuteEquiv.refl []⟩
  | cons g rest ih =>
    intro after
    dsimp only [splitCausalGo]
    by_cases hdisj : Disjoint g.wiresSet after
    · rw [ite_eq_left hdisj]
      obtain ⟨hsub, hpre, hsuf, hmem1, hmem2, hcomm⟩ := ih after
      refine ⟨hsub, fun x hx => ?_, hsuf, fun x hx => ?_,
        fun x hx => List.mem_cons_of_mem _ (hmem2 x hx), CommuteEquiv.cons_congr g hcomm⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hdisj
        · exact hpre x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem1 x hx)
    · rw [ite_eq_right hdisj]
      obtain ⟨hsub, hpre, hsuf, hmem1, hmem2, hcomm⟩ := ih (after ∪ g.wiresSet)
      refine ⟨Finset.subset_union_left.trans hsub,
        fun x hx => Finset.disjoint_of_subset_right Finset.subset_union_left (hpre x hx),
        fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (hmem1 x hx),
        fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Finset.subset_union_right.trans hsub
        · exact hsuf x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem2 x hx)
      · have hcomm1 : CommuteEquiv (g :: rest) (g :: ((splitCausalGo rest (after ∪ g.wiresSet)).1 ++
            (splitCausalGo rest (after ∪ g.wiresSet)).2.1)) :=
          CommuteEquiv.cons_congr g hcomm
        have hswap : CommuteEquiv (g :: ((splitCausalGo rest (after ∪ g.wiresSet)).1 ++
              (splitCausalGo rest (after ∪ g.wiresSet)).2.1))
            ((splitCausalGo rest (after ∪ g.wiresSet)).1 ++
              g :: (splitCausalGo rest (after ∪ g.wiresSet)).2.1) :=
          CommuteEquiv.swap_past_list g _ _ fun x hx =>
            (Finset.disjoint_of_subset_right Finset.subset_union_right (hpre x hx)).symm
        exact CommuteEquiv.trans hcomm1 hswap

/-- If `C = C₁ ++ C₂` where no gate in `C₁` touches `after`, `splitCausalGo` keeps all of `C₁`
in `pre` and splits `C₂`. -/
theorem splitCausalGo_append_disjoint :
    ∀ (C₁ C₂ : MixedCircuit ℕ) (after : Finset ℕ),
      (∀ g ∈ C₁, Disjoint g.wiresSet after) →
      let r₂ := splitCausalGo C₂ after
      splitCausalGo (C₁ ++ C₂) after = (C₁ ++ r₂.1, r₂.2.1, r₂.2.2) := by
  intro C₁
  induction C₁ with
  | nil => intro C₂ after _; rfl
  | cons g C₁ ih =>
    intro C₂ after hdisj
    have hg : Disjoint g.wiresSet after := hdisj g List.mem_cons_self
    have hrest : ∀ x ∈ C₁, Disjoint x.wiresSet after :=
      fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, splitCausalGo, ite_eq_left hg, ih C₂ after hrest]

/-- Every wire added to `after'` by `splitCausalGo C after` comes from `after` or a gate in `C`.
-/
theorem splitCausalGo_after_subset :
    ∀ (C : MixedCircuit ℕ) (after S : Finset ℕ),
      (∀ g ∈ C, g.wiresSet ⊆ S) → (splitCausalGo C after).2.2 ⊆ after ∪ S := by
  intro C
  induction C with
  | nil => intro after S _; exact Finset.subset_union_left
  | cons g rest ih =>
    intro after S hS
    have hg : g.wiresSet ⊆ S := hS g List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.wiresSet ⊆ S := fun x hx => hS x (List.mem_cons_of_mem _ hx)
    dsimp only [splitCausalGo]
    split_ifs
    · exact ih after S hrest
    · refine (ih (after ∪ g.wiresSet) S hrest).trans ?_
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl hx
      · exact Or.inr (hg hx)
      · exact Or.inr hx

/-! ### Algorithm 2 (`alg:plugging`): Comb Composition & Definition 2.1 (`def:comb`) -/

/-- One iteration of Algorithm 2 (`alg:plugging`): plug hole `(q₁, q₂)` with unitary `U`. -/
def plugOneHole (C : MixedCircuit ℕ) (q₁ q₂ : ℕ) (U : Gate 1)
    (restH : List ((ℕ × ℕ) × Gate 1)) :
    Option (MixedCircuit ℕ × List ((ℕ × ℕ) × Gate 1)) :=
  if q₁ = q₂ then none
  else
    let res := splitCausalAfter C q₂
    if q₁ ∈ res.2.2 then none
    else
      let suf' : MixedCircuit ℕ := res.2.1.map (GateOp.renameQubit q₂ q₁)
      let C' : MixedCircuit ℕ := res.1 ++ GateOp.single q₁ U :: suf'
      let restH' := restH.map fun ((a, b), W) =>
        ((GateOp.renameNat q₂ q₁ a, GateOp.renameNat q₂ q₁ b), W)
      if restH'.any fun ((a, b), _) => decide (a = b) then none
      else some (C', restH')

private theorem plugOneHole_length {C C' : MixedCircuit ℕ} {q₁ q₂ : ℕ} {U : Gate 1}
    {restH restH' : List ((ℕ × ℕ) × Gate 1)}
    (h : plugOneHole C q₁ q₂ U restH = some (C', restH')) :
    restH'.length = restH.length := by
  unfold plugOneHole at h
  dsimp only at h
  split_ifs at h
  have hEq := Option.some.inj h
  rw [← (Prod.mk.inj hEq).2, List.length_map]

theorem plugOneHole_eq_some {C : MixedCircuit ℕ} {q₁ q₂ : ℕ} {U : Gate 1}
    {restH : List ((ℕ × ℕ) × Gate 1)}
    (hne : q₁ ≠ q₂)
    (hno : q₁ ∉ (splitCausalAfter C q₂).2.2)
    (hself : (restH.map fun ((a, b), W) =>
        ((GateOp.renameNat q₂ q₁ a, GateOp.renameNat q₂ q₁ b), W)).any
        (fun ((a, b), _) => decide (a = b)) = false) :
    let res := splitCausalAfter C q₂
    plugOneHole C q₁ q₂ U restH =
      some (res.1 ++ GateOp.single q₁ U :: res.2.1.map (GateOp.renameQubit q₂ q₁),
        restH.map fun ((a, b), W) =>
          ((GateOp.renameNat q₂ q₁ a, GateOp.renameNat q₂ q₁ b), W)) := by
  unfold plugOneHole
  rw [ite_eq_right hne]
  dsimp only
  rw [ite_eq_right hno, hself]
  simp

/-- Main loop of Algorithm 2 (`alg:plugging`). -/
def combComposeLoop : MixedCircuit ℕ → List ((ℕ × ℕ) × Gate 1) → Option (MixedCircuit ℕ)
  | C, [] => some C
  | C, ((q₁, q₂), U) :: restH =>
    match _h : plugOneHole C q₁ q₂ U restH with
    | none => none
    | some (C', restH') => combComposeLoop C' restH'
termination_by _ H => H.length
decreasing_by
  simp [plugOneHole_length _h]

/-- **Algorithm 2 (`alg:plugging`, Comb composition)**: plugs single-qubit gates `p(h)` into
every hole `h ∈ H` of `(C, H)`, returning `some C'` on success or `none` (`FAIL`) if a causal
cycle or self-loop is encountered. -/
def combCompose (C : MixedCircuit ℕ) (H : List (ℕ × ℕ)) (p : (ℕ × ℕ) → Gate 1) :
    Option (MixedCircuit ℕ) :=
  combComposeLoop C (H.map fun h => (h, p h))

@[simp] theorem combCompose_nil (C : MixedCircuit ℕ) (p : (ℕ × ℕ) → Gate 1) :
    combCompose C [] p = some C := by
  simp [combCompose, combComposeLoop]

theorem combCompose_cons (C : MixedCircuit ℕ) (q₁ q₂ : ℕ) (H : List (ℕ × ℕ))
    (p : (ℕ × ℕ) → Gate 1) :
    combCompose C ((q₁, q₂) :: H) p =
      match plugOneHole C q₁ q₂ (p (q₁, q₂)) (H.map fun h => (h, p h)) with
      | none => none
      | some (C', restH') => combComposeLoop C' restH' := by
  unfold combCompose
  rw [List.map_cons, combComposeLoop]
  cases plugOneHole C q₁ q₂ (p (q₁, q₂)) (H.map fun h => (h, p h)) <;> simp

theorem combCompose_eq (C : MixedCircuit ℕ) (H : List (ℕ × ℕ)) (p : (ℕ × ℕ) → Gate 1) :
    combCompose C H p = combComposeLoop C (H.map fun h => (h, p h)) := by rfl

theorem combComposeLoop_cons (C : MixedCircuit ℕ) (q₁ q₂ : ℕ) (U : Gate 1)
    (restH : List ((ℕ × ℕ) × Gate 1)) :
    combComposeLoop C (((q₁, q₂), U) :: restH) =
      match plugOneHole C q₁ q₂ U restH with
      | none => none
      | some (C', restH') => combComposeLoop C' restH' := by
  rw [combComposeLoop]
  cases plugOneHole C q₁ q₂ U restH <;> simp

/-- **Definition 2.1 (`def:comb`)**: A pair `(C, H)` is called a *comb* if Algorithm 2
(`combCompose`) succeeds for every plugging map `p : (ℕ × ℕ) → Gate 1`. -/
def IsComb (C : MixedCircuit ℕ) (H : List (ℕ × ℕ)) : Prop :=
  ∀ p : (ℕ × ℕ) → Gate 1, (combCompose C H p).isSome

theorem isComb_iff {C : MixedCircuit ℕ} {H : List (ℕ × ℕ)} :
    IsComb C H ↔ ∀ p : (ℕ × ℕ) → Gate 1, (combCompose C H p).isSome :=
  Iff.rfl

/-! ### Failure witnesses for cyclic pairs (Section 2.3, line 603) -/

/-- Witness 1 (direct cycle): a single gate `CNOT(1, 0)` with hole `(0, 1)` fails Algorithm 2
because `CNOT(1, 0)` touches both `0` and `1`. -/
theorem direct_cycle_not_isComb :
    ¬ IsComb [GateOp.cnot 1 0 (by decide)] [(0, 1)] := by
  intro h
  have h1 := h (fun _ => 1)
  rw [combCompose, List.map_cons, List.map_nil, combComposeLoop_cons] at h1
  have hp : plugOneHole [GateOp.cnot 1 0 (by decide)] 0 1 1 [] = none := by
    simp [plugOneHole, splitCausalAfter, splitCausalGo]
  rw [hp] at h1
  simp at h1

/-- Witness 2 (2-logical-qubit causal cycle, line 603): `[CNOT(0, 3), CNOT(2, 1)]` with chain
holes `[(0, 2), (1, 3)]` fails Algorithm 2 because plugging `(0, 2)` merges `2 ↦ 0`, placing
`CNOT(0, 3)` before `CNOT(0, 1)` so `3` precedes `1`, causing `(1, 3)` to fail. -/
theorem causal_cycle_not_isComb :
    ¬ IsComb [GateOp.cnot 0 3 (by decide), GateOp.cnot 2 1 (by decide)] [(0, 2), (1, 3)] := by
  intro h
  have h1 := h (fun _ => 1)
  rw [combCompose, List.map_cons, List.map_cons, List.map_nil, combComposeLoop_cons] at h1
  have hp1 : plugOneHole [GateOp.cnot 0 3 (by decide), GateOp.cnot 2 1 (by decide)] 0 2 1
      [((1, 3), 1)] =
      some ([GateOp.cnot 0 3 (by decide), GateOp.single 0 1, GateOp.cnot 0 1 (by decide)],
        [((1, 3), 1)]) := by
    simp [plugOneHole, splitCausalAfter, splitCausalGo, GateOp.renameQubit, GateOp.renameNat]
  rw [hp1] at h1
  dsimp only at h1
  rw [combComposeLoop_cons] at h1
  have hp2 : plugOneHole [GateOp.cnot 0 3 (by decide), GateOp.single 0 1,
      GateOp.cnot 0 1 (by decide)] 1 3 1 [] = none := by
    simp [plugOneHole, splitCausalAfter, splitCausalGo]
  rw [hp2] at h1
  simp at h1

/-! ### Hole-Contraction Unitary Matrix Formula -/

/-- Matrix-level contraction of hole `(a, b)` with a 1-qubit unitary `W` on an `N`-qubit register:
when `y b = x b`, sums `W(v, u) * M(y[a ↦ u, b ↦ y a], x[b ↦ v])` over `u, v ∈ Bool`, and is `0`
otherwise (leaving wire `b` idle). -/
noncomputable def contractHoleMatrix (N : ℕ) (a b : Fin N) (W : Gate 1)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun y x =>
    if y b = x b then
      ∑ u : Bool, ∑ v : Bool,
        (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
          M (Function.update (Function.update y a u) b (y a)) (Function.update x b v)
    else 0

theorem contractHoleMatrix_apply (N : ℕ) (a b : Fin N) (W : Gate 1)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    contractHoleMatrix N a b W M y x =
      if y b = x b then
        ∑ u : Bool, ∑ v : Bool,
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
            M (Function.update (Function.update y a u) b (y a)) (Function.update x b v)
      else 0 := by rfl

/-- Iterated matrix-level hole contraction over a list of plugged holes (ignoring out-of-range
indices). -/
noncomputable def contractHolesMatrix (N : ℕ) :
    List ((ℕ × ℕ) × Gate 1) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ →
      Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | [], M => M
  | ((a, b), W) :: rest, M =>
    if h : a < N ∧ b < N then
      contractHolesMatrix N rest (contractHoleMatrix N ⟨a, h.1⟩ ⟨b, h.2⟩ W M)
    else contractHolesMatrix N rest M

@[simp] theorem contractHolesMatrix_nil (N : ℕ) (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    contractHolesMatrix N [] M = M := by rfl

theorem contractHolesMatrix_cons_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) (W : Gate 1)
    (rest : List ((ℕ × ℕ) × Gate 1)) (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    contractHolesMatrix N (((a, b), W) :: rest) M =
      contractHolesMatrix N rest (contractHoleMatrix N ⟨a, ha⟩ ⟨b, hb⟩ W M) := by
  simp [contractHolesMatrix, ha, hb]

/-- Helper: summing over bitstrings agreeing with `z₁` off `a` equals summing over bit `a`. -/
private theorem sum_ite_agree_ne {N : ℕ} (a : Fin N) (z₁ : Fin N → Bool)
    (f : (Fin N → Bool) → ℂ) :
    ∑ z₂ : Fin N → Bool, (if ∀ j, j ≠ a → z₂ j = z₁ j then f z₂ else 0) =
      ∑ v : Bool, f (Function.update z₁ a v) := by
  rw [← Finset.sum_filter]
  have hrec : ∀ z₂ ∈ Finset.univ.filter (fun z₂ : Fin N → Bool => ∀ j, j ≠ a → z₂ j = z₁ j),
      Function.update z₁ a (z₂ a) = z₂ := by
    intro z₂ hz₂
    funext j
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj, ((Finset.mem_filter.mp hz₂).2 j hj).symm]
  refine Finset.sum_nbij' (fun z₂ => z₂ a) (fun v => Function.update z₁ a v)
    (fun _ _ => Finset.mem_univ _)
    (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩)
    hrec
    (fun v _ => by simp)
    (fun z₂ hz₂ => congrArg f (hrec z₂ hz₂).symm)

/-- A circuit `C` that does not touch wire `q` leaves bit `q` invariant and ignores bit `q`'s
value when `y q = x q`. -/
theorem natCircuitMatrix_notMem_apply {N : ℕ} {C : MixedCircuit ℕ} {q : Fin N}
    (hq : ∀ g ∈ C, q.1 ∉ g.wiresSet) (y x : Fin N → Bool) :
    (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ) y x =
      if y q = x q then
        (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
          (Function.update y q false) (Function.update x q false)
      else 0 := by
  induction C generalizing y x with
  | nil =>
    simp only [MixedCircuit.natCircuitMatrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      split_ifs with hqeq hupd
      · exfalso; apply hyx; funext j
        by_cases hj : j = q
        · subst hj; exact hqeq
        · have := congrFun hupd j; simpa [hj] using this
      · rfl
      · rfl
  | cons g C ih =>
    have hg : q.1 ∉ g.wiresSet := hq g List.mem_cons_self
    have hC : ∀ g' ∈ C, q.1 ∉ g'.wiresSet := fun g' hg' => hq g' (List.mem_cons_of_mem _ hg')
    have hgw : ¬∃ i, (g.toPlacedGateNat N).wires i = q := by
      rintro ⟨i, hi⟩
      have hmem := GateOp.wires_toPlacedGateNat_mem N g i
      rw [hi] at hmem
      exact hg hmem
    have hg_apply : ∀ (u v : Fin N → Bool),
        ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ) u v =
          if u q = v q then
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
              (Function.update u q false) (Function.update v q false)
          else 0 := by
      intro u v
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hcomp : ∀ w : Fin N → Bool, (Function.update w q false) ∘ (g.toPlacedGateNat N).wires =
          w ∘ (g.toPlacedGateNat N).wires := fun w => funext fun i => by
        have hne : (g.toPlacedGateNat N).wires i ≠ q := fun h => hgw ⟨i, h⟩
        simp [hne]
      rw [hcomp u, hcomp v]
      by_cases huq : u q = v q
      · rw [ite_eq_left huq]
        have hiff : (∀ j, (¬∃ i, (g.toPlacedGateNat N).wires i = j) → u j = v j) ↔
            (∀ j, (¬∃ i, (g.toPlacedGateNat N).wires i = j) →
              Function.update u q false j = Function.update v q false j) := by
          constructor
          · intro h j hj
            by_cases hjq : j = q
            · subst hjq; simp
            · simpa [hjq] using h j hj
          · intro h j hj
            by_cases hjq : j = q
            · subst hjq; exact huq
            · simpa [hjq] using h j hj
        exact if_congr hiff rfl rfl
      · rw [ite_eq_right huq]
        exact ite_eq_right fun h => huq (h q hgw)
    rw [MixedCircuit.natCircuitMatrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    by_cases hyx : y q = x q
    · rw [ite_eq_left hyx, Matrix.mul_apply]
      have h1 : ∀ z : Fin N → Bool, (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ) y z *
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ) z x =
          if z q = x q then
            (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
              (Function.update y q false) (Function.update z q false) *
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
              (Function.update z q false) (Function.update x q false)
          else 0 := by
        intro z
        rw [ih hC y z, hg_apply z x]
        by_cases hzx : z q = x q
        · rw [ite_eq_left hzx, ite_eq_left (hyx.trans hzx.symm), ite_eq_left hzx]
        · rw [ite_eq_right hzx, ite_eq_right hzx, mul_zero]
      have h2 : ∀ z : Fin N → Bool, (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
              (Function.update y q false) z *
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ) z (Function.update x q false) =
          if z q = false then
            (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
              (Function.update y q false) (Function.update z q false) *
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
              (Function.update z q false) (Function.update x q false)
          else 0 := by
        intro z
        rw [ih hC (Function.update y q false) z, hg_apply z (Function.update x q false)]
        simp only [Function.update_self, Function.update_idem]
        by_cases hzf : z q = false
        · rw [ite_eq_left hzf, ite_eq_left hzf.symm, ite_eq_left hzf]
        · rw [ite_eq_right hzf, ite_eq_right hzf, mul_zero]
      rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_congr rfl fun z _ => h2 z]
      let σ : (Fin N → Bool) → (Fin N → Bool) := fun z => Function.update z q (z q ^^ x q)
      have hσ_inv : ∀ z, σ (σ z) = z := fun z => by
        funext j
        by_cases hj : j = q
        · subst hj; simp [σ]
        · simp [σ, hj]
      refine Finset.sum_nbij' σ σ (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun z _ => hσ_inv z) (fun z _ => hσ_inv z) (fun z _ => ?_)
      have hcond : (z q = x q) ↔ (σ z q = false) := by
        simp only [σ, Function.update_self]
        cases z q <;> cases x q <;> decide
      have hupd : Function.update (σ z) q false = Function.update z q false := by
        simp [σ]
      rw [hupd]
      exact if_congr hcond rfl rfl
    · rw [ite_eq_right hyx]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [ih hC y z, hg_apply z x]
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hyx
      · simp
      · simp
      · simp

/-- Changing an unused wire `q` simultaneously in both input and output preserves the matrix entry.
-/
private theorem natCircuitMatrix_notMem_update {N : ℕ} {C : MixedCircuit ℕ} {q : Fin N}
    (hq : ∀ g ∈ C, q.1 ∉ g.wiresSet) (y x : Fin N → Bool) (b₁ b₂ : Bool) :
    (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
        (Function.update y q b₁) (Function.update x q b₁) =
      (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
        (Function.update y q b₂) (Function.update x q b₂) := by
  rw [natCircuitMatrix_notMem_apply hq (Function.update y q b₁),
    natCircuitMatrix_notMem_apply hq (Function.update y q b₂)]
  simp

/-- Reindexing a circuit `C` that does not touch `a` by renaming `b ↦ a` conjugates its unitary
by swapping wires `a` and `b`. -/
theorem natCircuitMatrix_rename_eq_swap {N : ℕ} {a b : Fin N}
    (C : MixedCircuit ℕ) (hC_lt : ∀ g ∈ C, ∀ q ∈ g.wiresSet, q < N)
    (hC_no_a : ∀ g ∈ C, a.1 ∉ g.wiresSet) (y x : Fin N → Bool) :
    (MixedCircuit.natCircuitMatrix N (C.map (GateOp.renameQubit b.1 a.1)) : Matrix _ _ ℂ) y x =
      (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ)
        (y ∘ Equiv.swap a b) (x ∘ Equiv.swap a b) := by
  have hmap : MixedCircuit.toQuantumCircuitNat N (C.map (GateOp.renameQubit b.1 a.1)) =
      Circuit.mapWires (Equiv.swap a b).toEmbedding (MixedCircuit.toQuantumCircuitNat N C) := by
    unfold MixedCircuit.toQuantumCircuitNat Circuit.mapWires
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun g hg => ?_
    dsimp only [Function.comp_apply]
    have hga : a.1 ∉ g.wiresSet := hC_no_a g hg
    have hglt : ∀ q ∈ g.wiresSet, q < N := hC_lt g hg
    cases g with
    | cnot c t hct =>
      have hc : c < N := hglt c (by simp)
      have ht : t < N := hglt t (by simp)
      have hca : c ≠ a.1 := fun h => hga (by simp [h])
      have hta : t ≠ a.1 := fun h => hga (by simp [h])
      have hne := GateOp.renameQubit_cnot_of_not_both (q₂ := b.1) (q₁ := a.1) hct (fun h => hga h.1)
      have hc' : GateOp.renameNat b.1 a.1 c < N := by
        dsimp only [GateOp.renameNat]; split_ifs <;> [exact a.2; exact hc]
      have ht' : GateOp.renameNat b.1 a.1 t < N := by
        dsimp only [GateOp.renameNat]; split_ifs <;> [exact a.2; exact ht]
      have hren : GateOp.renameQubit b.1 a.1 (.cnot c t hct) =
          .cnot (GateOp.renameNat b.1 a.1 c) (GateOp.renameNat b.1 a.1 t) hne := by
        simp [GateOp.renameQubit, hne]
      rw [hren, GateOp.toPlacedGateNat_cnot_of_lt hne hc' ht',
        GateOp.toPlacedGateNat_cnot_of_lt hct hc ht,
        CnotGate.toPlacedGate_eq, CnotGate.toPlacedGate_eq]
      simp only [PlacedGate.mapWires]
      congr 1
      apply Function.Embedding.ext
      intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · apply Fin.ext
        simp only [CnotGate.wires_zero, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          GateOp.renameNat]
        by_cases hcb : c = b.1
        · subst hcb
          have : (⟨b.1, hc⟩ : Fin N) = b := Fin.ext rfl
          rw [this, Equiv.swap_apply_right, ite_eq_left rfl]
        · have h1 : (⟨c, hc⟩ : Fin N) ≠ a := fun h => hca (congrArg Fin.val h)
          have h2 : (⟨c, hc⟩ : Fin N) ≠ b := fun h => hcb (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right hcb]
      · apply Fin.ext
        simp only [CnotGate.wires_one, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          GateOp.renameNat]
        by_cases htb : t = b.1
        · subst htb
          have : (⟨b.1, ht⟩ : Fin N) = b := Fin.ext rfl
          rw [this, Equiv.swap_apply_right, ite_eq_left rfl]
        · have h1 : (⟨t, ht⟩ : Fin N) ≠ a := fun h => hta (congrArg Fin.val h)
          have h2 : (⟨t, ht⟩ : Fin N) ≠ b := fun h => htb (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right htb]
    | single q U =>
      have hq : q < N := hglt q (by simp)
      have hqa : q ≠ a.1 := fun h => hga (by simp [h])
      have hq' : GateOp.renameNat b.1 a.1 q < N := by
        dsimp only [GateOp.renameNat]; split_ifs <;> [exact a.2; exact hq]
      simp only [GateOp.renameQubit]
      rw [GateOp.toPlacedGateNat_single_of_lt U hq', GateOp.toPlacedGateNat_single_of_lt U hq]
      simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
      apply Function.Embedding.ext
      intro i
      apply Fin.ext
      simp only [GateOp.singleWireEmb_apply, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, GateOp.renameNat]
      by_cases hqb : q = b.1
      · subst hqb
        have : (⟨b.1, hq⟩ : Fin N) = b := Fin.ext rfl
        rw [this, Equiv.swap_apply_right, ite_eq_left rfl]
      · have h1 : (⟨q, hq⟩ : Fin N) ≠ a := fun h => hqa (congrArg Fin.val h)
        have h2 : (⟨q, hq⟩ : Fin N) ≠ b := fun h => hqb (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right hqb]
  unfold MixedCircuit.natCircuitMatrix
  rw [hmap, Circuit.matrix_mapWires]
  have hagree : AgreeOff (Equiv.swap a b).toEmbedding y x := by
    intro j hj
    exact absurd (Equiv.apply_symm_apply (Equiv.swap a b) j) (hj ((Equiv.swap a b).symm j))
  rw [ite_eq_left hagree]
  rfl

/-- **Hole-contraction theorem for a single plug step**: if `pre` does not touch `b`, `suf` does
not touch `a` (`a ≠ b`), and `suf` is bounded by `N`, then the unitary of
`pre ++ [single a W] ++ suf[b ↦ a]` equals `contractHoleMatrix N a b W` applied to the unitary
of `pre ++ suf`. -/
theorem natCircuitMatrix_plug_eq_contract {N : ℕ} {a b : Fin N} (hab : a ≠ b) (W : Gate 1)
    (pre suf : MixedCircuit ℕ)
    (hpre_no_b : ∀ g ∈ pre, b.1 ∉ g.wiresSet)
    (hsuf_lt : ∀ g ∈ suf, ∀ q ∈ g.wiresSet, q < N)
    (hsuf_no_a : ∀ g ∈ suf, a.1 ∉ g.wiresSet) :
    let suf' : MixedCircuit ℕ := suf.map (GateOp.renameQubit b.1 a.1)
    (MixedCircuit.natCircuitMatrix N (pre ++ GateOp.single a.1 W :: suf') : Matrix _ _ ℂ) =
      contractHoleMatrix N a b W (MixedCircuit.natCircuitMatrix N (pre ++ suf) : Matrix _ _ ℂ) := by
  intro suf'
  ext y x
  rw [MixedCircuit.natCircuitMatrix_append, MixedCircuit.natCircuitMatrix_cons]
  simp only [Submonoid.coe_mul, contractHoleMatrix]
  have hW_apply : ∀ z₂ z₁ : Fin N → Bool,
      ((GateOp.single a.1 W).toPlacedGateNat N).matrix.val z₂ z₁ =
        if ∀ j, j ≠ a → z₂ j = z₁ j then
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z₂ a) (fun _ => z₁ a)
        else 0 := by
    intro z₂ z₁
    simp only [GateOp.toPlacedGateNat, dite_eq_left a.2]
    rw [PlacedGate.matrix_apply]
    have hiff : (∀ j, (¬∃ i : Fin 1, GateOp.singleWireEmb a i = j) → z₂ j = z₁ j) ↔
        ∀ j, j ≠ a → z₂ j = z₁ j := by
      constructor
      · intro h j hj; exact h j fun ⟨_, hi⟩ => hj hi.symm
      · intro h j hj; exact h j fun heq => hj ⟨0, heq.symm⟩
    exact if_congr hiff rfl rfl
  have hno_b_all : ∀ g ∈ pre ++ GateOp.single a.1 W :: suf', b.1 ∉ g.wiresSet := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hpre_no_b g h
    · rcases List.mem_cons.mp h with rfl | h
      · intro hb
        exact hab (Fin.ext (Finset.mem_singleton.mp hb).symm)
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp h
        intro hb
        have hsub := GateOp.wiresSet_renameQubit_subset
          (fun h => hsuf_no_a g₀ hg₀ h.1) (Finset.Subset.refl g₀.wiresSet) hb
        simp only [Finset.mem_insert, Finset.mem_erase] at hsub
        rcases hsub with heq | ⟨hne, -⟩
        · exact hab (Fin.ext heq.symm)
        · exact hne rfl
  by_cases hyb : y b = x b
  · rw [ite_eq_left hyb]
    have hrhs : ∑ u : Bool, ∑ v : Bool,
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
            (MixedCircuit.natCircuitMatrix N (pre ++ suf) : Matrix _ _ ℂ)
              (Function.update (Function.update y a u) b (y a)) (Function.update x b v) =
        ∑ z : Fin N → Bool,
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z b) (fun _ => z a) *
            (MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
              (Function.update (Function.update y a (z a)) b (y a)) z *
            (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z (Function.update x b (z b)) := by
      simp_rw [MixedCircuit.natCircuitMatrix_append, Submonoid.coe_mul, Matrix.mul_apply,
        Finset.mul_sum]
      trans ∑ u : Bool, ∑ z : Fin N → Bool, ∑ v : Bool,
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
            ((MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
              (Function.update (Function.update y a u) b (y a)) z *
            (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z (Function.update x b v))
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (z a)]
        · rw [Finset.sum_eq_single (z b)]
          · ring
          · intro v _ hv
            have h0 := natCircuitMatrix_notMem_apply hpre_no_b z (Function.update x b v)
            simp only [Function.update_self, ite_eq_right (Ne.symm hv)] at h0
            rw [h0, mul_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hu
          refine Finset.sum_eq_zero fun v _ => ?_
          have h0 := natCircuitMatrix_notMem_apply hsuf_no_a
            (Function.update (Function.update y a u) b (y a)) z
          have ha_val : Function.update (Function.update y a u) b (y a) a = u := by
            simp [hab]
          rw [ha_val, ite_eq_right hu] at h0
          rw [h0, zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs : (((MixedCircuit.natCircuitMatrix N suf' :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
          ((GateOp.single a.1 W).toPlacedGateNat N).matrix.val) *
          (MixedCircuit.natCircuitMatrix N pre :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x =
        ∑ z : Fin N → Bool,
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z b) (fun _ => z a) *
            (MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
              (Function.update (Function.update y a (z a)) b (y a)) z *
            (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z (Function.update x b (z b)) := by
      rw [Matrix.mul_apply]
      have hinner : ∀ z₁ : Fin N → Bool,
          ((MixedCircuit.natCircuitMatrix N suf' :
              Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            ((GateOp.single a.1 W).toPlacedGateNat N).matrix.val) y z₁ *
            (MixedCircuit.natCircuitMatrix N pre :
              Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z₁ x =
          if z₁ b = x b then
            ∑ v : Bool,
              (MixedCircuit.natCircuitMatrix N suf' : Matrix _ _ ℂ) y (Function.update z₁ a v) *
                (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => z₁ a) *
                (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z₁ x
          else 0 := by
        intro z₁
        by_cases hzb : z₁ b = x b
        · rw [ite_eq_left hzb, Matrix.mul_apply, Finset.sum_mul]
          have hterm : ∀ z₂ : Fin N → Bool,
              (MixedCircuit.natCircuitMatrix N suf' : Matrix _ _ ℂ) y z₂ *
                ((GateOp.single a.1 W).toPlacedGateNat N).matrix.val z₂ z₁ *
                (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z₁ x =
              if ∀ j, j ≠ a → z₂ j = z₁ j then
                (MixedCircuit.natCircuitMatrix N suf' : Matrix _ _ ℂ) y z₂ *
                  (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z₂ a) (fun _ => z₁ a) *
                  (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z₁ x
              else 0 := by
            intro z₂
            rw [hW_apply]
            split_ifs <;> simp
          simp_rw [hterm]
          rw [sum_ite_agree_ne a z₁]
          refine Finset.sum_congr rfl fun v _ => by simp
        · rw [ite_eq_right hzb]
          have h0 := natCircuitMatrix_notMem_apply hpre_no_b z₁ x
          rw [ite_eq_right hzb] at h0
          rw [h0, mul_zero]
      simp_rw [hinner]
      rw [← Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun p : (Fin N → Bool) × Bool => Function.update p.1 b p.2)
        (fun z => (Function.update z b (x b), z b))
        (fun _ _ => Finset.mem_univ _)
        (fun z _ => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩)
        (fun p hp => by
          have hpb : p.1 b = x b := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          ext j
          · by_cases hj : j = b
            · subst hj; simp [hpb]
            · simp [hj]
          · simp)
        (fun z _ => by simp)
        (fun p hp => ?_)
      have hpb : p.1 b = x b := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      set z : Fin N → Bool := Function.update p.1 b p.2
      have hza : z a = p.1 a := by simp [z, hab]
      have hzb : z b = p.2 := by simp [z]
      have hpre_eq : (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) p.1 x =
          (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) z (Function.update x b (z b)) := by
        have hp1 : p.1 = Function.update p.1 b (x b) := by
          funext j; by_cases hj : j = b
          · subst hj; simp [hpb]
          · simp [hj]
        have hx1 : x = Function.update x b (x b) := by simp
        calc (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) p.1 x
            = (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ)
                (Function.update p.1 b (x b)) (Function.update x b (x b)) :=
              congrArg₂ (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ) hp1 hx1
          _ = (MixedCircuit.natCircuitMatrix N pre : Matrix _ _ ℂ)
                (Function.update p.1 b p.2) (Function.update x b p.2) :=
              natCircuitMatrix_notMem_update hpre_no_b p.1 x (x b) p.2
          _ = _ := by simp [z]
      have hsuf_eq : (MixedCircuit.natCircuitMatrix N suf' : Matrix _ _ ℂ) y
            (Function.update p.1 a p.2) =
          (MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
            (Function.update (Function.update y a (z a)) b (y a)) z := by
        rw [natCircuitMatrix_rename_eq_swap suf hsuf_lt hsuf_no_a]
        have hy_sw : y ∘ Equiv.swap a b = Function.update (y ∘ Equiv.swap a b) a (y b) := by
          funext j; by_cases hj : j = a
          · subst hj; simp
          · simp [hj]
        have hp_sw : (Function.update p.1 a p.2) ∘ Equiv.swap a b =
            Function.update ((Function.update p.1 a p.2) ∘ Equiv.swap a b) a (y b) := by
          funext j; by_cases hj : j = a
          · subst hj; simp [hab.symm, hpb, hyb]
          · simp [hj]
        calc (MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
                (y ∘ Equiv.swap a b) ((Function.update p.1 a p.2) ∘ Equiv.swap a b)
            = (MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
                (Function.update (y ∘ Equiv.swap a b) a (y b))
                (Function.update ((Function.update p.1 a p.2) ∘ Equiv.swap a b) a (y b)) :=
              congrArg₂ (MixedCircuit.natCircuitMatrix N suf).val hy_sw hp_sw
          _ = (MixedCircuit.natCircuitMatrix N suf : Matrix _ _ ℂ)
                (Function.update (y ∘ Equiv.swap a b) a (z a))
                (Function.update ((Function.update p.1 a p.2) ∘ Equiv.swap a b) a (z a)) :=
              natCircuitMatrix_notMem_update hsuf_no_a _ _ (y b) (z a)
          _ = _ := by
              refine congrArg₂ (MixedCircuit.natCircuitMatrix N suf).val ?_ ?_
              · funext j
                by_cases hja : j = a
                · subst hja; simp [hab]
                · by_cases hjb : j = b
                  · subst hjb; simp [hab.symm]
                  · simp [hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
              · funext j
                by_cases hja : j = a
                · subst hja; simp [hza]
                · by_cases hjb : j = b
                  · subst hjb; simp [hzb, hab.symm]
                  · simp [z, hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
      rw [hpre_eq, hsuf_eq, hza, hzb]
      ring
    rw [hlhs, hrhs]
  · rw [ite_eq_right hyb]
    have hzero := natCircuitMatrix_notMem_apply hno_b_all y x
    rw [MixedCircuit.natCircuitMatrix_append, MixedCircuit.natCircuitMatrix_cons] at hzero
    simpa [hyb] using hzero

end Papers.arxiv_2308_16496
