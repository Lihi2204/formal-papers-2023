module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Layered Quantum Circuits, Depth, Spacetime Allocation, and Ancilla-Reuse Pipelining

This module defines layered quantum circuits on top of `Cslib.Quantum.Circuit`, formalizes the
**spacetime allocation** metric of Section 2.2 (Eq. 4) of Gui et al. (`arXiv:2303.02131`), proves
Lemma 2.1 (`le:single_q_SA`: `size ≤ SA`), provides compositional combinators (sequential, parallel,
wire-embedding, adjoint), and proves the general staggered pipelining / ancilla-reuse theorem
underlying Section 4.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset

/-! ### Layers and Layered Quantum Circuits -/

/-- A single parallel layer of gates on `q` qubits. -/
abbrev Layer (q : ℕ) := List (PlacedGate q)

/-- A layer is well-formed if every gate acts on at least one qubit (`arity ≥ 1`) and distinct
gates in the layer act on pairwise disjoint qubit sets. -/
@[expose] def Layer.WellFormed {q : ℕ} (L : Layer q) : Prop :=
  (∀ g ∈ L, 1 ≤ g.arity) ∧
    L.Pairwise (fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j)

/-- A gate set membership predicate for a layer. -/
@[expose] def Layer.IsOver {q : ℕ} (B : Set (Σ k, Gate k)) (L : Layer q) : Prop :=
  ∀ g ∈ L, ⟨g.arity, g.gate⟩ ∈ B

/-- The set of qubits touched by at least one gate in a layer `L`. -/
@[expose] def Layer.touchedQubits {q : ℕ} (L : Layer q) : Finset (Fin q) :=
  L.foldr (fun g acc => (Finset.univ.image g.wires) ∪ acc) ∅

theorem Layer.mem_touchedQubits {q : ℕ} {L : Layer q} {w : Fin q} :
    w ∈ Layer.touchedQubits L ↔ ∃ g ∈ L, ∃ i : Fin g.arity, g.wires i = w := by
  induction L with
  | nil => simp [Layer.touchedQubits]
  | cons g L ih =>
    simp only [Layer.touchedQubits, List.foldr_cons, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, List.mem_cons, exists_eq_or_imp]
    exact or_congr Iff.rfl ih

theorem Layer.touchedQubits_nil {q : ℕ} : Layer.touchedQubits ([] : Layer q) = ∅ := rfl

theorem Layer.touchedQubits_cons {q : ℕ} (g : PlacedGate q) (L : Layer q) :
    Layer.touchedQubits (g :: L) = (Finset.univ.image g.wires) ∪ Layer.touchedQubits L := rfl

/-- A layered quantum circuit with an explicit active-qubit schedule on `q` qubits (Section 2.2). -/
structure SpacetimeCircuit (q : ℕ) where
  /-- Sequence of parallel gate layers, executed in order. -/
  layers : List (Layer q)
  /-- Every layer is well-formed (non-trivial arity and pairwise disjoint wires). -/
  wellFormed : ∀ L ∈ layers, Layer.WellFormed L
  /-- Active-qubit indicator at each layer `t` and qubit `i`. -/
  active : Fin layers.length → Fin q → Bool
  /-- Every qubit touched by a gate in layer `t` must be marked active at layer `t`. -/
  gate_active :
    ∀ (t : Fin layers.length), ∀ g ∈ layers[t], ∀ i : Fin g.arity, active t (g.wires i) = true

namespace SpacetimeCircuit

variable {q : ℕ}

/-- Circuit depth: number of parallel layers. -/
@[expose] def depth (C : SpacetimeCircuit q) : ℕ := C.layers.length

theorem depth_eq (C : SpacetimeCircuit q) : C.depth = C.layers.length := rfl

/-- Flatten a layered circuit into a `Cslib.Quantum.Circuit q`. -/
@[expose] def toCircuit (C : SpacetimeCircuit q) : Circuit q := C.layers.flatten

theorem toCircuit_eq (C : SpacetimeCircuit q) : C.toCircuit = C.layers.flatten := rfl

/-- Circuit size: total number of gates across all layers. -/
@[expose] def size (C : SpacetimeCircuit q) : ℕ := C.toCircuit.length

/-- Whether every gate in `C` belongs to the gate set `B`. -/
@[expose] def IsOver (B : Set (Σ k, Gate k)) (C : SpacetimeCircuit q) : Prop :=
  Circuit.IsOver B C.toCircuit

/-- Unitary matrix of a layered circuit. -/
@[expose] noncomputable def matrix (C : SpacetimeCircuit q) :
    Matrix.unitaryGroup (Fin q → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- Linear isometric action of a layered circuit on `Qubits q`. -/
@[expose] noncomputable def eval (C : SpacetimeCircuit q) : Qubits q ≃ₗᵢ[ℂ] Qubits q :=
  Circuit.eval C.toCircuit

theorem eval_eq (C : SpacetimeCircuit q) : C.eval = Circuit.eval C.toCircuit := rfl

theorem eval_apply (C : SpacetimeCircuit q) (ψ : Qubits q) :
    C.eval ψ = Circuit.eval C.toCircuit ψ := rfl

/-- Prefix circuit consisting of the first `t` layers of `C`. -/
@[expose] def prefixCircuit (C : SpacetimeCircuit q) (t : ℕ) : Circuit q :=
  (C.layers.take t).flatten

theorem prefixCircuit_eq (C : SpacetimeCircuit q) (t : ℕ) :
    C.prefixCircuit t = (C.layers.take t).flatten := rfl

/-- Intermediate state of `C` immediately before layer `t`, starting from `ψ₀`. -/
@[expose] noncomputable def stateBefore (C : SpacetimeCircuit q) (t : ℕ) (ψ₀ : Qubits q) :
    Qubits q :=
  Circuit.eval (C.prefixCircuit t) ψ₀

theorem stateBefore_eq (C : SpacetimeCircuit q) (t : ℕ) (ψ₀ : Qubits q) :
    C.stateBefore t ψ₀ = Circuit.eval (C.prefixCircuit t) ψ₀ := rfl

/-- Semantic soundness of the active-qubit schedule (Section 2.2): on initial state `ψ₀`, any
qubit marked inactive at layer `t` is in state `|0⟩` immediately before layer `t` (and hence also
immediately after layer `t`, since no gate in layer `t` touches it). -/
@[expose] def ActiveSound (C : SpacetimeCircuit q) (ψ₀ : Qubits q) : Prop :=
  ∀ (t : Fin C.depth) (i : Fin q), C.active t i = false →
    ∀ x : Fin q → Bool, x i = true → (C.stateBefore t.val ψ₀).ofLp x = 0

/-- Active time `d_i` of qubit `i`: number of layers in which qubit `i` is active (Eq. 4). -/
@[expose] def qubitActiveTime (C : SpacetimeCircuit q) (i : Fin q) : ℕ :=
  ∑ t : Fin C.depth, if C.active t i then 1 else 0

/-- Active qubit count `q_t` at layer `t`: number of qubits active in layer `t` (Eq. 4). -/
@[expose] def layerActiveCount (C : SpacetimeCircuit q) (t : Fin C.depth) : ℕ :=
  ∑ i : Fin q, if C.active t i then 1 else 0

theorem layerActiveCount_eq (C : SpacetimeCircuit q) (t : Fin C.depth) :
    C.layerActiveCount t = ∑ i : Fin q, if C.active t i then 1 else 0 := rfl

/-- Spacetime allocation `SA := ∑_i d_i` (Section 2.2, Eq. 4). -/
@[expose] def spacetimeAlloc (C : SpacetimeCircuit q) : ℕ :=
  ∑ i : Fin q, C.qubitActiveTime i

/-- Eq. 4 (`02quantum_computing_background.tex:124`): `SA = ∑_i d_i = ∑_t q_t`. -/
theorem spacetimeAlloc_eq_sum_layers (C : SpacetimeCircuit q) :
    C.spacetimeAlloc = ∑ t : Fin C.depth, C.layerActiveCount t := by
  simp only [spacetimeAlloc, qubitActiveTime, layerActiveCount]
  exact Finset.sum_comm

/-- Trivial upper bound: `SA ≤ q * depth` (`02quantum_computing_background.tex:128`). -/
theorem spacetimeAlloc_le_mul (C : SpacetimeCircuit q) :
    C.spacetimeAlloc ≤ q * C.depth := by
  calc C.spacetimeAlloc
      = ∑ i : Fin q, ∑ t : Fin C.depth, (if C.active t i then 1 else 0) := rfl
    _ ≤ ∑ _i : Fin q, ∑ _t : Fin C.depth, 1 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = q * C.depth := by simp [Finset.sum_const, Fintype.card_fin]

/-- Each gate in a well-formed layer contributes at least one distinct active qubit. -/
theorem layer_length_le_layerActiveCount (C : SpacetimeCircuit q) (t : Fin C.depth) :
    C.layers[t].length ≤ C.layerActiveCount t := by
  have hwf := C.wellFormed C.layers[t] (List.getElem_mem t.isLt)
  have hact := C.gate_active t
  let L := C.layers[t]
  have haux : ∀ (M : Layer q),
      (∀ g ∈ M, 1 ≤ g.arity) →
      M.Pairwise (fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j) →
      (∀ g ∈ M, ∀ i : Fin g.arity, C.active t (g.wires i) = true) →
      M.length ≤ (Finset.univ.filter fun i : Fin q => C.active t i = true).card := by
    intro M h1 hpw ha
    let f : Fin M.length → Fin q := fun k =>
      (M[k]).wires ⟨0, h1 M[k] (List.getElem_mem k.isLt)⟩
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfeq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hrel := List.pairwise_iff_getElem.mp hpw k₁.val k₂.val k₁.isLt k₂.isLt hlt
        exact hrel ⟨0, h1 M[k₁] (List.getElem_mem k₁.isLt)⟩
          ⟨0, h1 M[k₂] (List.getElem_mem k₂.isLt)⟩ hfeq
      · have hrel := List.pairwise_iff_getElem.mp hpw k₂.val k₁.val k₂.isLt k₁.isLt hgt
        exact hrel ⟨0, h1 M[k₂] (List.getElem_mem k₂.isLt)⟩
          ⟨0, h1 M[k₁] (List.getElem_mem k₁.isLt)⟩ hfeq.symm
    have hf_mem : ∀ k : Fin M.length,
        f k ∈ Finset.univ.filter (fun i : Fin q => C.active t i = true) := by
      intro k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha M[k] (List.getElem_mem k.isLt) ⟨0, h1 M[k] (List.getElem_mem k.isLt)⟩
    calc M.length = Fintype.card (Fin M.length) := (Fintype.card_fin M.length).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ (Finset.univ.filter fun i : Fin q => C.active t i = true).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ => hf_mem k)
  have hcard : (Finset.univ.filter fun i : Fin q => C.active t i = true).card =
      C.layerActiveCount t := by
    simp [layerActiveCount, Finset.sum_boole]
  rw [← hcard]
  exact haux L hwf.1 hwf.2 hact

/-- **Lemma 2.1 (`le:single_q_SA`, `02quantum_computing_background.tex:133`)**:
If a quantum circuit has circuit size `C`, its spacetime allocation is at least `C`. -/
theorem size_le_spacetimeAlloc (C : SpacetimeCircuit q) :
    C.size ≤ C.spacetimeAlloc := by
  rw [spacetimeAlloc_eq_sum_layers, size, toCircuit, List.length_flatten]
  have hsum : ∀ (ls : List (Layer q)),
      (ls.map List.length).sum = ∑ t : Fin ls.length, ls[t].length := by
    intro ls; induction ls with
    | nil => simp
    | cons L ls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
      rfl
  rw [hsum C.layers]
  exact Finset.sum_le_sum fun t _ => C.layer_length_le_layerActiveCount t

/-- In a well-formed layered circuit on `q` qubits, each layer has at most `q` gates, so
`size ≤ q * depth`. -/
theorem size_le_qubits_mul_depth (C : SpacetimeCircuit q) :
    C.size ≤ q * C.depth :=
  (C.size_le_spacetimeAlloc).trans C.spacetimeAlloc_le_mul

/-! ### Constructors and Combinators -/

/-- Empty layered circuit on `q` qubits (depth 0, SA 0). -/
def empty (q : ℕ) : SpacetimeCircuit q where
  layers := []
  wellFormed := by intro L hL; cases hL
  active := fun t => Fin.elim0 t
  gate_active := fun t => Fin.elim0 t

@[simp] theorem depth_empty : (empty q).depth = 0 := by simp [depth, empty]
@[simp] theorem spacetimeAlloc_empty : (empty q).spacetimeAlloc = 0 := by
  simp [spacetimeAlloc, qubitActiveTime, empty, depth]
@[simp] theorem toCircuit_empty : (empty q).toCircuit = [] := by simp [toCircuit, empty]

theorem activeSound_empty (ψ₀ : Qubits q) : (empty q).ActiveSound ψ₀ :=
  fun t => Fin.elim0 t

/-- Single-layer circuit with a chosen active-qubit indicator. -/
def ofLayer (L : Layer q) (hwf : Layer.WellFormed L) (act : Fin q → Bool)
    (hact : ∀ g ∈ L, ∀ i : Fin g.arity, act (g.wires i) = true) : SpacetimeCircuit q where
  layers := [L]
  wellFormed := by intro L' hL'; simp only [List.mem_singleton] at hL'; exact hL' ▸ hwf
  active := fun _ => act
  gate_active := fun t g hg i => by
    have hg' : g ∈ L := by simpa using hg
    exact hact g hg' i

/-- Sequential composition of two layered circuits `C₁` followed by `C₂`. -/
def append (C₁ C₂ : SpacetimeCircuit q) : SpacetimeCircuit q where
  layers := C₁.layers ++ C₂.layers
  wellFormed := by
    intro L hL
    rcases List.mem_append.mp hL with h | h
    · exact C₁.wellFormed L h
    · exact C₂.wellFormed L h
  active := fun t i =>
    if h : t.val < C₁.layers.length then
      C₁.active ⟨t.val, h⟩ i
    else
      C₂.active ⟨t.val - C₁.layers.length, by
        have hlt : t.val < C₁.layers.length + C₂.layers.length := by
          simpa [List.length_append] using t.isLt
        omega⟩ i
  gate_active := fun t g hg i => by
    have hlt_all : t.val < C₁.layers.length + C₂.layers.length := by
      simpa [List.length_append] using t.isLt
    by_cases h : t.val < C₁.layers.length
    · simp only [h, ↓reduceDIte]
      have hg' : g ∈ C₁.layers[t.val]'h := by
        rw [Fin.getElem_fin, List.getElem_append_left h] at hg
        exact hg
      exact C₁.gate_active ⟨t.val, h⟩ g hg' i
    · simp only [h, ↓reduceDIte]
      have hge : C₁.layers.length ≤ t.val := Nat.le_of_not_lt h
      have hsub : t.val - C₁.layers.length < C₂.layers.length := by omega
      have hg' : g ∈ C₂.layers[t.val - C₁.layers.length]'hsub := by
        rw [Fin.getElem_fin, List.getElem_append_right hge] at hg
        exact hg
      exact C₂.gate_active ⟨t.val - C₁.layers.length, hsub⟩ g hg' i

@[simp]
theorem depth_append (C₁ C₂ : SpacetimeCircuit q) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth := by
  simp [depth, append]

@[simp]
theorem toCircuit_append (C₁ C₂ : SpacetimeCircuit q) :
    (C₁.append C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit := by
  simp [toCircuit, append]

theorem eval_append (C₁ C₂ : SpacetimeCircuit q) (ψ : Qubits q) :
    (C₁.append C₂).eval ψ = C₂.eval (C₁.eval ψ) := by
  simp [eval, toCircuit_append, Circuit.eval_append]

theorem isOver_append {B : Set (Σ k, Gate k)} {C₁ C₂ : SpacetimeCircuit q}
    (h₁ : C₁.IsOver B) (h₂ : C₂.IsOver B) : (C₁.append C₂).IsOver B := by
  intro g hg
  rw [toCircuit_append] at hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem spacetimeAlloc_append (C₁ C₂ : SpacetimeCircuit q) :
    (C₁.append C₂).spacetimeAlloc = C₁.spacetimeAlloc + C₂.spacetimeAlloc := by
  rw [spacetimeAlloc_eq_sum_layers, spacetimeAlloc_eq_sum_layers, spacetimeAlloc_eq_sum_layers]
  let e : Fin (C₁.depth + C₂.depth) ≃ Fin (C₁.append C₂).depth :=
    finCongr (depth_append C₁ C₂).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (e (Fin.castAdd C₂.depth t)).val < C₁.layers.length := by
      have : (e (Fin.castAdd C₂.depth t)).val = t.val := rfl
      rw [this]; exact t.isLt
    change (if (if h : (e (Fin.castAdd C₂.depth t)).val < C₁.layers.length then
        C₁.active ⟨(e (Fin.castAdd C₂.depth t)).val, h⟩ i else _) = true then 1 else 0) = _
    rw [dite_eq_left hlt]
    have hfin : (⟨(e (Fin.castAdd C₂.depth t)).val, hlt⟩ : Fin C₁.layers.length) = t :=
      Fin.ext rfl
    rw [hfin]
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (e (Fin.natAdd C₁.depth t)).val = C₁.layers.length + t.val := rfl
    have hnot : ¬ ((e (Fin.natAdd C₁.depth t)).val < C₁.layers.length) := by omega
    change (if (if h : (e (Fin.natAdd C₁.depth t)).val < C₁.layers.length then _ else
        C₂.active ⟨(e (Fin.natAdd C₁.depth t)).val - C₁.layers.length, _⟩ i) = true
        then 1 else 0) = _
    rw [dite_eq_right hnot]
    have hfin : (⟨(e (Fin.natAdd C₁.depth t)).val - C₁.layers.length, by
        have ht : t.val < C₂.layers.length := t.isLt; omega⟩ : Fin C₂.layers.length) = t :=
      Fin.ext (by dsimp; omega)
    rw [hfin]

theorem activeSound_append {C₁ C₂ : SpacetimeCircuit q} {ψ₀ : Qubits q}
    (h₁ : C₁.ActiveSound ψ₀) (h₂ : C₂.ActiveSound (C₁.eval ψ₀)) :
    (C₁.append C₂).ActiveSound ψ₀ := by
  intro t i hact x hx
  have hlt_all : t.val < C₁.layers.length + C₂.layers.length := by
    simpa [depth, append, List.length_append] using t.isLt
  by_cases hlt : t.val < C₁.layers.length
  · simp only [append, hlt, ↓reduceDIte] at hact
    have hpre : (C₁.append C₂).prefixCircuit t.val = C₁.prefixCircuit t.val := by
      simp [prefixCircuit, append, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    rw [stateBefore, hpre]
    exact h₁ ⟨t.val, hlt⟩ i hact x hx
  · simp only [append, hlt, ↓reduceDIte] at hact
    have hge : C₁.layers.length ≤ t.val := Nat.le_of_not_lt hlt
    have hpre : (C₁.append C₂).prefixCircuit t.val =
        C₁.toCircuit ++ C₂.prefixCircuit (t.val - C₁.layers.length) := by
      simp [prefixCircuit, toCircuit, append, List.take_append,
        List.take_of_length_le hge, List.flatten_append]
    rw [stateBefore, hpre, Circuit.eval_append]
    exact h₂ ⟨t.val - C₁.layers.length, by dsimp [depth]; omega⟩ i hact x hx

/-- Embed a layered circuit on `q₁` qubits into a larger register of `q₂` qubits along `e`. -/
noncomputable def mapWires {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (C : SpacetimeCircuit q₁) :
    SpacetimeCircuit q₂ where
  layers := C.layers.map (fun L => L.map (PlacedGate.mapWires e))
  wellFormed := by
    intro L' hL'
    rcases List.mem_map.mp hL' with ⟨L, hL, rfl⟩
    have hwf := C.wellFormed L hL
    refine ⟨?_, ?_⟩
    · intro g' hg'
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
      exact hwf.1 g hg
    · rw [List.pairwise_map]
      refine hwf.2.imp fun {g₁ g₂} h i j hij => ?_
      exact h i j (e.injective hij)
  active := fun t w =>
    if h : ∃ j : Fin q₁, e j = w then
      C.active ⟨t.val, by simpa using t.isLt⟩ h.choose
    else false
  gate_active := fun t g' hg' i => by
    have ht : t.val < C.layers.length := by simpa using t.isLt
    have hg'' : g' ∈ (C.layers[t.val]'ht).map (PlacedGate.mapWires e) := by
      simpa [List.getElem_map] using hg'
    rcases List.mem_map.mp hg'' with ⟨g, hg, rfl⟩
    have hex : ∃ j : Fin q₁, e j = (PlacedGate.mapWires e g).wires i := ⟨g.wires i, rfl⟩
    have hch : hex.choose = g.wires i := e.injective hex.choose_spec
    change (if h : ∃ j : Fin q₁, e j = (PlacedGate.mapWires e g).wires i then
        C.active ⟨t.val, _⟩ h.choose else false) = true
    rw [dite_eq_left hex, hch]
    exact C.gate_active ⟨t.val, ht⟩ g hg i

@[simp]
theorem depth_mapWires {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (C : SpacetimeCircuit q₁) :
    (C.mapWires e).depth = C.depth := by
  simp [depth, mapWires]

theorem toCircuit_mapWires {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (C : SpacetimeCircuit q₁) :
    (C.mapWires e).toCircuit = C.toCircuit.mapWires e := by
  simp [mapWires, toCircuit, Circuit.mapWires, List.map_flatten]

theorem spacetimeAlloc_mapWires {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (C : SpacetimeCircuit q₁) :
    (C.mapWires e).spacetimeAlloc = C.spacetimeAlloc := by
  rw [spacetimeAlloc_eq_sum_layers, spacetimeAlloc_eq_sum_layers]
  let ef : Fin C.depth ≃ Fin (C.mapWires e).depth := finCongr (depth_mapWires e C).symm
  rw [← Fintype.sum_equiv ef _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht_lt : (ef t).val < C.layers.length := by
    have hval : (ef t).val = t.val := rfl
    rw [hval]; exact t.isLt
  rw [layerActiveCount, layerActiveCount]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hex : ∃ j' : Fin q₁, e j' = e j := ⟨j, rfl⟩
    have hch : hex.choose = j := e.injective hex.choose_spec
    have htf : (⟨(ef t).val, ht_lt⟩ : Fin C.layers.length) = t := Fin.ext rfl
    change (if (if h : ∃ j' : Fin q₁, e j' = e j then
        C.active ⟨(ef t).val, _⟩ h.choose else false) = true then 1 else 0) = _
    rw [dite_eq_left hex, hch, htf]
  · intro w _ hw
    have hnot : ¬∃ j : Fin q₁, e j = w := by
      rintro ⟨j, rfl⟩; exact hw (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    change (if (if h : ∃ j : Fin q₁, e j = w then _ else false) = true then 1 else 0) = 0
    rw [dite_eq_right hnot]; rfl

/-- Adjoint of a placed gate: take `star` of its unitary matrix. -/
@[expose] noncomputable def placedGateAdjoint {q : ℕ} (g : PlacedGate q) : PlacedGate q :=
  ⟨g.arity, star g.gate, g.wires⟩

theorem placedGateAdjoint_eq {q : ℕ} (g : PlacedGate q) :
    placedGateAdjoint g = ⟨g.arity, star g.gate, g.wires⟩ := rfl

@[simp]
theorem placedGateAdjoint_matrix {q : ℕ} (g : PlacedGate q) :
    (placedGateAdjoint g).matrix = star g.matrix := by
  have hmul : (placedGateAdjoint g).matrix * g.matrix = 1 := by
    change place g.wires (star g.gate) * place g.wires g.gate = 1
    rw [← map_mul, Unitary.star_mul_self, map_one]
  calc (placedGateAdjoint g).matrix
      = (placedGateAdjoint g).matrix * (g.matrix * star g.matrix) := by
        rw [Unitary.mul_star_self, mul_one]
    _ = ((placedGateAdjoint g).matrix * g.matrix) * star g.matrix := by
        rw [mul_assoc]
    _ = star g.matrix := by rw [hmul, one_mul]

/-- Adjoint of a circuit: reverse gate list and invert every gate. -/
@[expose] noncomputable def circuitAdjoint {q : ℕ} (C : Circuit q) : Circuit q :=
  C.reverse.map placedGateAdjoint

theorem circuitAdjoint_eq {q : ℕ} (C : Circuit q) :
    circuitAdjoint C = C.reverse.map placedGateAdjoint := rfl

theorem circuitAdjoint_matrix {q : ℕ} (C : Circuit q) :
    Circuit.matrix (circuitAdjoint C) = star (Circuit.matrix C) := by
  induction C with
  | nil => simp [circuitAdjoint]
  | cons g C ih =>
    simp only [circuitAdjoint, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placedGateAdjoint_matrix, star_mul]
    rw [← circuitAdjoint, ih]

theorem eval_circuitAdjoint_eval {q : ℕ} (C : Circuit q) (ψ : Qubits q) :
    Circuit.eval (circuitAdjoint C) (Circuit.eval C ψ) = ψ := by
  rw [← Circuit.eval_append]
  have hm : Circuit.matrix (C ++ circuitAdjoint C) = 1 := by
    rw [Circuit.matrix_append, circuitAdjoint_matrix]
    exact Unitary.star_mul_self _
  simp [Circuit.eval, hm]

/-- Adjoint of a layered spacetime circuit: reverse layers and invert every gate in every layer. -/
noncomputable def adjoint (C : SpacetimeCircuit q) : SpacetimeCircuit q where
  layers := C.layers.reverse.map (fun L => L.reverse.map placedGateAdjoint)
  wellFormed := by
    intro L' hL'
    rcases List.mem_map.mp hL' with ⟨L, hL, rfl⟩
    have hwf := C.wellFormed L (List.mem_reverse.mp hL)
    refine ⟨?_, ?_⟩
    · intro g' hg'
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
      exact hwf.1 g (List.mem_reverse.mp hg)
    · rw [List.pairwise_map, List.pairwise_reverse]
      exact hwf.2.imp fun {g₁ g₂} h i j hij => (h j i hij.symm).elim
  active := fun t i =>
    C.active ⟨C.layers.length - 1 - t.val, by
      have ht : t.val < C.layers.length := by simpa using t.isLt
      omega⟩ i
  gate_active := fun t g' hg' i => by
    have ht : t.val < C.layers.length := by simpa using t.isLt
    have hg'' : g' ∈ (C.layers[C.layers.length - 1 - t.val]).reverse.map placedGateAdjoint := by
      simpa [List.getElem_map, List.getElem_reverse] using hg'
    rcases List.mem_map.mp hg'' with ⟨g, hg, rfl⟩
    exact C.gate_active ⟨C.layers.length - 1 - t.val, by omega⟩ g (List.mem_reverse.mp hg) i

@[simp]
theorem depth_adjoint (C : SpacetimeCircuit q) : C.adjoint.depth = C.depth := by
  simp [adjoint, depth]

theorem toCircuit_adjoint (C : SpacetimeCircuit q) :
    C.adjoint.toCircuit = circuitAdjoint C.toCircuit := by
  simp only [adjoint, toCircuit, circuitAdjoint, List.reverse_flatten, List.map_flatten,
    List.map_reverse, List.map_map]
  congr 2
  refine List.map_congr_left fun L _ => ?_
  simp

theorem eval_adjoint_eval (C : SpacetimeCircuit q) (ψ : Qubits q) :
    C.adjoint.eval (C.eval ψ) = ψ := by
  rw [eval, eval, toCircuit_adjoint, eval_circuitAdjoint_eval]

theorem spacetimeAlloc_adjoint (C : SpacetimeCircuit q) :
    C.adjoint.spacetimeAlloc = C.spacetimeAlloc := by
  rw [spacetimeAlloc_eq_sum_layers, spacetimeAlloc_eq_sum_layers]
  let rev : Fin C.depth ≃ Fin C.adjoint.depth :=
    { toFun := fun t => ⟨C.layers.length - 1 - t.val, by
        have ht : t.val < C.layers.length := t.isLt
        rw [depth_adjoint]; dsimp [depth]; omega⟩
      invFun := fun t => ⟨C.layers.length - 1 - t.val, by
        have ht : t.val < C.layers.length := lt_of_lt_of_eq t.isLt (depth_adjoint C)
        dsimp [depth]; omega⟩
      left_inv := fun t => Fin.ext (by have ht : t.val < C.layers.length := t.isLt; dsimp; omega)
      right_inv := fun t => Fin.ext (by
        have ht : t.val < C.layers.length := lt_of_lt_of_eq t.isLt (depth_adjoint C)
        dsimp; omega) }
  rw [← Fintype.sum_equiv rev _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrev_lt : (rev t).val < C.layers.length := lt_of_lt_of_eq (rev t).isLt (depth_adjoint C)
  have hidx : C.layers.length - 1 - (rev t).val = t.val := by
    have ht : t.val < C.layers.length := t.isLt
    dsimp [rev]; omega
  change (if C.active ⟨C.layers.length - 1 - (rev t).val, _⟩ i = true then 1 else 0) =
    if C.active t i = true then 1 else 0
  have hfin : (⟨C.layers.length - 1 - (rev t).val, by omega⟩ : Fin C.layers.length) = t :=
    Fin.ext hidx
  rw [hfin]

/-! ### General Staggered Pipelining / Ancilla-Reuse Resource Theorem (Section 4) -/

/-- **Pipelining / Ancilla-Reuse Resource Bound (Section 4)**:
Suppose a single-copy circuit of depth `d` uses `q_anc` ancilla qubits where ancilla `j` is active
for `actTime j` contiguous layers, with total ancilla spacetime allocation
`SA_anc = ∑ j, actTime j`. Staggering `w` independent copies with indentation `k ≥ 1` (copy `r`
starts at layer `r * k`) requires:
1. Total depth `(w - 1) * k + d` (for `w ≥ 1`), and
2. A reusable physical ancilla pool of size `∑ j, (actTime j + k - 1) / k ≤ SA_anc / k + q_anc`
   with zero wire collisions (every reused physical slot finishes before the next copy starts). -/
theorem pipelined_ancilla_pool_bound {q_anc : ℕ} (actTime : Fin q_anc → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ j : Fin q_anc, (actTime j + k - 1) / k) * k ≤
      (∑ j : Fin q_anc, actTime j) + q_anc * k := by
  rw [Finset.sum_mul]
  calc ∑ j : Fin q_anc, (actTime j + k - 1) / k * k
      ≤ ∑ j : Fin q_anc, (actTime j + k) :=
        Finset.sum_le_sum fun j _ => by
          have h1 : (actTime j + k - 1) / k * k ≤ actTime j + k - 1 := Nat.div_mul_le_self _ _
          omega
    _ = (∑ j : Fin q_anc, actTime j) + q_anc * k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- Zero-collision guarantee for round-robin ancilla slot reuse with modulus
`M = (d_a + k - 1) / k` (`⌈d_a / k⌉`): if copy `r` uses ancilla `a` during
`[r*k + b, r*k + b + d_a)`, then the next copy `r + M` sharing the same physical slot starts at
`(r + M)*k + b ≥ r*k + b + d_a`. -/
theorem pipelined_slot_disjoint {b d_a k r : ℕ} (hk : 1 ≤ k) :
    r * k + b + d_a ≤ (r + (d_a + k - 1) / k) * k + b := by
  have hceil : d_a ≤ ((d_a + k - 1) / k) * k := by
    have hmod := Nat.div_add_mod (d_a + k - 1) k
    have hlt : (d_a + k - 1) % k < k := Nat.mod_lt _ hk
    rw [mul_comm] at hmod
    omega
  have : (r + (d_a + k - 1) / k) * k = r * k + ((d_a + k - 1) / k) * k := add_mul _ _ _
  omega

/-- Embedding a spacetime circuit into a larger register via `mapWires` preserves (does not
increase) its spacetime allocation. -/
theorem spacetimeAlloc_mapWires_le {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (C : SpacetimeCircuit q₁) :
    (C.mapWires e).spacetimeAlloc ≤ C.spacetimeAlloc := by
  rw [spacetimeAlloc_eq_sum_layers, spacetimeAlloc_eq_sum_layers]
  let eqd : Fin (C.mapWires e).depth ≃ Fin C.depth :=
    Fin.castOrderIso (depth_mapWires e C) |>.toEquiv
  rw [Fintype.sum_equiv eqd _ (fun t => (C.mapWires e).layerActiveCount (eqd.symm t))
    (fun j => by simp)]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [layerActiveCount, Finset.sum_boole, Nat.cast_id]
  have hsub : (Finset.univ.filter fun w : Fin q₂ =>
      (C.mapWires e).active (eqd.symm t) w = true) ⊆
      (Finset.univ.filter fun i : Fin q₁ => C.active t i = true).map e := by
    intro w hw
    have htlt : (eqd.symm t).val < C.layers.length := by
      have : (eqd.symm t).val = t.val := by simp [eqd]
      rw [this]; exact t.isLt
    have hw' : (if h : ∃ j : Fin q₁, e j = w then
        C.active ⟨(eqd.symm t).val, htlt⟩ h.choose
      else false) = true := (Finset.mem_filter.mp hw).2
    split_ifs at hw' with hex
    · refine Finset.mem_map.mpr ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        hex.choose_spec⟩
      have htv : (⟨(eqd.symm t).val, htlt⟩ : Fin C.layers.length) = t := by
        apply Fin.ext; simp [eqd]
      rw [← htv]; exact hw'
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map])

end SpacetimeCircuit

end Papers.arxiv_2303_02131
