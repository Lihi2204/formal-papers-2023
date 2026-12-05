module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Layered Elementary Quantum Circuits, Depth, Uncomputation, and Phase Kickback

This module formalizes the parallel quantum circuit model of Section 2 (`main.tex:188-205`) and
Section 4 (`main.tex:338-553`) of Cantone, Faro, Pavone, and Viola (`arXiv:2309.01250`) directly
on top of `Cslib.Quantum.Circuit` (`CslibFrontier.Computability.Circuit.Quantum.Basic`):

- `ElementaryGates`: the elementary gate set `{H, Z, NOT, CNOT, Toffoli}` of arity `≤ 3`, where
  every gate is Hermitian and self-inverse (`G * G = 1`).
- `Layer` and `LayeredCircuit`: circuits organized into parallel layers of pairwise wire-disjoint
  elementary gates, so `LayeredCircuit.depth = layers.length` is the exact circuit depth
  (`main.tex:204`), and `LayeredCircuit.toCircuit` compiles into `Cslib.Quantum.Circuit m`.
- Compositional algebra: sequential composition `seq` (`depth = d₁ + d₂`), exact unitary inverse
  `inv` (`depth = d`), parallel composition `par` and `parList` on disjoint wires (`depth = max`),
  wire embedding `remapWires`, Bennett compute-copy-uncompute (`bennettOracle`), and phase kickback
  (`phaseKickback`, `main.tex:341, 421, 511`).
- Elementary placed gates (`hGate`, `zGate`, `xGate`, `cnotGate`, `toffoliGate`, `negIdGate`,
  `fredkinGate`) with their exact computational-basis actions and wire sets.
-/

public section

namespace Papers.arxiv_2309_01250

open Cslib.Quantum Finset Matrix

/-! ### Elementary Self-Inverse Gate Set -/

/-- The elementary quantum gate set `{H, Z, NOT, CNOT, Toffoli}` (all arity `≤ 3` and
self-inverse). -/
noncomputable def ElementaryGates : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.pauliZ⟩, ⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- Every classical involutive gate is self-inverse (`G * G = 1`). -/
theorem gate_ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  apply Subtype.ext
  ext y x
  change (∑ z : Fin k → Bool,
    (Gate.ofInvolutive f hf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y z *
      (Gate.ofInvolutive f hf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x) =
    (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x
  simp only [Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.coe_toPerm,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp [hf x]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pauli-`Z` is self-inverse (`Z * Z = 1`). -/
theorem gate_pauliZ_mul_self : Gate.pauliZ * Gate.pauliZ = 1 := by
  apply Subtype.ext
  ext y x
  change (∑ z : Fin 1 → Bool,
    (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y z *
      (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z x) =
    (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  simp only [Gate.pauliZ_apply, Matrix.one_apply]
  have h1 : ∀ z : Fin 1 → Bool, (y 0 = z 0) ↔ y = z := fun z ↦
    ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ congrFun h 0⟩
  have h2 : ∀ z : Fin 1 → Bool, (z 0 = x 0) ↔ z = x := fun z ↦
    ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ congrFun h 0⟩
  rw [Finset.sum_eq_single x]
  · simp only [h1, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx; cases y 0 <;> simp
    · simp [hyx]
  · intro z _ hzx
    have : z 0 ≠ x 0 := fun h ↦ hzx ((h2 z).mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every gate in `ElementaryGates` is self-inverse (`g * g = 1`). -/
theorem elementaryGate_mul_self {k : ℕ} {g : Gate k} (hg : ⟨k, g⟩ ∈ ElementaryGates) :
    g * g = 1 := by
  simp only [ElementaryGates, Set.mem_insert_iff, Set.mem_singleton_iff, Sigma.mk.inj_iff] at hg
  rcases hg with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
  · cases eq_of_heq hg; exact Gate.hadamard_mul_self
  · cases eq_of_heq hg; exact gate_pauliZ_mul_self
  · cases eq_of_heq hg; exact gate_ofInvolutive_mul_self _ _
  · cases eq_of_heq hg; exact gate_ofInvolutive_mul_self _ _
  · cases eq_of_heq hg; exact gate_ofInvolutive_mul_self _ _

/-! ### Wire Sets, Disjoint Commutation, and Wire Embedding -/

/-- The finite set of wires touched by a placed gate `g`. -/
@[expose] def gateWireSet {m : ℕ} (g : PlacedGate m) : Finset (Fin m) :=
  Finset.univ.image g.wires

theorem mem_gateWireSet_iff {m : ℕ} (g : PlacedGate m) (j : Fin m) :
    j ∈ gateWireSet g ↔ ∃ i, g.wires i = j := by
  simp [gateWireSet]

/-- Two placed gates acting on disjoint wire sets commute
(`g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix`). -/
theorem placedGate_matrix_comm_of_disjoint {m : ℕ} {g₁ g₂ : PlacedGate m}
    (hdisj : Disjoint (gateWireSet g₁) (gateWireSet g₂)) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  classical
  have hdisj' : ∀ j : Fin m, (∃ i, g₁.wires i = j) → ¬∃ i, g₂.wires i = j := by
    intro j h1 h2
    exact Finset.disjoint_left.mp hdisj ((mem_gateWireSet_iff g₁ j).mpr h1)
      ((mem_gateWireSet_iff g₂ j).mpr h2)
  have hprod : ∀ (a b : PlacedGate m) (hd : ∀ j, (∃ i, a.wires i = j) → ¬∃ i, b.wires i = j)
      (y x : Fin m → Bool),
      ((a.matrix * b.matrix : unitaryGroup (Fin m → Bool) ℂ) : Matrix _ _ ℂ) y x =
        if ∀ j, (¬∃ i, a.wires i = j) → (¬∃ i, b.wires i = j) → y j = x j then
          (a.gate : Matrix _ _ ℂ) (y ∘ a.wires) (x ∘ a.wires) *
            (b.gate : Matrix _ _ ℂ) (y ∘ b.wires) (x ∘ b.wires)
        else 0 := by
    intro a b hd y x
    change (∑ z : Fin m → Bool,
      (a.matrix : Matrix _ _ ℂ) y z * (b.matrix : Matrix _ _ ℂ) z x) = _
    split_ifs with hagree
    · let z₀ : Fin m → Bool := fun j ↦ if ∃ i, a.wires i = j then x j else y j
      have hz₀_a : ∀ j, (¬∃ i, a.wires i = j) → y j = z₀ j := fun j hj ↦ by simp [z₀, hj]
      have hz₀_b : ∀ j, (¬∃ i, b.wires i = j) → z₀ j = x j := fun j hjb ↦ by
        by_cases hja : ∃ i, a.wires i = j
        · simp [z₀, hja]
        · simp [z₀, hja, hagree j hja hjb]
      have hz₀_comp_a : z₀ ∘ a.wires = x ∘ a.wires := by
        funext i; simp [z₀]
      have hz₀_comp_b : z₀ ∘ b.wires = y ∘ b.wires := by
        funext i
        have : ¬∃ i', a.wires i' = b.wires i := fun h ↦ hd (b.wires i) h ⟨i, rfl⟩
        simp [z₀, this]
      rw [Finset.sum_eq_single z₀]
      · rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply, hz₀_comp_a, hz₀_comp_b]
        simp only [eq_true hz₀_a, eq_true hz₀_b, ↓reduceIte]
      · intro z _ hzne
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        split_ifs with h1 h2
        · exfalso
          apply hzne
          funext j
          by_cases hja : ∃ i, a.wires i = j
          · simp only [z₀, hja, ↓reduceIte]
            exact h2 j (hd j hja)
          · simp only [z₀, hja, ↓reduceIte]
            exact (h1 j hja).symm
        · simp
        · simp
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro z _
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      split_ifs with h1 h2
      · exfalso
        apply hagree
        intro j hja hjb
        exact (h1 j hja).trans (h2 j hjb)
      · simp
      · simp
      · simp
  apply Subtype.ext
  ext y x
  have hdisj_sym : ∀ j : Fin m, (∃ i, g₂.wires i = j) → ¬∃ i, g₁.wires i = j :=
    fun j h2 h1 ↦ hdisj' j h1 h2
  rw [hprod g₁ g₂ hdisj' y x, hprod g₂ g₁ hdisj_sym y x]
  split_ifs with h1 h2 h2
  · exact mul_comm _ _
  · exfalso; exact h2 (fun j h2' h1' ↦ h1 j h1' h2')
  · exfalso; exact h1 (fun j h1' h2' ↦ h2 j h2' h1')
  · rfl

/-- Placing an elementary self-inverse gate yields a self-inverse matrix. -/
theorem placedGate_matrix_mul_self_of_elementary {m : ℕ} {g : PlacedGate m}
    (hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGates) :
    g.matrix * g.matrix = 1 := by
  simp only [PlacedGate.matrix, ← map_mul, elementaryGate_mul_self hg, map_one]

/-- Remapping the wires of a placed gate along an embedding `e : Fin m ↪ Fin M`. -/
@[expose] def remapGateWires {m M : ℕ} (e : Fin m ↪ Fin M) (g : PlacedGate m) :
    PlacedGate M :=
  ⟨g.arity, g.gate, g.wires.trans e⟩

theorem gateWireSet_remapGateWires {m M : ℕ} (e : Fin m ↪ Fin M) (g : PlacedGate m) :
    gateWireSet (remapGateWires e g) = (gateWireSet g).map e := by
  ext j
  rw [mem_gateWireSet_iff, Finset.mem_map]
  simp only [remapGateWires, mem_gateWireSet_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨g.wires i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨k, ⟨i, hi⟩, hk⟩; exact ⟨i, by change e (g.wires i) = j; rw [hi, hk]⟩

/-! ### Parallel Layers and Layered Quantum Circuits -/

/-- A single parallel layer of pairwise wire-disjoint elementary gates on `m` qubits. -/
@[ext] structure Layer (m : ℕ) where
  /-- The list of elementary gates executed in parallel during this time step. -/
  gates : List (PlacedGate m)
  /-- Every gate in the layer belongs to `ElementaryGates`. -/
  over : ∀ g ∈ gates, ⟨g.arity, g.gate⟩ ∈ ElementaryGates
  /-- Distinct gates in the layer act on pairwise disjoint qubit sets. -/
  pairwise_disjoint : gates.Pairwise (fun g₁ g₂ ↦ Disjoint (gateWireSet g₁) (gateWireSet g₂))

namespace Layer

/-- The empty parallel layer (0 gates). -/
@[expose] def empty (m : ℕ) : Layer m where
  gates := []
  over := fun _ h ↦ by simp at h
  pairwise_disjoint := List.Pairwise.nil

/-- A singleton layer containing one elementary gate. -/
@[expose] def singleton {m : ℕ} (g : PlacedGate m)
    (hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGates) : Layer m where
  gates := [g]
  over := fun g' h ↦ by rcases List.mem_singleton.mp h with rfl; exact hg
  pairwise_disjoint := List.pairwise_singleton _ _

/-- The set of wires touched by any gate in the layer. -/
@[expose] def wireSet {m : ℕ} (L : Layer m) : Finset (Fin m) :=
  L.gates.foldr (fun g acc ↦ gateWireSet g ∪ acc) ∅

theorem mem_wireSet_iff {m : ℕ} (L : Layer m) (j : Fin m) :
    j ∈ L.wireSet ↔ ∃ g ∈ L.gates, j ∈ gateWireSet g := by
  simp only [wireSet]
  generalize L.gates = gs
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Reversing the gate order inside a layer preserves disjointness (and hence the unitary). -/
@[expose] def reverse {m : ℕ} (L : Layer m) : Layer m where
  gates := L.gates.reverse
  over := fun g hg ↦ L.over g (List.mem_reverse.mp hg)
  pairwise_disjoint := by
    rw [List.pairwise_reverse]
    exact L.pairwise_disjoint.imp (fun h ↦ h.symm)

theorem wireSet_reverse {m : ℕ} (L : Layer m) : L.reverse.wireSet = L.wireSet := by
  ext j
  simp [mem_wireSet_iff, reverse]

/-- Combining two wire-disjoint parallel layers into a single parallel layer. -/
@[expose] def merge {m : ℕ} (L₁ L₂ : Layer m) (hdisj : Disjoint L₁.wireSet L₂.wireSet) :
    Layer m where
  gates := L₁.gates ++ L₂.gates
  over := fun g hg ↦ by
    rcases List.mem_append.mp hg with h1 | h2
    · exact L₁.over g h1
    · exact L₂.over g h2
  pairwise_disjoint := by
    rw [List.pairwise_append]
    refine ⟨L₁.pairwise_disjoint, L₂.pairwise_disjoint, fun g₁ h1 g₂ h2 ↦ ?_⟩
    exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      Finset.disjoint_left.mp hdisj
        ((mem_wireSet_iff L₁ j).mpr ⟨g₁, h1, hj1⟩)
        ((mem_wireSet_iff L₂ j).mpr ⟨g₂, h2, hj2⟩)

theorem wireSet_merge {m : ℕ} (L₁ L₂ : Layer m) (hdisj : Disjoint L₁.wireSet L₂.wireSet) :
    (L₁.merge L₂ hdisj).wireSet = L₁.wireSet ∪ L₂.wireSet := by
  ext j
  simp only [mem_wireSet_iff, merge, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨g, h1 | h2, hj⟩
    · exact Or.inl ⟨g, h1, hj⟩
    · exact Or.inr ⟨g, h2, hj⟩
  · rintro (⟨g, h1, hj⟩ | ⟨g, h2, hj⟩)
    · exact ⟨g, Or.inl h1, hj⟩
    · exact ⟨g, Or.inr h2, hj⟩

/-- Remapping all wires of a layer along an embedding `e : Fin m ↪ Fin M`. -/
@[expose] def remapWires {m M : ℕ} (e : Fin m ↪ Fin M) (L : Layer m) : Layer M where
  gates := L.gates.map (remapGateWires e)
  over := fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
    exact L.over g' hg'
  pairwise_disjoint := by
    rw [List.pairwise_map]
    refine L.pairwise_disjoint.imp fun h ↦ ?_
    rw [gateWireSet_remapGateWires, gateWireSet_remapGateWires]
    refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
    rcases Finset.mem_map.mp hj1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hj2 with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp h ha (e.injective hab ▸ hb)

theorem wireSet_remapWires {m M : ℕ} (e : Fin m ↪ Fin M) (L : Layer m) :
    (L.remapWires e).wireSet = L.wireSet.map e := by
  ext j
  simp only [mem_wireSet_iff, remapWires, List.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hj⟩
    rw [gateWireSet_remapGateWires, Finset.mem_map] at hj
    rcases hj with ⟨k, hk, rfl⟩
    exact ⟨k, ⟨g, hg, hk⟩, rfl⟩
  · rintro ⟨k, ⟨g, hg, hk⟩, rfl⟩
    refine ⟨remapGateWires e g, ⟨g, hg, rfl⟩, ?_⟩
    rw [gateWireSet_remapGateWires]
    exact Finset.mem_map_of_mem e hk

end Layer

/-- A layered quantum circuit on `m` qubits: a sequence of parallel layers of elementary gates.
Its `depth` is the number of layers (`main.tex:204`). -/
@[ext] structure LayeredCircuit (m : ℕ) where
  /-- The ordered sequence of parallel layers executed from first to last. -/
  layers : List (Layer m)

namespace LayeredCircuit

/-- The circuit depth (number of parallel time-steps, `main.tex:204`). -/
@[expose] def depth {m : ℕ} (C : LayeredCircuit m) : ℕ := C.layers.length

/-- Flatten a layered circuit into a standard `Cslib.Quantum.Circuit m`. -/
@[expose] def toCircuit {m : ℕ} (C : LayeredCircuit m) : Circuit m :=
  C.layers.flatMap Layer.gates

/-- The unitary action of a layered circuit on `Qubits m`. -/
noncomputable def eval {m : ℕ} (C : LayeredCircuit m) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  C.toCircuit.eval

/-- The finite set of all wires touched by `C`. -/
@[expose] def wireSet {m : ℕ} (C : LayeredCircuit m) : Finset (Fin m) :=
  C.layers.foldr (fun L acc ↦ L.wireSet ∪ acc) ∅

theorem mem_wireSet_iff {m : ℕ} (C : LayeredCircuit m) (j : Fin m) :
    j ∈ C.wireSet ↔ ∃ L ∈ C.layers, j ∈ L.wireSet := by
  obtain ⟨ls⟩ := C
  simp only [wireSet]
  induction ls with
  | nil => simp
  | cons L ls ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Every layered circuit uses only gates from `ElementaryGates`. -/
theorem isOver_elementaryGates {m : ℕ} (C : LayeredCircuit m) :
    C.toCircuit.IsOver ElementaryGates := by
  intro g hg
  rw [toCircuit, List.mem_flatMap] at hg
  obtain ⟨L, _, hgL⟩ := hg
  exact L.over g hgL

/-- The empty layered circuit (depth `0`, identity unitary). -/
@[expose] def empty (m : ℕ) : LayeredCircuit m := ⟨[]⟩

@[simp] theorem depth_empty (m : ℕ) : (empty m).depth = 0 := rfl

@[simp] theorem eval_empty {m : ℕ} (ψ : Qubits m) : (empty m).eval ψ = ψ := by
  simp [eval, toCircuit, empty]

@[simp] theorem wireSet_empty (m : ℕ) : (empty m).wireSet = ∅ := rfl

/-- A 1-layer circuit built from a single `Layer`. -/
@[expose] def ofLayer {m : ℕ} (L : Layer m) : LayeredCircuit m := ⟨[L]⟩

@[simp] theorem depth_ofLayer {m : ℕ} (L : Layer m) : (ofLayer L).depth = 1 := rfl

@[simp] theorem wireSet_ofLayer {m : ℕ} (L : Layer m) : (ofLayer L).wireSet = L.wireSet := by
  simp [wireSet, ofLayer]

/-- A 1-layer circuit containing a single elementary placed gate. -/
@[expose] def singleGate {m : ℕ} (g : PlacedGate m)
    (hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGates) : LayeredCircuit m :=
  ofLayer (Layer.singleton g hg)

@[simp] theorem depth_singleGate {m : ℕ} (g : PlacedGate m)
    (hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGates) : (singleGate g hg).depth = 1 := rfl

@[simp] theorem eval_singleGate {m : ℕ} (g : PlacedGate m)
    (hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGates) (ψ : Qubits m) :
    (singleGate g hg).eval ψ = g.eval ψ := by
  simp [eval, toCircuit, singleGate, ofLayer, Layer.singleton]

@[simp] theorem wireSet_singleGate {m : ℕ} (g : PlacedGate m)
    (hg : ⟨g.arity, g.gate⟩ ∈ ElementaryGates) : (singleGate g hg).wireSet = gateWireSet g := by
  simp [singleGate, Layer.wireSet, Layer.singleton]

/-- Sequential composition `C₁` followed by `C₂`. -/
@[expose] def seq {m : ℕ} (C₁ C₂ : LayeredCircuit m) : LayeredCircuit m :=
  ⟨C₁.layers ++ C₂.layers⟩

@[simp] theorem depth_seq {m : ℕ} (C₁ C₂ : LayeredCircuit m) :
    (seq C₁ C₂).depth = C₁.depth + C₂.depth := by
  simp [depth, seq]

theorem toCircuit_seq {m : ℕ} (C₁ C₂ : LayeredCircuit m) :
    (seq C₁ C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit := by
  simp [toCircuit, seq]

theorem eval_seq {m : ℕ} (C₁ C₂ : LayeredCircuit m) (ψ : Qubits m) :
    (seq C₁ C₂).eval ψ = C₂.eval (C₁.eval ψ) := by
  simp [eval, toCircuit_seq, Circuit.eval_append]

theorem wireSet_seq {m : ℕ} (C₁ C₂ : LayeredCircuit m) :
    (seq C₁ C₂).wireSet = C₁.wireSet ∪ C₂.wireSet := by
  ext j
  simp only [mem_wireSet_iff, seq, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨L, h1 | h2, hj⟩
    · exact Or.inl ⟨L, h1, hj⟩
    · exact Or.inr ⟨L, h2, hj⟩
  · rintro (⟨L, h1, hj⟩ | ⟨L, h2, hj⟩)
    · exact ⟨L, Or.inl h1, hj⟩
    · exact ⟨L, Or.inr h2, hj⟩

/-- Sequential composition of a list of layered circuits. -/
@[expose] def seqList {m : ℕ} : List (LayeredCircuit m) → LayeredCircuit m
  | [] => empty m
  | C :: Cs => seq C (seqList Cs)

@[simp] theorem seqList_nil {m : ℕ} : seqList ([] : List (LayeredCircuit m)) = empty m := rfl

@[simp] theorem seqList_cons {m : ℕ} (C : LayeredCircuit m) (Cs : List (LayeredCircuit m)) :
    seqList (C :: Cs) = seq C (seqList Cs) := rfl

theorem depth_seqList {m : ℕ} (Cs : List (LayeredCircuit m)) :
    (seqList Cs).depth = (Cs.map depth).sum := by
  induction Cs with
  | nil => simp [seqList]
  | cons C Cs ih => simp [seqList, ih]

theorem mem_wireSet_seqList {m : ℕ} (Cs : List (LayeredCircuit m)) (j : Fin m) :
    j ∈ (seqList Cs).wireSet ↔ ∃ C ∈ Cs, j ∈ C.wireSet := by
  induction Cs with
  | nil => simp [seqList]
  | cons C Cs ih => simp [seqList, wireSet_seq, ih]

/-- Reversal / adjoint circuit `C†` obtained by reversing the layers and gates. -/
@[expose] def inv {m : ℕ} (C : LayeredCircuit m) : LayeredCircuit m :=
  ⟨C.layers.reverse.map Layer.reverse⟩

@[simp] theorem depth_inv {m : ℕ} (C : LayeredCircuit m) : C.inv.depth = C.depth := by
  simp [depth, inv]

theorem wireSet_inv {m : ℕ} (C : LayeredCircuit m) : C.inv.wireSet = C.wireSet := by
  ext j
  simp only [mem_wireSet_iff, inv, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, hj⟩
    rw [Layer.wireSet_reverse] at hj
    exact ⟨L, hL, hj⟩
  · rintro ⟨L, hL, hj⟩
    exact ⟨L.reverse, ⟨L, hL, rfl⟩, by rwa [Layer.wireSet_reverse]⟩

private theorem circuit_matrix_reverse_mul {m : ℕ} (gs : List (PlacedGate m))
    (hgs : ∀ g ∈ gs, ⟨g.arity, g.gate⟩ ∈ ElementaryGates) :
    Circuit.matrix gs.reverse * Circuit.matrix gs = 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg : g.matrix * g.matrix = 1 :=
      placedGate_matrix_mul_self_of_elementary (hgs g (by simp))
    have ih' := ih (fun g' hg' ↦ hgs g' (by simp [hg']))
    simp only [List.reverse_cons, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul]
    calc g.matrix * Circuit.matrix gs.reverse * (Circuit.matrix gs * g.matrix)
        = g.matrix * (Circuit.matrix gs.reverse * Circuit.matrix gs) * g.matrix := by
            simp only [mul_assoc]
      _ = g.matrix * 1 * g.matrix := by rw [ih']
      _ = g.matrix * g.matrix := by rw [mul_one]
      _ = 1 := hg

theorem toCircuit_inv {m : ℕ} (C : LayeredCircuit m) : C.inv.toCircuit = C.toCircuit.reverse := by
  obtain ⟨ls⟩ := C
  simp only [inv, toCircuit]
  induction ls with
  | nil => simp
  | cons L ls ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.reverse_append, Layer.reverse, ih]

/-- `C.inv` is the exact left inverse of `C` on all quantum states. -/
theorem eval_inv_eval {m : ℕ} (C : LayeredCircuit m) (ψ : Qubits m) :
    C.inv.eval (C.eval ψ) = ψ := by
  simp only [eval, Circuit.eval, ← unitaryEquiv_mul, toCircuit_inv]
  rw [circuit_matrix_reverse_mul C.toCircuit C.isOver_elementaryGates, unitaryEquiv_one]

/-- `C.inv` is the exact right inverse of `C` on all quantum states. -/
theorem eval_eval_inv {m : ℕ} (C : LayeredCircuit m) (ψ : Qubits m) :
    C.eval (C.inv.eval ψ) = ψ := by
  have hrev : C.toCircuit = C.inv.toCircuit.reverse := by
    rw [toCircuit_inv, List.reverse_reverse]
  simp only [eval, Circuit.eval, ← unitaryEquiv_mul]
  conv_lhs => rw [hrev]
  rw [circuit_matrix_reverse_mul C.inv.toCircuit C.inv.isOver_elementaryGates, unitaryEquiv_one]

/-- Two plain circuits acting on disjoint wire sets commute. -/
private theorem circuit_matrix_comm_of_disjoint {m : ℕ} (C₁ C₂ : Circuit m)
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, Disjoint (gateWireSet g₁) (gateWireSet g₂)) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    have hcomm_g : ∀ D : Circuit m, (∀ g₂ ∈ D, Disjoint (gateWireSet g₁) (gateWireSet g₂)) →
        g₁.matrix * Circuit.matrix D = Circuit.matrix D * g₁.matrix := by
      intro D hD
      induction D with
      | nil => simp
      | cons g₂ D ihD =>
        have h12 := placedGate_matrix_comm_of_disjoint (hD g₂ (by simp))
        have ihD' := ihD (fun g' hg' ↦ hD g' (by simp [hg']))
        simp only [Circuit.matrix_cons]
        calc g₁.matrix * (Circuit.matrix D * g₂.matrix)
            = (g₁.matrix * Circuit.matrix D) * g₂.matrix := by rw [mul_assoc]
          _ = (Circuit.matrix D * g₁.matrix) * g₂.matrix := by rw [ihD']
          _ = Circuit.matrix D * (g₁.matrix * g₂.matrix) := by rw [mul_assoc]
          _ = Circuit.matrix D * (g₂.matrix * g₁.matrix) := by rw [h12]
          _ = (Circuit.matrix D * g₂.matrix) * g₁.matrix := by rw [mul_assoc]
    have ih' := ih (fun g h1 g₂ h2 ↦ hdisj g (by simp [h1]) g₂ h2)
    have hg₁ := hcomm_g C₂ (fun g₂ h2 ↦ hdisj g₁ (by simp) g₂ h2)
    simp only [Circuit.matrix_cons]
    calc (Circuit.matrix C₁ * g₁.matrix) * Circuit.matrix C₂
        = Circuit.matrix C₁ * (g₁.matrix * Circuit.matrix C₂) := by rw [mul_assoc]
      _ = Circuit.matrix C₁ * (Circuit.matrix C₂ * g₁.matrix) := by rw [hg₁]
      _ = (Circuit.matrix C₁ * Circuit.matrix C₂) * g₁.matrix := by rw [mul_assoc]
      _ = (Circuit.matrix C₂ * Circuit.matrix C₁) * g₁.matrix := by rw [ih']
      _ = Circuit.matrix C₂ * (Circuit.matrix C₁ * g₁.matrix) := by rw [mul_assoc]

/-- Two layered circuits on disjoint wire sets commute. -/
theorem eval_comm_of_disjoint {m : ℕ} {C₁ C₂ : LayeredCircuit m}
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) (ψ : Qubits m) :
    C₁.eval (C₂.eval ψ) = C₂.eval (C₁.eval ψ) := by
  have hgd : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit,
      Disjoint (gateWireSet g₁) (gateWireSet g₂) := by
    intro g₁ h1 g₂ h2
    rw [toCircuit, List.mem_flatMap] at h1 h2
    obtain ⟨L₁, hL₁, hg₁⟩ := h1
    obtain ⟨L₂, hL₂, hg₂⟩ := h2
    exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      Finset.disjoint_left.mp hdisj
        ((mem_wireSet_iff C₁ j).mpr ⟨L₁, hL₁, (Layer.mem_wireSet_iff L₁ j).mpr ⟨g₁, hg₁, hj1⟩⟩)
        ((mem_wireSet_iff C₂ j).mpr ⟨L₂, hL₂, (Layer.mem_wireSet_iff L₂ j).mpr ⟨g₂, hg₂, hj2⟩⟩)
  simp only [eval, Circuit.eval, ← unitaryEquiv_mul]
  rw [circuit_matrix_comm_of_disjoint C₁.toCircuit C₂.toCircuit hgd]

/-- Helper zipping two layer lists on disjoint wire sets into parallel layers. -/
private def zipLayers {m : ℕ} :
    (l₁ l₂ : List (Layer m)) →
    (∀ L₁ ∈ l₁, ∀ L₂ ∈ l₂, Disjoint L₁.wireSet L₂.wireSet) →
    List (Layer m)
  | [], l₂, _ => l₂
  | l₁, [], _ => l₁
  | L₁ :: l₁, L₂ :: l₂, hdisj =>
    L₁.merge L₂ (hdisj L₁ (by simp) L₂ (by simp)) ::
      zipLayers l₁ l₂ (fun a ha b hb ↦ hdisj a (by simp [ha]) b (by simp [hb]))

private theorem length_zipLayers {m : ℕ} (l₁ l₂ : List (Layer m))
    (hdisj : ∀ L₁ ∈ l₁, ∀ L₂ ∈ l₂, Disjoint L₁.wireSet L₂.wireSet) :
    (zipLayers l₁ l₂ hdisj).length = max l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [zipLayers]
  | cons L₁ l₁ ih =>
    cases l₂ with
    | nil => simp [zipLayers]
    | cons L₂ l₂ =>
      simp only [zipLayers, List.length_cons, ih]
      omega

private theorem mem_wireSet_zipLayers {m : ℕ} (l₁ l₂ : List (Layer m))
    (hdisj : ∀ L₁ ∈ l₁, ∀ L₂ ∈ l₂, Disjoint L₁.wireSet L₂.wireSet) (j : Fin m) :
    (∃ L ∈ zipLayers l₁ l₂ hdisj, j ∈ L.wireSet) ↔
      (∃ L ∈ l₁, j ∈ L.wireSet) ∨ (∃ L ∈ l₂, j ∈ L.wireSet) := by
  induction l₁ generalizing l₂ with
  | nil => simp [zipLayers]
  | cons L₁ l₁ ih =>
    cases l₂ with
    | nil => simp [zipLayers]
    | cons L₂ l₂ =>
      simp only [zipLayers, List.mem_cons, exists_eq_or_imp, Layer.wireSet_merge, Finset.mem_union]
      rw [ih]
      constructor
      · rintro ((h1 | h2) | (h3 | h4))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (Or.inr h4)
      · rintro ((h1 | h3) | (h2 | h4))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h3)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr h4)

private theorem matrix_flatMap_zipLayers {m : ℕ} (l₁ l₂ : List (Layer m))
    (hdisj : ∀ L₁ ∈ l₁, ∀ L₂ ∈ l₂, Disjoint L₁.wireSet L₂.wireSet) :
    Circuit.matrix ((zipLayers l₁ l₂ hdisj).flatMap Layer.gates) =
      Circuit.matrix (l₂.flatMap Layer.gates) * Circuit.matrix (l₁.flatMap Layer.gates) := by
  induction l₁ generalizing l₂ with
  | nil => simp [zipLayers]
  | cons L₁ l₁ ih =>
    cases l₂ with
    | nil => simp [zipLayers]
    | cons L₂ l₂ =>
      have hcomm : Circuit.matrix (l₁.flatMap Layer.gates) * Circuit.matrix L₂.gates =
          Circuit.matrix L₂.gates * Circuit.matrix (l₁.flatMap Layer.gates) := by
        apply circuit_matrix_comm_of_disjoint
        intro g₁ h1 g₂ h2
        rw [List.mem_flatMap] at h1
        obtain ⟨L₁', hL₁', hg₁⟩ := h1
        exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          Finset.disjoint_left.mp (hdisj L₁' (by simp [hL₁']) L₂ (by simp))
            ((Layer.mem_wireSet_iff L₁' j).mpr ⟨g₁, hg₁, hj1⟩)
            ((Layer.mem_wireSet_iff L₂ j).mpr ⟨g₂, h2, hj2⟩)
      simp only [zipLayers, List.flatMap_cons, Layer.merge, Circuit.matrix_append, ih]
      calc (Circuit.matrix (l₂.flatMap Layer.gates) * Circuit.matrix (l₁.flatMap Layer.gates)) *
            (Circuit.matrix L₂.gates * Circuit.matrix L₁.gates)
          = Circuit.matrix (l₂.flatMap Layer.gates) *
              ((Circuit.matrix (l₁.flatMap Layer.gates) * Circuit.matrix L₂.gates) *
                Circuit.matrix L₁.gates) := by simp only [mul_assoc]
        _ = Circuit.matrix (l₂.flatMap Layer.gates) *
              ((Circuit.matrix L₂.gates * Circuit.matrix (l₁.flatMap Layer.gates)) *
                Circuit.matrix L₁.gates) := by rw [hcomm]
        _ = (Circuit.matrix (l₂.flatMap Layer.gates) * Circuit.matrix L₂.gates) *
              (Circuit.matrix (l₁.flatMap Layer.gates) * Circuit.matrix L₁.gates) := by
            simp only [mul_assoc]

/-- Parallel composition of two layered circuits acting on disjoint wire sets. -/
def par {m : ℕ} (C₁ C₂ : LayeredCircuit m)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) : LayeredCircuit m :=
  ⟨zipLayers C₁.layers C₂.layers (fun L₁ h1 L₂ h2 ↦
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      Finset.disjoint_left.mp hdisj
        ((mem_wireSet_iff C₁ j).mpr ⟨L₁, h1, hj1⟩)
        ((mem_wireSet_iff C₂ j).mpr ⟨L₂, h2, hj2⟩))⟩

theorem depth_par {m : ℕ} (C₁ C₂ : LayeredCircuit m)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (par C₁ C₂ hdisj).depth = max C₁.depth C₂.depth :=
  length_zipLayers _ _ _

theorem wireSet_par {m : ℕ} (C₁ C₂ : LayeredCircuit m)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (par C₁ C₂ hdisj).wireSet = C₁.wireSet ∪ C₂.wireSet := by
  ext j
  simp only [mem_wireSet_iff, par, Finset.mem_union]
  exact mem_wireSet_zipLayers _ _ _ j

theorem eval_par {m : ℕ} (C₁ C₂ : LayeredCircuit m)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) (ψ : Qubits m) :
    (par C₁ C₂ hdisj).eval ψ = C₂.eval (C₁.eval ψ) := by
  simp only [eval, Circuit.eval, ← unitaryEquiv_mul, par, toCircuit]
  rw [matrix_flatMap_zipLayers]

/-- Internal helper building `parList` together with its wire-set characterization. -/
private def parListAux {m : ℕ} :
    (Cs : List (LayeredCircuit m)) →
    Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet) →
    { R : LayeredCircuit m // ∀ j, j ∈ R.wireSet ↔ ∃ C ∈ Cs, j ∈ C.wireSet }
  | [], _ => ⟨empty m, fun j ↦ by simp⟩
  | C :: Cs, h =>
    let tail := parListAux Cs h.tail
    have hdisj : Disjoint C.wireSet tail.1.wireSet :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        obtain ⟨D, hD, hjD⟩ := (tail.2 j).mp hj2
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp h).1 D hD) hj1 hjD
    ⟨par C tail.1 hdisj, fun j ↦ by
      simp only [wireSet_par, Finset.mem_union, tail.2 j, List.mem_cons, exists_eq_or_imp]⟩

/-- Parallel composition of a list of pairwise wire-disjoint layered circuits. -/
def parList {m : ℕ} (Cs : List (LayeredCircuit m))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) : LayeredCircuit m :=
  (parListAux Cs h).1

theorem mem_wireSet_parList {m : ℕ} (Cs : List (LayeredCircuit m))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) (j : Fin m) :
    j ∈ (parList Cs h).wireSet ↔ ∃ C ∈ Cs, j ∈ C.wireSet :=
  (parListAux Cs h).2 j

theorem depth_parList_le {m : ℕ} (Cs : List (LayeredCircuit m))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) {d : ℕ}
    (hd : ∀ C ∈ Cs, C.depth ≤ d) :
    (parList Cs h).depth ≤ d := by
  induction Cs with
  | nil => simp [parList, parListAux]
  | cons C Cs ih =>
    simp only [parList, parListAux, depth_par]
    exact max_le (hd C (by simp)) (ih h.tail (fun C' hC' ↦ hd C' (by simp [hC'])))

theorem eval_parList {m : ℕ} (Cs : List (LayeredCircuit m))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) (ψ : Qubits m) :
    (parList Cs h).eval ψ = (seqList Cs).eval ψ := by
  induction Cs generalizing ψ with
  | nil => simp [parList, parListAux, seqList]
  | cons C Cs ih =>
    simp only [parList, parListAux, seqList, eval_par, eval_seq]
    exact ih h.tail (C.eval ψ)

/-- Remap all wires of a layered circuit along an embedding `e : Fin m ↪ Fin M`. -/
@[expose] def remapWires {m M : ℕ} (e : Fin m ↪ Fin M) (C : LayeredCircuit m) :
    LayeredCircuit M :=
  ⟨C.layers.map (Layer.remapWires e)⟩

@[simp] theorem depth_remapWires {m M : ℕ} (e : Fin m ↪ Fin M) (C : LayeredCircuit m) :
    (C.remapWires e).depth = C.depth := by
  simp [depth, remapWires]

theorem wireSet_remapWires {m M : ℕ} (e : Fin m ↪ Fin M) (C : LayeredCircuit m) :
    (C.remapWires e).wireSet = C.wireSet.map e := by
  ext j
  simp only [mem_wireSet_iff, remapWires, List.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, hj⟩
    rw [Layer.wireSet_remapWires, Finset.mem_map] at hj
    rcases hj with ⟨k, hk, rfl⟩
    exact ⟨k, ⟨L, hL, hk⟩, rfl⟩
  · rintro ⟨k, ⟨L, hL, hk⟩, rfl⟩
    refine ⟨L.remapWires e, ⟨L, hL, rfl⟩, ?_⟩
    rw [Layer.wireSet_remapWires]
    exact Finset.mem_map_of_mem e hk

theorem remapWires_seq {m M : ℕ} (e : Fin m ↪ Fin M) (C₁ C₂ : LayeredCircuit m) :
    (seq C₁ C₂).remapWires e = seq (C₁.remapWires e) (C₂.remapWires e) := by
  simp [remapWires, seq]

theorem remapWires_inv {m M : ℕ} (e : Fin m ↪ Fin M) (C : LayeredCircuit m) :
    C.inv.remapWires e = (C.remapWires e).inv := by
  ext : 1
  simp only [remapWires, inv, List.map_map, List.map_reverse]
  congr 1
  refine List.map_congr_left fun L _ ↦ ?_
  ext : 1
  simp [Layer.remapWires, Layer.reverse]

end LayeredCircuit

/-! ### Elementary Placed Gate Constructors and Basis Actions -/

/-- Single-wire embedding `Fin 1 ↪ Fin m`. -/
@[expose] def wire1 {m : ℕ} (a : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ ↦ a, fun i j _ ↦ Subsingleton.elim i j⟩

@[simp] theorem wire1_apply {m : ℕ} (a : Fin m) (i : Fin 1) : wire1 a i = a := rfl

/-- Two-wire embedding `Fin 2 ↪ Fin m` from distinct wires `a ≠ b`. -/
@[expose] def wire2 {m : ℕ} (a b : Fin m) (hab : a ≠ b) : Fin 2 ↪ Fin m :=
  ⟨fun i ↦ if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Three-wire embedding `Fin 3 ↪ Fin m` from pairwise distinct wires. -/
@[expose] def wire3 {m : ℕ} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin m :=
  ⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem hadamard_mem_elementaryGates : ⟨1, Gate.hadamard⟩ ∈ ElementaryGates := by
  simp [ElementaryGates]

private theorem pauliZ_mem_elementaryGates : ⟨1, Gate.pauliZ⟩ ∈ ElementaryGates := by
  simp [ElementaryGates]

private theorem not_mem_elementaryGates : ⟨1, Gate.not⟩ ∈ ElementaryGates := by
  simp [ElementaryGates]

private theorem cnot_mem_elementaryGates : ⟨2, Gate.cnot⟩ ∈ ElementaryGates := by
  simp [ElementaryGates]

private theorem toffoli_mem_elementaryGates : ⟨3, Gate.toffoli⟩ ∈ ElementaryGates := by
  simp [ElementaryGates]

/-- Hadamard gate placed on wire `a`. -/
noncomputable def hGate {m : ℕ} (a : Fin m) : LayeredCircuit m :=
  LayeredCircuit.singleGate ⟨1, Gate.hadamard, wire1 a⟩ hadamard_mem_elementaryGates

/-- Pauli-`Z` gate placed on wire `a`. -/
noncomputable def zGate {m : ℕ} (a : Fin m) : LayeredCircuit m :=
  LayeredCircuit.singleGate ⟨1, Gate.pauliZ, wire1 a⟩ pauliZ_mem_elementaryGates

/-- NOT (`X`) gate placed on wire `a`. -/
noncomputable def xGate {m : ℕ} (a : Fin m) : LayeredCircuit m :=
  LayeredCircuit.singleGate ⟨1, Gate.not, wire1 a⟩ not_mem_elementaryGates

/-- CNOT (`CX`) gate with control `c` and target `t` (`c ≠ t`). -/
noncomputable def cnotGate {m : ℕ} (c t : Fin m) (hct : c ≠ t) : LayeredCircuit m :=
  LayeredCircuit.singleGate ⟨2, Gate.cnot, wire2 c t hct⟩ cnot_mem_elementaryGates

/-- Toffoli (`CCX`) gate with controls `c₁, c₂` and target `t`. -/
noncomputable def toffoliGate {m : ℕ} (c₁ c₂ t : Fin m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : LayeredCircuit m :=
  LayeredCircuit.singleGate ⟨3, Gate.toffoli, wire3 c₁ c₂ t h12 h1t h2t⟩
    toffoli_mem_elementaryGates

@[simp] theorem depth_hGate {m : ℕ} (a : Fin m) : (hGate a).depth = 1 :=
  LayeredCircuit.depth_singleGate _ _
@[simp] theorem depth_zGate {m : ℕ} (a : Fin m) : (zGate a).depth = 1 :=
  LayeredCircuit.depth_singleGate _ _
@[simp] theorem depth_xGate {m : ℕ} (a : Fin m) : (xGate a).depth = 1 :=
  LayeredCircuit.depth_singleGate _ _
@[simp] theorem depth_cnotGate {m : ℕ} (c t : Fin m) (hct : c ≠ t) :
    (cnotGate c t hct).depth = 1 :=
  LayeredCircuit.depth_singleGate _ _
@[simp] theorem depth_toffoliGate {m : ℕ} (c₁ c₂ t : Fin m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (toffoliGate c₁ c₂ t h12 h1t h2t).depth = 1 :=
  LayeredCircuit.depth_singleGate _ _

theorem wireSet_hGate {m : ℕ} (a : Fin m) : (hGate a).wireSet = {a} := by
  ext j
  rw [hGate, LayeredCircuit.wireSet_singleGate, mem_gateWireSet_iff]
  simp [eq_comm]

theorem wireSet_zGate {m : ℕ} (a : Fin m) : (zGate a).wireSet = {a} := by
  ext j
  rw [zGate, LayeredCircuit.wireSet_singleGate, mem_gateWireSet_iff]
  simp [eq_comm]

theorem wireSet_xGate {m : ℕ} (a : Fin m) : (xGate a).wireSet = {a} := by
  ext j
  rw [xGate, LayeredCircuit.wireSet_singleGate, mem_gateWireSet_iff]
  simp [eq_comm]

theorem wireSet_cnotGate {m : ℕ} (c t : Fin m) (hct : c ≠ t) :
    (cnotGate c t hct).wireSet = {c, t} := by
  ext j
  simp only [cnotGate, LayeredCircuit.wireSet_singleGate, mem_gateWireSet_iff,
    Finset.mem_insert, Finset.mem_singleton, wire2, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem wireSet_toffoliGate {m : ℕ} (c₁ c₂ t : Fin m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (toffoliGate c₁ c₂ t h12 h1t h2t).wireSet = {c₁, c₂, t} := by
  ext j
  simp only [toffoliGate, LayeredCircuit.wireSet_singleGate, mem_gateWireSet_iff,
    Finset.mem_insert, Finset.mem_singleton, wire3, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- `hGate a` is its own inverse. -/
theorem inv_hGate {m : ℕ} (a : Fin m) : (hGate a).inv = hGate a := by
  ext : 1
  simp [hGate, LayeredCircuit.inv, LayeredCircuit.singleGate, LayeredCircuit.ofLayer,
    Layer.singleton, Layer.reverse]

/-- Basis action of `xGate a`: flips bit `a`. -/
theorem eval_xGate_ket {m : ℕ} (a : Fin m) (x : Fin m → Bool) :
    (xGate a).eval (ket x) = ket (Function.update x a (!x a)) := by
  rw [xGate, LayeredCircuit.eval_singleGate]
  exact PlacedGate.eval_ofPerm_ket_of_update _ (wire1 a) 0 (fun z ↦ !z 0)
    (fun z ↦ by funext i; fin_cases i; rfl) x

/-- Basis action of `cnotGate c t`: XORs bit `c` into bit `t`. -/
theorem eval_cnotGate_ket {m : ℕ} (c t : Fin m) (hct : c ≠ t) (x : Fin m → Bool) :
    (cnotGate c t hct).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  rw [cnotGate, LayeredCircuit.eval_singleGate]
  exact PlacedGate.eval_ofPerm_ket_of_update _ (wire2 c t hct) 1 (fun z ↦ z 1 ^^ z 0)
    (fun z ↦ by funext i; fin_cases i <;> rfl) x

/-- Basis action of `toffoliGate c₁ c₂ t`: XORs `x c₁ && x c₂` into bit `t`. -/
theorem eval_toffoliGate_ket {m : ℕ} (c₁ c₂ t : Fin m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin m → Bool) :
    (toffoliGate c₁ c₂ t h12 h1t h2t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  rw [toffoliGate, LayeredCircuit.eval_singleGate]
  exact PlacedGate.eval_ofPerm_ket_of_update _ (wire3 c₁ c₂ t h12 h1t h2t) 2
    (fun z ↦ z 2 ^^ (z 0 && z 1))
    (fun z ↦ by funext i; fin_cases i <;> rfl) x

/-- Basis action of `zGate a`: multiplies `|x⟩` by `(-1)^{x a}`. -/
theorem eval_zGate_ket {m : ℕ} (a : Fin m) (x : Fin m → Bool) :
    (zGate a).eval (ket x) = (if x a then (-1 : ℂ) else 1) • ket x := by
  rw [zGate, LayeredCircuit.eval_singleGate]
  ext y
  simp only [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.pauliZ_apply,
    PiLp.smul_apply, ket_apply, smul_eq_mul, Function.comp_apply, wire1_apply, exists_const]
  by_cases hyx : y = x
  · subst hyx; by_cases hya : y a = true <;> simp [hya]
  · have hnot : ¬((∀ j, ¬a = j → y j = x j) ∧ y a = x a) := by
      rintro ⟨hoff, ha⟩
      apply hyx
      funext j
      by_cases hja : a = j
      · subst hja; exact ha
      · exact hoff j hja
    simp only [hyx, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, ¬a = j → y j = x j
    · have h2 : y a ≠ x a := fun h ↦ hnot ⟨h1, h⟩
      simp only [eq_true h1, eq_false h2, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]

/-- Basis action of `hGate a`: maps `|x⟩` to `(1/√2)(|x[a:=0]⟩ + (-1)^{x a} |x[a:=1]⟩)`. -/
theorem eval_hGate_ket {m : ℕ} (a : Fin m) (x : Fin m → Bool) :
    (hGate a).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x a false) +
          (if x a then (-1 : ℂ) else 1) • ket (Function.update x a true)) := by
  rw [hGate, LayeredCircuit.eval_singleGate]
  ext y
  simp only [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.hadamard_apply,
    PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul, Function.comp_apply, wire1_apply,
    exists_const]
  by_cases hoff : ∀ j, ¬a = j → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have hy_eq (b : Bool) : y = Function.update x a b ↔ y a = b := by
      constructor
      · intro h; rw [h]; simp
      · intro h; funext j
        by_cases hja : j = a
        · subst hja; simp [h]
        · simp [Function.update_of_ne hja, hoff j (Ne.symm hja)]
    rw [if_congr (hy_eq false) rfl rfl, if_congr (hy_eq true) rfl rfl]
    by_cases hya : y a = true <;> by_cases hxa : x a = true <;> simp [hya, hxa]
  · simp only [eq_false hoff, ↓reduceIte]
    have hne (b : Bool) : y ≠ Function.update x a b := by
      intro h; apply hoff; intro j hj
      rw [h, Function.update_of_ne (Ne.symm hj)]
    simp [hne false, hne true]

/-- Global-phase `-1` gate on wire `a`: `X ; Z ; X ; Z` has depth `4` and acts as `-I`. -/
noncomputable def negIdGate {m : ℕ} (a : Fin m) : LayeredCircuit m :=
  LayeredCircuit.seq (xGate a)
    (LayeredCircuit.seq (zGate a) (LayeredCircuit.seq (xGate a) (zGate a)))

@[simp] theorem depth_negIdGate {m : ℕ} (a : Fin m) : (negIdGate a).depth = 4 := by
  simp [negIdGate]

theorem wireSet_negIdGate {m : ℕ} (a : Fin m) : (negIdGate a).wireSet = {a} := by
  simp [negIdGate, LayeredCircuit.wireSet_seq, wireSet_xGate, wireSet_zGate]

theorem eval_negIdGate_ket {m : ℕ} (a : Fin m) (x : Fin m → Bool) :
    (negIdGate a).eval (ket x) = (-1 : ℂ) • ket x := by
  simp only [negIdGate, LayeredCircuit.eval_seq, eval_xGate_ket, eval_zGate_ket, map_smul]
  have hupd :
      Function.update (Function.update x a (!x a)) a (!Function.update x a (!x a) a) = x := by
    funext j
    by_cases hja : j = a
    · subst hja; simp
    · simp [Function.update_of_ne hja]
  rw [hupd]
  cases h : x a <;> simp

/-- Controlled-SWAP (Fredkin) gate of depth `3`: swaps `u` and `v` iff control `c` is `true`. -/
noncomputable def fredkinGate {m : ℕ} (c u v : Fin m)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) : LayeredCircuit m :=
  LayeredCircuit.seq (cnotGate v u huv.symm)
    (LayeredCircuit.seq (toffoliGate c u v hcu hcv huv) (cnotGate v u huv.symm))

@[simp] theorem depth_fredkinGate {m : ℕ} (c u v : Fin m)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) :
    (fredkinGate c u v hcu hcv huv).depth = 3 := by
  simp [fredkinGate]

theorem wireSet_fredkinGate {m : ℕ} (c u v : Fin m)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) :
    (fredkinGate c u v hcu hcv huv).wireSet = {c, u, v} := by
  ext j
  simp only [fredkinGate, LayeredCircuit.wireSet_seq, wireSet_cnotGate, wireSet_toffoliGate,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem eval_fredkinGate_ket {m : ℕ} (c u v : Fin m)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (x : Fin m → Bool) :
    (fredkinGate c u v hcu hcv huv).eval (ket x) =
      ket (if x c then Function.update (Function.update x u (x v)) v (x u) else x) := by
  simp only [fredkinGate, LayeredCircuit.eval_seq, eval_cnotGate_ket, eval_toffoliGate_ket]
  congr 1
  funext j
  by_cases hjc : j = c
  · rw [hjc]
    cases hc : x c <;>
      simp [Function.update_of_ne hcu, Function.update_of_ne hcv, hc]
  · by_cases hju : j = u
    · rw [hju]
      cases hc : x c <;> cases hu : x u <;> cases hv : x v <;>
        simp [hcu, huv, huv.symm, hc, hu, hv]
    · by_cases hjv : j = v
      · rw [hjv]
        cases hc : x c <;> cases hu : x u <;> cases hv : x v <;>
          simp [hcu, huv, huv.symm, hc, hv]
      · cases x c <;> simp [Function.update_of_ne hju, Function.update_of_ne hjv]

/-! ### Wire Independence, Bennett Uncomputation, and Phase Kickback -/

/-- A circuit `C` that does not touch wire `w` preserves bit `w` and commutes with updating `w`. -/
theorem eval_ket_update_of_notMem_wireSet {m : ℕ} {C : LayeredCircuit m} {w : Fin m}
    (hw : w ∉ C.wireSet) {x y : Fin m → Bool} (hC : C.eval (ket x) = ket y) (b : Bool) :
    C.eval (ket (Function.update x w b)) = ket (Function.update y w b) ∧ y w = x w := by
  have hdisj : Disjoint C.wireSet (xGate w).wireSet := by
    rw [wireSet_xGate]; exact Finset.disjoint_singleton_right.mpr hw
  have hdisjZ : Disjoint C.wireSet (zGate w).wireSet := by
    rw [wireSet_zGate]; exact Finset.disjoint_singleton_right.mpr hw
  have hyw : y w = x w := by
    have hz := LayeredCircuit.eval_comm_of_disjoint hdisjZ (ket x)
    rw [hC, eval_zGate_ket, eval_zGate_ket, map_smul, hC] at hz
    have hcoeff := congrArg (fun v : Qubits m ↦ v.ofLp y) hz
    simp only [PiLp.smul_apply, ket_apply, ↓reduceIte, smul_eq_mul, mul_one] at hcoeff
    cases hy : y w <;> cases hx : x w
    · rfl
    · exfalso
      simp only [hy, hx, Bool.false_eq_true, ↓reduceIte] at hcoeff
      have hre := congrArg Complex.re hcoeff
      simp at hre
      linarith
    · exfalso
      simp only [hy, hx, Bool.false_eq_true, ↓reduceIte] at hcoeff
      have hre := congrArg Complex.re hcoeff
      simp at hre
      linarith
    · rfl
  refine ⟨?_, hyw⟩
  by_cases hbx : b = x w
  · subst hbx
    rw [Function.update_eq_self, ← hyw, Function.update_eq_self, hC]
  · have hb : b = !x w := by cases b <;> cases hx : x w <;> simp_all
    subst hb
    have hcomm := LayeredCircuit.eval_comm_of_disjoint hdisj (ket x)
    rw [eval_xGate_ket, hC, eval_xGate_ket, hyw] at hcomm
    exact hcomm

/-- **Bennett compute-copy-uncompute Boolean oracle** (`main.tex:432-434, 531-535`):
if `C` computes a Boolean predicate `P x` onto wire `ans` without touching wire `out`, then
`C ; CNOT(ans, out) ; C†` has depth `2 * C.depth + 1` and maps `|x⟩ ↦ |x[out := x out ⊕ P x]⟩`,
restoring all other wires (including every ancilla) to their initial values. -/
noncomputable def bennettOracle {m : ℕ} (C : LayeredCircuit m) (ans out : Fin m)
    (hne : ans ≠ out) : LayeredCircuit m :=
  LayeredCircuit.seq C (LayeredCircuit.seq (cnotGate ans out hne) C.inv)

theorem depth_bennettOracle {m : ℕ} (C : LayeredCircuit m) (ans out : Fin m) (hne : ans ≠ out) :
    (bennettOracle C ans out hne).depth = 2 * C.depth + 1 := by
  simp only [bennettOracle, LayeredCircuit.depth_seq, depth_cnotGate, LayeredCircuit.depth_inv]
  omega

theorem wireSet_bennettOracle {m : ℕ} (C : LayeredCircuit m) (ans out : Fin m) (hne : ans ≠ out) :
    (bennettOracle C ans out hne).wireSet = C.wireSet ∪ {ans, out} := by
  ext j
  simp only [bennettOracle, LayeredCircuit.wireSet_seq, wireSet_cnotGate,
    LayeredCircuit.wireSet_inv, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem eval_bennettOracle_ket {m : ℕ} (C : LayeredCircuit m) (ans out : Fin m) (hne : ans ≠ out)
    (hout : out ∉ C.wireSet) {x y : Fin m → Bool} (hC : C.eval (ket x) = ket y) :
    (bennettOracle C ans out hne).eval (ket x) =
      ket (Function.update x out (x out ^^ y ans)) := by
  have ⟨hupd, hyo⟩ := eval_ket_update_of_notMem_wireSet hout hC (x out ^^ y ans)
  simp only [bennettOracle, LayeredCircuit.eval_seq, hC, eval_cnotGate_ket, hyo]
  rw [← hupd, LayeredCircuit.eval_inv_eval]

/-- **Phase kickback** (`main.tex:341, 421, 511`): wrapping a Boolean oracle `U` on output wire
`out` with `X ; H` before and `H ; X` after yields a phase oracle `(-1)^{P x}` on every basis state
with `x out = false`. -/
noncomputable def phaseKickback {m : ℕ} (U : LayeredCircuit m) (out : Fin m) : LayeredCircuit m :=
  LayeredCircuit.seq (LayeredCircuit.seq (xGate out) (hGate out))
    (LayeredCircuit.seq U (LayeredCircuit.seq (hGate out) (xGate out)))

theorem depth_phaseKickback {m : ℕ} (U : LayeredCircuit m) (out : Fin m) :
    (phaseKickback U out).depth = U.depth + 4 := by
  simp only [phaseKickback, LayeredCircuit.depth_seq, depth_xGate, depth_hGate]
  omega

theorem wireSet_phaseKickback {m : ℕ} (U : LayeredCircuit m) (out : Fin m) :
    (phaseKickback U out).wireSet = U.wireSet ∪ {out} := by
  ext j
  simp only [phaseKickback, LayeredCircuit.wireSet_seq, wireSet_xGate, wireSet_hGate,
    Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Exact action of `phaseKickback U out` on a basis state with `x out = false`. -/
theorem eval_phaseKickback_ket {m : ℕ} (U : LayeredCircuit m) (out : Fin m)
    {x : Fin m → Bool} (hx0 : x out = false) {b : Bool}
    (hU : ∀ c : Bool, U.eval (ket (Function.update x out c)) =
      ket (Function.update x out (c ^^ b))) :
    (phaseKickback U out).eval (ket x) = (if b then (-1 : ℂ) else 1) • ket x := by
  set prep := LayeredCircuit.seq (xGate out) (hGate out)
  have h1 : prep.eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x out false) - ket (Function.update x out true)) := by
    simp only [prep, LayeredCircuit.eval_seq, eval_xGate_ket, hx0, Bool.not_false, eval_hGate_ket,
      Function.update_idem, Function.update_self, ↓reduceIte, neg_one_smul, sub_eq_add_neg]
  have hinv_eq : LayeredCircuit.seq (hGate out) (xGate out) = prep.inv := by
    ext : 1
    simp [prep, LayeredCircuit.seq, LayeredCircuit.inv, xGate, hGate, LayeredCircuit.singleGate,
      LayeredCircuit.ofLayer, Layer.singleton, Layer.reverse]
  have hU_minus : U.eval ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (Function.update x out false) - ket (Function.update x out true))) =
      (if b then (-1 : ℂ) else 1) • ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x out false) - ket (Function.update x out true))) := by
    rw [map_smul, map_sub, hU false, hU true]
    cases b <;> simp [sub_eq_add_neg, add_comm]
  rw [phaseKickback, LayeredCircuit.eval_seq, LayeredCircuit.eval_seq]
  change (LayeredCircuit.seq (hGate out) (xGate out)).eval (U.eval (prep.eval (ket x))) = _
  rw [h1, hU_minus, map_smul, hinv_eq, ← h1, LayeredCircuit.eval_inv_eval]

end Papers.arxiv_2309_01250
