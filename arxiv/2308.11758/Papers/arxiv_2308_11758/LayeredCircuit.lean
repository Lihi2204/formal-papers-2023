module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Quantum Circuits for Fixed Substring Matching Problems",
   arXiv:2308.11758, https://arxiv.org/abs/2308.11758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Layered Parallel Quantum Circuits, Depth, Fanout, and Multi-Controlled NOT

This module formalizes the circuit depth model and elementary quantum operators of Section 2 of
Cantone, Faro, Pavone, and Viola, *Quantum Circuits for Fixed Substring Matching Problems*
(`arXiv:2308.11758`), directly atop `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum`).

## Main definitions

* `Papers.arxiv_2308_11758.gateQubits`, `GatesDisjoint`, `IsParallelLayer`, `IsClassicalLayer`,
  `LayeredCircuit`, `IsValidLayered`, `IsClassicalLayered`: discrete time-step layered quantum
  circuits over `{H, NOT, CNOT, Toffoli}` (`Cslib.Quantum.GateCode`) where gates in each layer act
  on pairwise disjoint qubits (§2.1).
* `Papers.arxiv_2308_11758.layeredDepth`, `layeredSize`, `layeredRev`, `toQuantumCircuit`:
  depth, gate count, reversal (uncomputation), and compilation to `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2308_11758.asapDepth`: intrinsic greedy ASAP DAG depth of a flat gate-code list.
* `Papers.arxiv_2308_11758.parLayers`, `parMany`: parallel composition of wire-disjoint layered
  circuits.
* `Papers.arxiv_2308_11758.swapCircuit`, `fredkinCircuit`: depth-3 Swap and Fredkin gates (§2.2).
* `Papers.arxiv_2308_11758.fanoutCircuit`: zero-ancilla divide-and-conquer binary-tree Fanout
  circuit of depth `≤ Nat.clog 2 (targets.length + 1)` (§2.2).
* `Papers.arxiv_2308_11758.mcnotCircuit`: balanced binary-tree multi-controlled NOT (M-CNOT)
  circuit with clean ancilla uncomputation and depth `≤ 2 * Nat.clog 2 ctrls.length + 1` (§2.2).

## Main results

* `Papers.arxiv_2308_11758.asapDepth_flatten_le_depth`: every valid layered circuit's layer count
  upper-bounds the intrinsic ASAP DAG depth of its flat gate list.
* `Papers.arxiv_2308_11758.pauliZ_eq_hadamard_not_hadamard`: `Z = H X H` (§2.2).
* `Papers.arxiv_2308_11758.readBit_classicalRun_fanoutCircuit`, `fanoutCircuit_depth_le`: exact
  semantics and `O(log m)` depth of zero-ancilla Fanout (§2.2).
* `Papers.arxiv_2308_11758.readBit_classicalRun_mcnotCircuit`, `mcnotCircuit_depth_le`: exact
  semantics, clean ancilla restoration, and `O(log m)` depth of M-CNOT (§2.2).
-/

public section

namespace Papers.arxiv_2308_11758

open Cslib.Quantum Cslib.Quantum.GateCode

section LayeredModel

/-- The list of qubits touched by a gate code: its target followed by its controls. -/
@[expose] def gateQubits (g : GateCode) : List ℕ :=
  g.2.1 :: g.2.2

/-- Explicit qubit list of a gate code tuple `(p, t, cs)`. -/
@[simp] theorem gateQubits_mk (p : Bool) (t : ℕ) (cs : List ℕ) :
    gateQubits (p, t, cs) = t :: cs := rfl

/-- Two gate codes act on disjoint sets of qubits. -/
@[expose] def GatesDisjoint (g₁ g₂ : GateCode) : Prop :=
  ∀ q ∈ gateQubits g₁, q ∉ gateQubits g₂

/-- Symmetry of `GatesDisjoint`. -/
theorem GatesDisjoint.symm {g₁ g₂ : GateCode} (h : GatesDisjoint g₁ g₂) :
    GatesDisjoint g₂ g₁ :=
  fun q hq₂ hq₁ => h q hq₁ hq₂

/-- A single time-step layer of well-formed gates acting on pairwise disjoint qubits (§2.1). -/
@[expose] def IsParallelLayer (N : ℕ) (L : List GateCode) : Prop :=
  (∀ g ∈ L, WellFormed N g) ∧ L.Pairwise GatesDisjoint

/-- A single time-step layer of well-formed classical reversible gates (`NOT`, `CNOT`, `Toffoli`)
acting on pairwise disjoint qubits. -/
@[expose] def IsClassicalLayer (N : ℕ) (L : List GateCode) : Prop :=
  IsClassical N L ∧ L.Pairwise GatesDisjoint

/-- Every classical parallel layer is a valid parallel layer. -/
theorem IsClassicalLayer.isParallelLayer {N : ℕ} {L : List GateCode} (h : IsClassicalLayer N L) :
    IsParallelLayer N L :=
  ⟨fun g hg => (h.1 g hg).2, h.2⟩

/-- A layered quantum circuit: a list of discrete time-step layers (§2.1). -/
abbrev LayeredCircuit := List (List GateCode)

/-- A layered circuit is valid on `N` qubits if every layer is a parallel layer. -/
@[expose] def IsValidLayered (N : ℕ) (C : LayeredCircuit) : Prop :=
  ∀ L ∈ C, IsParallelLayer N L

/-- A layered circuit is classical on `N` qubits if every layer is a classical parallel layer. -/
@[expose] def IsClassicalLayered (N : ℕ) (C : LayeredCircuit) : Prop :=
  ∀ L ∈ C, IsClassicalLayer N L

/-- Every classical layered circuit is a valid layered circuit. -/
theorem IsClassicalLayered.isValidLayered {N : ℕ} {C : LayeredCircuit}
    (h : IsClassicalLayered N C) : IsValidLayered N C :=
  fun L hL => (h L hL).isParallelLayer

/-- The depth (number of discrete time-steps) of a layered quantum circuit (§2.1). -/
@[expose] def layeredDepth (C : LayeredCircuit) : ℕ :=
  C.length

/-- The size (total number of elementary gates) of a layered quantum circuit (§2.1). -/
@[expose] def layeredSize (C : LayeredCircuit) : ℕ :=
  C.flatten.length

/-- The `Cslib.Quantum.Circuit` denoted by a layered quantum circuit on `N` qubits. -/
noncomputable def toQuantumCircuit (N : ℕ) (C : LayeredCircuit) : Circuit N :=
  Circuit.ofCodes N C.flatten

/-- The time-reversed layered circuit (reversing both layer order and intra-layer gate order),
used for clean uncomputation. -/
@[expose] def layeredRev (C : LayeredCircuit) : LayeredCircuit :=
  C.reverse.map List.reverse

@[simp] theorem layeredDepth_nil : layeredDepth [] = 0 := rfl

@[simp] theorem layeredDepth_cons (L : List GateCode) (C : LayeredCircuit) :
    layeredDepth (L :: C) = layeredDepth C + 1 := rfl

@[simp] theorem layeredDepth_append (C₁ C₂ : LayeredCircuit) :
    layeredDepth (C₁ ++ C₂) = layeredDepth C₁ + layeredDepth C₂ :=
  List.length_append

@[simp] theorem layeredDepth_rev (C : LayeredCircuit) :
    layeredDepth (layeredRev C) = layeredDepth C := by
  simp [layeredRev, layeredDepth]

/-- Flattening `layeredRev C` equals `C.flatten.reverse`. -/
theorem flatten_layeredRev (C : LayeredCircuit) : (layeredRev C).flatten = C.flatten.reverse := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    simp only [layeredRev, List.reverse_cons, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.reverse_append] at ih ⊢
    rw [ih]

/-- Every classical layered circuit flattens to a well-formed classical gate list. -/
theorem IsClassicalLayered.isClassical {N : ℕ} {C : LayeredCircuit} (h : IsClassicalLayered N C) :
    IsClassical N C.flatten := by
  intro g hg
  obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
  exact (h L hL).1 g hgL

/-- Empty layered circuit is classical. -/
theorem IsClassicalLayered.nil (N : ℕ) : IsClassicalLayered N [] :=
  fun _ h => absurd h List.not_mem_nil

/-- Prepending a classical layer preserves `IsClassicalLayered`. -/
theorem IsClassicalLayered.cons {N : ℕ} {L : List GateCode} {C : LayeredCircuit}
    (hL : IsClassicalLayer N L) (hC : IsClassicalLayered N C) :
    IsClassicalLayered N (L :: C) := by
  intro L' hL'
  rcases List.mem_cons.mp hL' with rfl | hL'
  · exact hL
  · exact hC L' hL'

/-- Sequential composition preserves `IsClassicalLayered`. -/
theorem IsClassicalLayered.append {N : ℕ} {C₁ C₂ : LayeredCircuit}
    (h₁ : IsClassicalLayered N C₁) (h₂ : IsClassicalLayered N C₂) :
    IsClassicalLayered N (C₁ ++ C₂) := by
  intro L hL
  rcases List.mem_append.mp hL with h | h
  · exact h₁ L h
  · exact h₂ L h

/-- Time-reversal preserves `IsClassicalLayered`. -/
theorem IsClassicalLayered.rev {N : ℕ} {C : LayeredCircuit} (h : IsClassicalLayered N C) :
    IsClassicalLayered N (layeredRev C) := by
  intro L hL
  obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
  have hmem := List.mem_reverse.mp hL₀
  have ⟨hcls, hpw⟩ := h L₀ hmem
  refine ⟨hcls.reverse, ?_⟩
  exact List.pairwise_reverse.mpr (hpw.imp fun hdisj => hdisj.symm)

/-- Uncomputing a classical layered circuit via `layeredRev C` restores the initial state. -/
theorem classicalRun_rev_flatten {N : ℕ} {C : LayeredCircuit} (h : IsClassicalLayered N C)
    (x : Fin N → Bool) :
    classicalRun (layeredRev C).flatten (classicalRun C.flatten x) = x := by
  rw [flatten_layeredRev, ← classicalUnrun_eq_classicalRun_reverse]
  exact classicalUnrun_classicalRun h.isClassical x

/-- Unitary evaluation of a classical layered circuit on a basis state `|x⟩`. -/
theorem eval_toQuantumCircuit_ket {N : ℕ} {C : LayeredCircuit} (h : IsClassicalLayered N C)
    (x : Fin N → Bool) :
    Circuit.eval (toQuantumCircuit N C) (ket x) = ket (classicalRun C.flatten x) :=
  Circuit.eval_ofCodes_ket h.isClassical x

/-- Two wire-disjoint classical gates commute on every basis state. -/
theorem classicalStep_comm {N : ℕ} {g₁ g₂ : GateCode} (h : GatesDisjoint g₁ g₂)
    (x : Fin N → Bool) :
    classicalStep g₁ (classicalStep g₂ x) = classicalStep g₂ (classicalStep g₁ x) := by
  have ht₁₂ : target g₁ ≠ target g₂ := fun heq =>
    h (target g₁) (List.mem_cons_self ..) (heq ▸ List.mem_cons_self ..)
  have ht₁c₂ : target g₁ ∉ controls g₂ := fun hm =>
    h (target g₁) (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm)
  have ht₂c₁ : target g₂ ∉ controls g₁ := fun hm =>
    h.symm (target g₂) (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm)
  refine funext_readBit fun q => ?_
  rw [readBit_classicalStep, readBit_classicalStep, readBit_classicalStep, readBit_classicalStep,
    all_readBit_classicalStep x _ ht₂c₁, all_readBit_classicalStep x _ ht₁c₂]
  by_cases hq₁ : q = target g₁
  · subst hq₁
    simp [ht₁₂]
  · by_cases hq₂ : q = target g₂
    · subst hq₂
      simp [Ne.symm ht₁₂]
    · simp [hq₁, hq₂]

/-- Wire-disjoint lists of classical gates commute under `classicalRun`. -/
theorem classicalRun_comm {N : ℕ} {gs hs : List GateCode}
    (h : ∀ g ∈ gs, ∀ g' ∈ hs, GatesDisjoint g g') (x : Fin N → Bool) :
    classicalRun gs (classicalRun hs x) = classicalRun hs (classicalRun gs x) := by
  have hstep : ∀ (g : GateCode) (ks : List GateCode), (∀ g' ∈ ks, GatesDisjoint g g') →
      ∀ y : Fin N → Bool,
        classicalStep g (classicalRun ks y) = classicalRun ks (classicalStep g y) := by
    intro g ks
    induction ks with
    | nil => intro _ _; rfl
    | cons g' ks ih' =>
      intro hks y
      rw [classicalRun_cons, classicalRun_cons,
        ih' (fun b hb => hks b (List.mem_cons_of_mem _ hb)),
        classicalStep_comm (hks g' (List.mem_cons_self ..))]
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons, hstep g hs (h g (List.mem_cons_self ..)),
      ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb)]

/-- In a classical parallel layer, no gate writes any qubit read by any gate in the layer. -/
theorem layer_no_write_read {N : ℕ} {L : List GateCode} (h : IsClassicalLayer N L) :
    ∀ g ∈ L, ∀ g' ∈ L, target g ∉ controls g' := by
  have aux : ∀ M : List GateCode, IsClassicalLayer N M →
      ∀ g ∈ M, ∀ g' ∈ M, target g ∉ controls g' := by
    intro M
    induction M with
    | nil => intro _ _ hg; simp at hg
    | cons a M ih =>
      intro hM g hg g' hg'
      have ha := hM.1 a (List.mem_cons_self ..)
      have hpw := List.pairwise_cons.mp hM.2
      have hM' : IsClassicalLayer N M :=
        ⟨fun b hb => hM.1 b (List.mem_cons_of_mem _ hb), hpw.2⟩
      rcases List.mem_cons.mp hg with hga | hgM <;>
        rcases List.mem_cons.mp hg' with hg'a | hg'M
      · subst hga; subst hg'a; exact target_notMem_of_wellFormed ha.1 ha.2
      · subst hga
        exact fun hm => hpw.1 g' hg'M (target g) (List.mem_cons_self ..)
          (List.mem_cons_of_mem _ hm)
      · subst hg'a
        exact fun hm => (hpw.1 g hgM).symm (target g) (List.mem_cons_self ..)
          (List.mem_cons_of_mem _ hm)
      · exact ih hM' g hgM g' hg'M
  exact aux L h

/-- In a classical parallel layer, all target qubits are distinct. -/
theorem layer_targets_nodup {N : ℕ} {L : List GateCode} (h : IsClassicalLayer N L) :
    (L.map target).Nodup := by
  have aux : ∀ M : List GateCode, M.Pairwise GatesDisjoint → (M.map target).Nodup := by
    intro M
    induction M with
    | nil => intro _; exact List.nodup_nil
    | cons a M ih =>
      intro hpw
      obtain ⟨ha, hM⟩ := List.pairwise_cons.mp hpw
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hM⟩
      intro hmem
      obtain ⟨b, hbM, htb⟩ := List.mem_map.mp hmem
      exact ha b hbM (target a) (List.mem_cons_self ..) (htb ▸ List.mem_cons_self ..)
  exact aux L h.2

/-- Every target qubit in a well-formed classical layer is `< N`. -/
theorem layer_target_lt {N : ℕ} {L : List GateCode} (h : IsClassicalLayer N L)
    {g : GateCode} (hg : g ∈ L) : target g < N := by
  obtain ⟨h1, h2⟩ := h.1 g hg
  obtain ⟨b, t, cs⟩ := g
  subst h1
  exact h2.2.2 t (List.mem_cons_self ..)

/-- Semantic action of a classical parallel layer on the target of any gate `g ∈ L`. -/
theorem readBit_classicalRun_layer_of_mem {N : ℕ} {L : List GateCode} (h : IsClassicalLayer N L)
    (x : Fin N → Bool) {g : GateCode} (hg : g ∈ L) :
    readBit (classicalRun L x) (target g) =
      (readBit x (target g) ^^ (controls g).all (readBit x)) :=
  readBit_classicalRun_of_mem (fun _ hmem => layer_target_lt h hmem) (layer_targets_nodup h)
    (layer_no_write_read h) x hg

/-- Parallel zip composition of two layered circuits (executed simultaneously on disjoint wires). -/
@[expose] def parLayers : LayeredCircuit → LayeredCircuit → LayeredCircuit
  | [], C₂ => C₂
  | C₁, [] => C₁
  | L₁ :: C₁, L₂ :: C₂ => (L₁ ++ L₂) :: parLayers C₁ C₂

/-- Depth of `parLayers C₁ C₂` is `max (layeredDepth C₁) (layeredDepth C₂)`. -/
theorem layeredDepth_parLayers (C₁ C₂ : LayeredCircuit) :
    layeredDepth (parLayers C₁ C₂) = max (layeredDepth C₁) (layeredDepth C₂) := by
  induction C₁ generalizing C₂ with
  | nil => simp [parLayers, layeredDepth]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [parLayers, layeredDepth]
    | cons L₂ C₂ =>
      simp only [parLayers, layeredDepth_cons, ih C₂]
      omega

/-- Membership in `(parLayers C₁ C₂).flatten`. -/
theorem mem_parLayers_flatten_iff (C₁ C₂ : LayeredCircuit) (g : GateCode) :
    g ∈ (parLayers C₁ C₂).flatten ↔ g ∈ C₁.flatten ∨ g ∈ C₂.flatten := by
  induction C₁ generalizing C₂ with
  | nil => simp [parLayers]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [parLayers]
    | cons L₂ C₂ =>
      simp only [parLayers, List.flatten_cons, List.mem_append, ih C₂]
      tauto

/-- Wire-disjoint classical layered circuits compose in parallel via `parLayers`. -/
theorem isClassicalLayered_parLayers {N : ℕ} {C₁ C₂ : LayeredCircuit}
    (h₁ : IsClassicalLayered N C₁) (h₂ : IsClassicalLayered N C₂)
    (hdisj : ∀ g₁ ∈ C₁.flatten, ∀ g₂ ∈ C₂.flatten, GatesDisjoint g₁ g₂) :
    IsClassicalLayered N (parLayers C₁ C₂) := by
  induction C₁ generalizing C₂ with
  | nil => exact h₂
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => exact h₁
    | cons L₂ C₂ =>
      refine IsClassicalLayered.cons ?_ ?_
      · have hL₁ := h₁ L₁ (List.mem_cons_self ..)
        have hL₂ := h₂ L₂ (List.mem_cons_self ..)
        refine ⟨IsClassical.append.mpr ⟨hL₁.1, hL₂.1⟩, ?_⟩
        rw [List.pairwise_append]
        exact ⟨hL₁.2, hL₂.2, fun g₁ hg₁ g₂ hg₂ =>
          hdisj g₁ (List.mem_flatten.mpr ⟨L₁, List.mem_cons_self .., hg₁⟩)
            g₂ (List.mem_flatten.mpr ⟨L₂, List.mem_cons_self .., hg₂⟩)⟩
      · exact ih (fun L hL => h₁ L (List.mem_cons_of_mem _ hL))
          (fun L hL => h₂ L (List.mem_cons_of_mem _ hL))
          (fun g₁ hg₁ g₂ hg₂ =>
            hdisj g₁ (List.mem_append_right _ hg₁) g₂ (List.mem_append_right _ hg₂))

/-- Executing two wire-disjoint layered circuits in parallel produces the same basis state as
executing them sequentially. -/
theorem classicalRun_parLayers {N : ℕ} {C₁ C₂ : LayeredCircuit}
    (hdisj : ∀ g₁ ∈ C₁.flatten, ∀ g₂ ∈ C₂.flatten, GatesDisjoint g₁ g₂) (x : Fin N → Bool) :
    classicalRun (parLayers C₁ C₂).flatten x =
      classicalRun C₂.flatten (classicalRun C₁.flatten x) := by
  induction C₁ generalizing C₂ x with
  | nil => simp [parLayers]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [parLayers]
    | cons L₂ C₂ =>
      simp only [parLayers, List.flatten_cons, classicalRun_append]
      rw [ih (fun g₁ hg₁ g₂ hg₂ =>
        hdisj g₁ (List.mem_append_right _ hg₁) g₂ (List.mem_append_right _ hg₂))]
      have hcomm : classicalRun C₁.flatten (classicalRun L₂ (classicalRun L₁ x)) =
          classicalRun L₂ (classicalRun C₁.flatten (classicalRun L₁ x)) :=
        classicalRun_comm (fun g₁ hg₁ g₂ hg₂ =>
          hdisj g₁ (List.mem_append_right _ hg₁) g₂ (List.mem_append_left _ hg₂)) _
      rw [hcomm]

/-- Parallel composition of a list of wire-disjoint layered circuits. -/
@[expose] def parMany : List LayeredCircuit → LayeredCircuit
  | [] => []
  | C :: Cs => parLayers C (parMany Cs)

/-- Depth bound for `parMany`. -/
theorem layeredDepth_parMany_le (Cs : List LayeredCircuit) (d : ℕ)
    (h : ∀ C ∈ Cs, layeredDepth C ≤ d) : layeredDepth (parMany Cs) ≤ d := by
  induction Cs with
  | nil => simp [parMany]
  | cons C Cs ih =>
    simp only [parMany, layeredDepth_parLayers]
    exact max_le (h C (List.mem_cons_self ..)) (ih fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

/-- Membership in `(parMany Cs).flatten`. -/
theorem mem_parMany_flatten_iff (Cs : List LayeredCircuit) (g : GateCode) :
    g ∈ (parMany Cs).flatten ↔ ∃ C ∈ Cs, g ∈ C.flatten := by
  induction Cs with
  | nil => simp [parMany]
  | cons C Cs ih =>
    simp only [parMany, mem_parLayers_flatten_iff, ih]
    constructor
    · rintro (h | ⟨C', hC', hg⟩)
      · exact ⟨C, List.mem_cons_self .., h⟩
      · exact ⟨C', List.mem_cons_of_mem _ hC', hg⟩
    · rintro ⟨C', hC', hg⟩
      rcases List.mem_cons.mp hC' with rfl | hmem
      · exact Or.inl hg
      · exact Or.inr ⟨C', hmem, hg⟩

/-- Pairwise wire-disjoint classical layered circuits compose in parallel via `parMany`. -/
theorem isClassicalLayered_parMany {N : ℕ} {Cs : List LayeredCircuit}
    (hcls : ∀ C ∈ Cs, IsClassicalLayered N C)
    (hdisj : Cs.Pairwise fun C₁ C₂ => ∀ g₁ ∈ C₁.flatten, ∀ g₂ ∈ C₂.flatten, GatesDisjoint g₁ g₂) :
    IsClassicalLayered N (parMany Cs) := by
  induction Cs with
  | nil => exact IsClassicalLayered.nil N
  | cons C Cs ih =>
    obtain ⟨hC, hCs⟩ := List.pairwise_cons.mp hdisj
    refine isClassicalLayered_parLayers (hcls C (List.mem_cons_self ..))
      (ih (fun C' hC' => hcls C' (List.mem_cons_of_mem _ hC')) hCs) ?_
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨C', hC', hg₂'⟩ := (mem_parMany_flatten_iff Cs g₂).mp hg₂
    exact hC C' hC' g₁ hg₁ g₂ hg₂'

/-- Semantics of `parMany` on pairwise wire-disjoint classical layered circuits. -/
theorem classicalRun_parMany {N : ℕ} {Cs : List LayeredCircuit}
    (hdisj : Cs.Pairwise fun C₁ C₂ => ∀ g₁ ∈ C₁.flatten, ∀ g₂ ∈ C₂.flatten, GatesDisjoint g₁ g₂)
    (x : Fin N → Bool) :
    classicalRun (parMany Cs).flatten x =
      Cs.foldl (fun y C => classicalRun C.flatten y) x := by
  induction Cs generalizing x with
  | nil => simp [parMany]
  | cons C Cs ih =>
    obtain ⟨hC, hCs⟩ := List.pairwise_cons.mp hdisj
    simp only [parMany, List.foldl_cons]
    rw [classicalRun_parLayers (fun g₁ hg₁ g₂ hg₂ => by
      obtain ⟨C', hC', hg₂'⟩ := (mem_parMany_flatten_iff Cs g₂).mp hg₂
      exact hC C' hC' g₁ hg₁ g₂ hg₂'), ih hCs]

/-! ### Intrinsic ASAP DAG depth -/

/-- Wire availability times after scheduling a flat list of gates greedily (ASAP). -/
def asapTimes : List GateCode → (ℕ → ℕ) → (ℕ → ℕ)
  | [], avail => avail
  | g :: gs, avail =>
    let t := 1 + (gateQubits g).foldl (fun acc q => max acc (avail q)) 0
    asapTimes gs (fun q => if q ∈ gateQubits g then t else avail q)

/-- The intrinsic greedy ASAP DAG depth of a flat list of gate codes. -/
def asapDepth (gs : List GateCode) : ℕ :=
  (gs.flatMap gateQubits).foldl (fun acc q => max acc (asapTimes gs (fun _ => 0) q)) 0

private theorem foldl_max_le {α : Type*} (l : List α) (f : α → ℕ) (init B : ℕ)
    (hinit : init ≤ B) (hf : ∀ a ∈ l, f a ≤ B) :
    l.foldl (fun acc a => max acc (f a)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f a)) (max_le hinit (hf a (List.mem_cons_self ..)))
      (fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem asapTimes_append (gs hs : List GateCode) (avail : ℕ → ℕ) :
    asapTimes (gs ++ hs) avail = asapTimes hs (asapTimes gs avail) := by
  induction gs generalizing avail with
  | nil => rfl
  | cons g gs ih => exact ih _

private theorem asapTimes_layer_aux (M : List GateCode) (hpw : M.Pairwise GatesDisjoint)
    (avail : ℕ → ℕ) (d : ℕ)
    (hbd : ∀ g ∈ M, ∀ q ∈ gateQubits g, avail q ≤ d) (hle : ∀ q, avail q ≤ d + 1) :
    ∀ q, asapTimes M avail q ≤ d + 1 := by
  induction M generalizing avail with
  | nil => exact hle
  | cons g M ih =>
    obtain ⟨hgM, hpwM⟩ := List.pairwise_cons.mp hpw
    let t := 1 + (gateQubits g).foldl (fun acc q => max acc (avail q)) 0
    have ht : t ≤ d + 1 := by
      have hfold := foldl_max_le (gateQubits g) avail 0 d (Nat.zero_le d)
        (fun q hq => hbd g (List.mem_cons_self ..) q hq)
      omega
    refine ih hpwM (fun q => if q ∈ gateQubits g then t else avail q) ?_ ?_
    · intro g' hg' q hq
      have hnotin : q ∉ gateQubits g := fun hqg => hgM g' hg' q hqg hq
      simp only [hnotin, ↓reduceIte]
      exact hbd g' (List.mem_cons_of_mem _ hg') q hq
    · intro q
      split_ifs
      · exact ht
      · exact hle q

/-- **Intrinsic DAG depth soundness**: for every valid layered circuit `C`, the greedy ASAP DAG
depth of `C.flatten` is at most `layeredDepth C`. -/
theorem asapDepth_flatten_le_depth {N : ℕ} {C : LayeredCircuit} (h : IsValidLayered N C) :
    asapDepth C.flatten ≤ layeredDepth C := by
  have htimes : ∀ (C' : LayeredCircuit) (avail : ℕ → ℕ) (d : ℕ),
      IsValidLayered N C' → (∀ q, avail q ≤ d) →
      ∀ q, asapTimes C'.flatten avail q ≤ d + layeredDepth C' := by
    intro C'
    induction C' with
    | nil => intro avail d _ havail q; simpa [asapTimes, layeredDepth] using havail q
    | cons L C' ih =>
      intro avail d hvalid havail q
      rw [List.flatten_cons, asapTimes_append]
      have hL := asapTimes_layer_aux L (hvalid L (List.mem_cons_self ..)).2 avail d
        (fun _ _ p _ => havail p) (fun p => Nat.le_succ_of_le (havail p))
      have hres := ih (asapTimes L avail) (d + 1)
        (fun L' hL' => hvalid L' (List.mem_cons_of_mem _ hL')) hL q
      rw [layeredDepth_cons]
      omega
  unfold asapDepth
  refine foldl_max_le _ _ 0 (layeredDepth C) (Nat.zero_le _) fun q _ => ?_
  simpa using htimes C (fun _ => 0) 0 h (fun _ => Nat.le_refl 0) q

end LayeredModel

section ElementaryGates

/-- **Pauli-Z identity (§2.2, `main.tex:182`)**: `Z = H X H` on `Cslib.Quantum.Gate 1`. -/
theorem pauliZ_eq_hadamard_not_hadamard :
    Gate.pauliZ = Gate.hadamard * Gate.not * Gate.hadamard := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.pauliZ_apply, Gate.hadamard_apply]
  have hnot (a b : Fin 1 → Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        if a 0 = !b 0 then 1 else 0 := by
    have h := Gate.ofPerm_apply (k := 1)
      (Function.Involutive.toPerm (fun z _ => !z 0) fun z => by funext i; fin_cases i; simp) a b
    change ((Gate.ofPerm _ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b = _
    rw [h]
    refine if_congr ⟨fun heq => congrFun heq 0, fun heq => funext fun i => ?_⟩ rfl rfl
    fin_cases i; exact heq
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsum_fin1 (f : (Fin 1 → Bool) → ℂ) :
      ∑ z : Fin 1 → Bool, f z = f (fun _ => false) + f (fun _ => true) := by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b => f (fun _ => b)) f (fun _ => rfl), Fintype.sum_bool,
      add_comm]
  simp only [hsum_fin1, hnot]
  rcases hy0 : y 0 <;> rcases hx0 : x 0
  · simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one, mul_zero,
      add_zero, zero_add]
    rw [hsqrt]; norm_num
  · simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one, mul_zero,
      add_zero, zero_add, neg_mul, mul_neg]
    ring
  · simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one, mul_zero,
      add_zero, zero_add, neg_mul]
    ring
  · simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one, mul_zero,
      add_zero, zero_add, neg_mul, mul_neg]
    rw [hsqrt]; norm_num

/-- Depth-3 Swap layered circuit on wires `a` and `b` using 3 CNOT gates (§2.2, `main.tex:204`). -/
@[expose] def swapCircuit (a b : ℕ) : LayeredCircuit :=
  [[(false, a, [b])], [(false, b, [a])], [(false, a, [b])]]

@[simp] theorem layeredDepth_swapCircuit (a b : ℕ) : layeredDepth (swapCircuit a b) = 3 := rfl

/-- `swapCircuit a b` is a valid classical layered circuit on distinct wires `< N`. -/
theorem swapCircuit_isClassicalLayered {N a b : ℕ} (hne : a ≠ b) (ha : a < N) (hb : b < N) :
    IsClassicalLayered N (swapCircuit a b) := by
  intro L hL
  simp only [swapCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl <;>
    refine ⟨?_, List.pairwise_singleton _ _⟩ <;>
    intro g hg <;> obtain rfl := List.mem_singleton.mp hg <;>
    exact ⟨rfl, by simp [WellFormed, hne, hne.symm, ha, hb]⟩

/-- Flattening `swapCircuit a b` equals `Cslib.Quantum.GateCode.swapWireCodes a b`. -/
theorem swapCircuit_flatten (a b : ℕ) : (swapCircuit a b).flatten = swapWireCodes a b := rfl

/-- Every gate in `swapCircuit a b` acts exclusively on wires `a` and `b`. -/
theorem swapCircuit_qubits_subset (a b : ℕ) :
    ∀ g ∈ (swapCircuit a b).flatten, ∀ q ∈ gateQubits g, q = a ∨ q = b := by
  intro g hg q hq
  simp only [swapCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    (simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq;
      rcases hq with rfl | rfl <;> simp)

/-- After `swapCircuit a b`, wire `b` carries the previous value of wire `a`. -/
theorem readBit_classicalRun_swapCircuit_snd {N a b : ℕ} (hab : a ≠ b) (ha : a < N) (hb : b < N)
    (x : Fin N → Bool) :
    readBit (classicalRun (swapCircuit a b).flatten x) b = readBit x a := by
  simp only [swapCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.singleton_append, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true,
    hab.symm, decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.xor_false]
  cases readBit x a <;> cases readBit x b <;> rfl

/-- Depth-3 Fredkin (controlled-Swap) layered circuit swapping `a` and `b` when control `c = 1`,
using `CNOT(a → b); Toffoli(c, b → a); CNOT(a → b)` (§2.2, `main.tex:204`). -/
@[expose] def fredkinCircuit (c a b : ℕ) : LayeredCircuit :=
  [[(false, b, [a])], [(false, a, [c, b])], [(false, b, [a])]]

@[simp] theorem layeredDepth_fredkinCircuit (c a b : ℕ) :
    layeredDepth (fredkinCircuit c a b) = 3 := rfl

/-- `fredkinCircuit c a b` is a valid classical layered circuit on three distinct wires `< N`. -/
theorem fredkinCircuit_isClassicalLayered {N c a b : ℕ} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hc : c < N) (ha : a < N) (hb : b < N) :
    IsClassicalLayered N (fredkinCircuit c a b) := by
  intro L hL
  simp only [fredkinCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · refine ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [WellFormed, hab.symm, ha, hb]⟩
  · refine ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [WellFormed, hca.symm, hcb, hab, hc, ha, hb]⟩
  · refine ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [WellFormed, hab.symm, ha, hb]⟩

/-- Semantics of `fredkinCircuit c a b`: swaps `a` and `b` iff `c = true`, leaving `c` and every
other wire unchanged. -/
theorem readBit_classicalRun_fredkinCircuit {N c a b : ℕ} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (ha : a < N) (hb : b < N) (x : Fin N → Bool) (q : ℕ) :
    readBit (classicalRun (fredkinCircuit c a b).flatten x) q =
      if q = a then (if readBit x c then readBit x b else readBit x a)
      else if q = b then (if readBit x c then readBit x a else readBit x b)
      else readBit x q := by
  simp only [fredkinCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.singleton_append, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true]
  by_cases hqa : q = a
  · rw [ite_eq_left hqa]
    subst hqa
    simp only [hcb, hab, decide_true, decide_false, Bool.false_and, Bool.true_and,
      Bool.xor_false]
    cases readBit x c <;> cases readBit x q <;> cases readBit x b <;> rfl
  · rw [ite_eq_right hqa]
    by_cases hqb : q = b
    · rw [ite_eq_left hqb]
      subst hqb
      simp only [hcb, hab, hab.symm, decide_true, decide_false, Bool.false_and,
        Bool.true_and, Bool.xor_false]
      cases readBit x c <;> cases readBit x a <;> cases readBit x q <;> rfl
    · rw [ite_eq_right hqb]
      simp [hqa, hqb]

/-- Every gate in `fredkinCircuit c a b` touches only `{c, a, b}` and targets `a` or `b`. -/
theorem fredkinCircuit_qubits_subset (c a b : ℕ) :
    ∀ g ∈ (fredkinCircuit c a b).flatten,
      (∀ q ∈ gateQubits g, q = c ∨ q = a ∨ q = b) ∧ (target g = a ∨ target g = b) := by
  intro g hg
  simp only [fredkinCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨fun q hq => by
      simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp, Or.inr rfl⟩
  · exact ⟨fun q hq => by
      simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp, Or.inl rfl⟩
  · exact ⟨fun q hq => by
      simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp, Or.inr rfl⟩

end ElementaryGates

section FanoutTree

/-- Recursive doubling binary-tree fanout layers: `active` holds wires already carrying the source
bit, and `pending` holds target wires initialized to `false`. -/
def fanoutAux : ℕ → List ℕ → List ℕ → LayeredCircuit
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, active, pending =>
    let k := min active.length pending.length
    let layer := (active.zip pending).map fun p => (false, p.2, [p.1])
    layer :: fanoutAux fuel (active ++ pending.take k) (pending.drop k)

/-- **Zero-ancilla divide-and-conquer Fanout circuit (§2.2, `main.tex:193`)**: copies qubit `src`
onto every wire in `targets` (initialized to `false`) in depth `≤ Nat.clog 2 (targets.length + 1)`.
-/
def fanoutCircuit (src : ℕ) (targets : List ℕ) : LayeredCircuit :=
  fanoutAux (Nat.clog 2 (targets.length + 1)) [src] targets

private theorem fanoutAux_depth_le (fuel : ℕ) (active pending : List ℕ) :
    layeredDepth (fanoutAux fuel active pending) ≤ fuel := by
  induction fuel generalizing active pending with
  | zero => simp [fanoutAux]
  | succ fuel ih =>
    cases pending with
    | nil => simp [fanoutAux]
    | cons t ts =>
      simp only [fanoutAux, layeredDepth_cons]
      exact Nat.succ_le_succ (ih _ _)

/-- **Fanout depth bound**:
`layeredDepth (fanoutCircuit src targets) ≤ Nat.clog 2 (targets.length + 1)`. -/
theorem fanoutCircuit_depth_le (src : ℕ) (targets : List ℕ) :
    layeredDepth (fanoutCircuit src targets) ≤ Nat.clog 2 (targets.length + 1) :=
  fanoutAux_depth_le _ _ _

private theorem mem_zip_left_right {α β : Type*} {l₁ : List α} {l₂ : List β} {p : α × β}
    (h : p ∈ l₁.zip l₂) : p.1 ∈ l₁ ∧ p.2 ∈ l₂ :=
  ⟨(List.of_mem_zip h).1, (List.of_mem_zip h).2⟩

private theorem fanoutLayer_isClassicalLayer {N : ℕ} {active pending : List ℕ}
    (hnd : (active ++ pending).Nodup) (hlt : ∀ q ∈ active ++ pending, q < N) :
    IsClassicalLayer N ((active.zip pending).map fun p => (false, p.2, [p.1])) := by
  have hdisj : ∀ a ∈ active, ∀ b ∈ pending, a ≠ b := by
    intro a ha b hb heq
    subst heq
    exact (List.nodup_append.mp hnd).2.2 a ha a hb rfl
  have hndA : active.Nodup := (List.nodup_append.mp hnd).1
  have hndP : pending.Nodup := (List.nodup_append.mp hnd).2.1
  constructor
  · intro g hg
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hg
    obtain ⟨ha, hb⟩ := mem_zip_left_right hab
    have hne : b ≠ a := Ne.symm (hdisj a ha b hb)
    exact ⟨rfl, by
      simp [WellFormed, hne, hlt a (List.mem_append_left _ ha),
        hlt b (List.mem_append_right _ hb)]⟩
  · have haux : ∀ (as bs : List ℕ), as.Nodup → bs.Nodup → (∀ a ∈ as, ∀ b ∈ bs, a ≠ b) →
        ((as.zip bs).map fun p => (false, p.2, [p.1])).Pairwise GatesDisjoint := by
      intro as
      induction as with
      | nil => intro bs _ _ _; simp
      | cons a as ih =>
        intro bs hna hnb hdj
        cases bs with
        | nil => simp
        | cons b bs =>
          obtain ⟨ha, hna'⟩ := List.nodup_cons.mp hna
          obtain ⟨hb, hnb'⟩ := List.nodup_cons.mp hnb
          simp only [List.zip_cons_cons, List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih bs hna' hnb' fun x hx y hy =>
            hdj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
          intro g hg
          obtain ⟨⟨a', b'⟩, hab', rfl⟩ := List.mem_map.mp hg
          obtain ⟨ha', hb'⟩ := mem_zip_left_right hab'
          intro q hq hq'
          simp only [gateQubits, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
          rcases hq with hq | hq <;> rcases hq' with h1 | h1
          · exact hb ((hq.symm.trans h1) ▸ hb')
          · exact hdj a' (List.mem_cons_of_mem _ ha') b (List.mem_cons_self ..)
              (h1.symm.trans hq)
          · exact hdj a (List.mem_cons_self ..) b' (List.mem_cons_of_mem _ hb')
              (hq.symm.trans h1)
          · exact ha ((hq.symm.trans h1) ▸ ha')
    exact haux active pending hndA hndP hdisj

private theorem fanoutAux_isClassicalLayered {N : ℕ} (fuel : ℕ) (active pending : List ℕ)
    (hnd : (active ++ pending).Nodup) (hlt : ∀ q ∈ active ++ pending, q < N) :
    IsClassicalLayered N (fanoutAux fuel active pending) := by
  induction fuel generalizing active pending with
  | zero => exact IsClassicalLayered.nil N
  | succ fuel ih =>
    cases pending with
    | nil => exact IsClassicalLayered.nil N
    | cons t ts =>
      simp only [fanoutAux]
      refine IsClassicalLayered.cons (fanoutLayer_isClassicalLayer hnd hlt) ?_
      have heq : (active ++ (t :: ts).take (min active.length (t :: ts).length)) ++
          (t :: ts).drop (min active.length (t :: ts).length) = active ++ (t :: ts) := by
        rw [List.append_assoc, List.take_append_drop]
      exact ih _ _ (heq ▸ hnd) (heq ▸ hlt)

private theorem fanoutAux_qubits_subset (fuel : ℕ) (active pending : List ℕ) :
    ∀ g ∈ (fanoutAux fuel active pending).flatten,
      (∀ q ∈ gateQubits g, q ∈ active ++ pending) ∧ target g ∈ pending := by
  induction fuel generalizing active pending with
  | zero => intro g hg; simp [fanoutAux] at hg
  | succ fuel ih =>
    cases pending with
    | nil => intro g hg; simp [fanoutAux] at hg
    | cons t ts =>
      intro g hg
      simp only [fanoutAux, List.flatten_cons, List.mem_append] at hg
      rcases hg with hgL | hgR
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hgL
        obtain ⟨ha, hb⟩ := mem_zip_left_right hab
        refine ⟨fun q hq => ?_, hb⟩
        simp only [gateQubits, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact List.mem_append_right _ hb
        · exact List.mem_append_left _ ha
      · obtain ⟨h1, h2⟩ := ih _ _ g hgR
        have heq : (active ++ (t :: ts).take (min active.length (t :: ts).length)) ++
            (t :: ts).drop (min active.length (t :: ts).length) = active ++ (t :: ts) := by
          rw [List.append_assoc, List.take_append_drop]
        rw [heq] at h1
        exact ⟨h1, List.mem_of_mem_drop h2⟩

private theorem mem_zip_snd_of_mem_take {α β : Type*} {l₁ : List α} {l₂ : List β} {b : β}
    (hb : b ∈ l₂.take (min l₁.length l₂.length)) : ∃ a, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [List.length_take] at hi
  have hi₁ : i < l₁.length := by omega
  have hi₂ : i < l₂.length := by omega
  have htake : (l₂.take (min l₁.length l₂.length))[i] = l₂[i] := List.getElem_take
  rw [htake]
  refine ⟨l₁[i], List.mem_iff_getElem.mpr ⟨i, by simp [hi₁, hi₂], by simp⟩⟩

private theorem fanoutAux_run {N : ℕ} (fuel : ℕ) (active pending : List ℕ) (val : Bool)
    (hnd : (active ++ pending).Nodup) (hlt : ∀ q ∈ active ++ pending, q < N)
    (hsize : active.length + pending.length ≤ active.length * 2 ^ fuel)
    (x : Fin N → Bool) (hact : ∀ q ∈ active, readBit x q = val)
    (hpend : ∀ q ∈ pending, readBit x q = false) :
    ∀ q, readBit (classicalRun (fanoutAux fuel active pending).flatten x) q =
      if q ∈ pending then val else readBit x q := by
  induction fuel generalizing active pending x with
  | zero =>
    have hp : pending = [] := by
      simp only [Nat.pow_zero, Nat.mul_one] at hsize
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hp
    intro q; simp [fanoutAux]
  | succ fuel ih =>
    cases pending with
    | nil => intro q; simp [fanoutAux]
    | cons t ts =>
      set pend := t :: ts
      let k := min active.length pend.length
      let layer := (active.zip pend).map fun p => (false, p.2, [p.1])
      have hL : IsClassicalLayer N layer := fanoutLayer_isClassicalLayer hnd hlt
      let x₁ := classicalRun layer x
      have hx₁ : ∀ q, readBit x₁ q = if q ∈ pend.take k then val else readBit x q := by
        intro q
        by_cases hq : q ∈ pend.take k
        · obtain ⟨a, ha⟩ := mem_zip_snd_of_mem_take hq
          have hgmem : (false, q, [a]) ∈ layer := List.mem_map.mpr ⟨(a, q), ha, rfl⟩
          have hbit := readBit_classicalRun_layer_of_mem hL x hgmem
          have ha_mem : a ∈ active := (mem_zip_left_right ha).1
          have hq_mem : q ∈ pend := (mem_zip_left_right ha).2
          simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            hpend q hq_mem, hact a ha_mem, Bool.false_xor] at hbit
          simpa [x₁, hq] using hbit
        · rw [ite_eq_right hq]
          refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hg
          intro heq
          dsimp only [target_mk] at heq
          subst heq
          obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hab
          simp only [List.length_zip] at hi
          have hbi : pend[i]'(by omega) = b := by
            have := congrArg Prod.snd hi_eq
            simpa [List.getElem_zip] using this
          have hmem : b ∈ pend.take k := by
            rw [← hbi]
            exact List.mem_iff_getElem.mpr ⟨i, by simp [k]; omega, by simp⟩
          exact hq hmem
      have hheq : (active ++ pend.take k) ++ pend.drop k = active ++ pend := by
        rw [List.append_assoc, List.take_append_drop]
      have hnd' : ((active ++ pend.take k) ++ pend.drop k).Nodup := hheq ▸ hnd
      have hlt' : ∀ q ∈ (active ++ pend.take k) ++ pend.drop k, q < N := hheq ▸ hlt
      have hsize' : (active ++ pend.take k).length + (pend.drop k).length ≤
          (active ++ pend.take k).length * 2 ^ fuel := by
        have hlen1 : (active ++ pend.take k).length = active.length + k := by
          simp [List.length_take, k]
        have hlen2 : (pend.drop k).length = pend.length - k := List.length_drop
        rw [hlen1, hlen2]
        by_cases hle : active.length ≤ pend.length
        · have hk : k = active.length := Nat.min_eq_left hle
          rw [hk]
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow] at hsize
          have hmul : (active.length + active.length) * 2 ^ fuel =
              active.length * (2 * 2 ^ fuel) := by ring
          omega
        · have hk : k = pend.length := Nat.min_eq_right (Nat.le_of_not_ge hle)
          rw [hk, Nat.sub_self, Nat.add_zero]
          have hpos : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
          exact Nat.le_mul_of_pos_right _ hpos
      have hact' : ∀ q ∈ active ++ pend.take k, readBit x₁ q = val := by
        intro q hq
        rw [hx₁]
        rcases List.mem_append.mp hq with hqa | hqp
        · split_ifs
          · rfl
          · exact hact q hqa
        · simp [hqp]
      have hpend' : ∀ q ∈ pend.drop k, readBit x₁ q = false := by
        intro q hq
        rw [hx₁]
        have hnotin : q ∉ pend.take k := by
          intro hmt
          have htake_drop : (pend.take k ++ pend.drop k).Nodup := by
            rw [List.take_append_drop]; exact (List.nodup_append.mp hnd).2.1
          exact (List.nodup_append.mp htake_drop).2.2 q hmt q hq rfl
        rw [ite_eq_right hnotin]
        exact hpend q (List.mem_of_mem_drop hq)
      intro q
      change readBit (classicalRun (layer :: fanoutAux fuel (active ++ pend.take k)
        (pend.drop k)).flatten x) q = if q ∈ pend then val else readBit x q
      rw [List.flatten_cons, classicalRun_append]
      change readBit (classicalRun (fanoutAux fuel (active ++ pend.take k) (pend.drop k)).flatten
        x₁) q = if q ∈ pend then val else readBit x q
      rw [ih (active ++ pend.take k) (pend.drop k) hnd' hlt' hsize' x₁ hact' hpend' q, hx₁]
      by_cases hqd : q ∈ pend.drop k
      · have hqp : q ∈ pend := List.mem_of_mem_drop hqd
        rw [ite_eq_left hqd, ite_eq_left hqp]
      · rw [ite_eq_right hqd]
        by_cases hqt : q ∈ pend.take k
        · have hqp : q ∈ pend := List.mem_of_mem_take hqt
          rw [ite_eq_left hqt, ite_eq_left hqp]
        · have hqp : q ∉ pend := by
            intro hm
            have : q ∈ pend.take k ++ pend.drop k := by rwa [List.take_append_drop]
            rcases List.mem_append.mp this with h | h
            · exact hqt h
            · exact hqd h
          rw [ite_eq_right hqt, ite_eq_right hqp]

/-- `fanoutCircuit src targets` is a valid classical layered circuit on `N` qubits. -/
theorem fanoutCircuit_isClassicalLayered {N : ℕ} {src : ℕ} {targets : List ℕ}
    (hnd : (src :: targets).Nodup) (hlt : ∀ q ∈ src :: targets, q < N) :
    IsClassicalLayered N (fanoutCircuit src targets) :=
  fanoutAux_isClassicalLayered _ [src] targets hnd hlt

/-- Every gate in `fanoutCircuit src targets` touches only qubits in `src :: targets` and writes
only wires in `targets`. -/
theorem fanoutCircuit_qubits_subset (src : ℕ) (targets : List ℕ) :
    ∀ g ∈ (fanoutCircuit src targets).flatten,
      (∀ q ∈ gateQubits g, q ∈ src :: targets) ∧ target g ∈ targets :=
  fanoutAux_qubits_subset _ [src] targets

/-- **Correctness of `fanoutCircuit` (§2.2)**: when `targets` start at `false`, `fanoutCircuit`
copies `readBit x src` into every wire in `targets` and leaves every other wire unchanged. -/
theorem readBit_classicalRun_fanoutCircuit {N : ℕ} {src : ℕ} {targets : List ℕ}
    (hnd : (src :: targets).Nodup) (hlt : ∀ q ∈ src :: targets, q < N)
    (x : Fin N → Bool) (htgts : ∀ q ∈ targets, readBit x q = false) (q : ℕ) :
    readBit (classicalRun (fanoutCircuit src targets).flatten x) q =
      if q ∈ targets then readBit x src else readBit x q := by
  have hsize : [src].length + targets.length ≤
      [src].length * 2 ^ Nat.clog 2 (targets.length + 1) := by
    simp only [List.length_singleton, one_mul]
    have := Nat.le_pow_clog (by decide : 1 < 2) (targets.length + 1)
    omega
  exact fanoutAux_run _ [src] targets (readBit x src) hnd hlt hsize x
    (fun q hq => by obtain rfl := List.mem_singleton.mp hq; rfl) htgts q

end FanoutTree

section MCNOTTree

/-- One parallel layer of Toffoli gates pairing consecutive wires `(a, b)` of `cur` into ancillas
from `ancs`. -/
def pairLayer : List ℕ → List ℕ → List GateCode
  | a :: b :: rest, anc :: ancs => (false, anc, [a, b]) :: pairLayer rest ancs
  | _, _ => []

/-- The reduced list of wires after one layer of `pairLayer`: each paired `(a, b)` is replaced by
its ancilla, and an unpaired trailing wire is carried forward unchanged. -/
def pairNext : List ℕ → List ℕ → List ℕ
  | _ :: _ :: rest, anc :: ancs => anc :: pairNext rest ancs
  | [a], _ => [a]
  | _, _ => []

/-- Recursive balanced binary AND-tree computing the conjunction of `cur` onto a single wire using
clean ancillas from `ancs`. -/
def andTreeAux : ℕ → List ℕ → List ℕ → LayeredCircuit × ℕ
  | 0, cur, _ => ([], cur.headD 0)
  | _ + 1, [], _ => ([], 0)
  | _ + 1, [w], _ => ([], w)
  | fuel + 1, cur, ancs =>
    let k := cur.length / 2
    let layer := pairLayer cur ancs
    let nextCur := pairNext cur ancs
    let res := andTreeAux fuel nextCur (ancs.drop k)
    (layer :: res.1, res.2)

/-- **Balanced binary-tree M-CNOT circuit (§2.2, `main.tex:199`)**: flips `tgt` iff every wire in
`ctrls` is `true`, using `ctrls.length - 1` clean ancillas from `ancs` (restored to `false` by
uncomputation) in depth `≤ 2 * Nat.clog 2 ctrls.length + 1`. -/
def mcnotCircuit (ctrls : List ℕ) (tgt : ℕ) (ancs : List ℕ) : LayeredCircuit :=
  match ctrls with
  | [] => [[(false, tgt, [])]]
  | _ =>
    let res := andTreeAux (Nat.clog 2 ctrls.length) ctrls ancs
    res.1 ++ [[(false, tgt, [res.2])]] ++ layeredRev res.1

private theorem pairLayer_qubits_subset (cur ancs : List ℕ) :
    ∀ g ∈ pairLayer cur ancs,
      (∀ q ∈ gateQubits g, q ∈ cur ++ ancs.take (cur.length / 2)) ∧
      target g ∈ ancs.take (cur.length / 2) := by
  match cur, ancs with
  | a :: b :: rest, anc :: ancs =>
    intro g hg
    simp only [pairLayer, List.mem_cons] at hg
    have hdiv : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    rw [hdiv, List.take_succ_cons]
    rcases hg with rfl | hg'
    · refine ⟨fun q hq => ?_, List.mem_cons_self ..⟩
      simp only [gateQubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · obtain ⟨h1, h2⟩ := pairLayer_qubits_subset rest ancs g hg'
      refine ⟨fun q hq => ?_, List.mem_cons_of_mem _ h2⟩
      rcases List.mem_append.mp (h1 q hq) with hq1 | hq2
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq1))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq2)
  | [], _ | [_], _ | _ :: _ :: _, [] =>
    intro g hg; simp [pairLayer] at hg

private theorem pairNext_subset (cur ancs : List ℕ) :
    ∀ q ∈ pairNext cur ancs, q ∈ cur ++ ancs.take (cur.length / 2) := by
  match cur, ancs with
  | a :: b :: rest, anc :: ancs =>
    intro q hq
    have hdiv : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    rw [hdiv, List.take_succ_cons]
    simp only [pairNext, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · rcases List.mem_append.mp (pairNext_subset rest ancs q hq') with h1 | h2
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  | [a], _ =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact List.mem_append_left _ (List.mem_cons_self ..)
  | [], _ | _ :: _ :: _, [] =>
    intro q hq; simp [pairNext] at hq

private theorem pairNext_length (cur ancs : List ℕ) (hanc : cur.length / 2 ≤ ancs.length) :
    (pairNext cur ancs).length = (cur.length + 1) / 2 := by
  match cur, ancs with
  | a :: b :: rest, anc :: ancs =>
    simp only [pairNext, List.length_cons] at hanc ⊢
    have ih := pairNext_length rest ancs (by omega)
    omega
  | [a], _ => simp [pairNext]
  | [], _ => simp [pairNext]
  | _ :: _ :: _, [] => simp at hanc

private theorem pairNext_nodup (cur ancs : List ℕ) (hnd : (cur ++ ancs).Nodup) :
    (pairNext cur ancs ++ ancs.drop (cur.length / 2)).Nodup := by
  match cur, ancs with
  | a :: b :: rest, anc :: ancs =>
    have hdiv : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    rw [hdiv, List.drop_succ_cons]
    simp only [pairNext, List.cons_append, List.nodup_cons]
    have hnd_sub : (rest ++ ancs).Nodup := by
      have h1 := List.nodup_append.mp hnd
      have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp h1.1).2).2
      have hancs : ancs.Nodup := (List.nodup_cons.mp h1.2.1).2
      exact List.nodup_append.mpr ⟨hrest, hancs, fun x hx y hy =>
        h1.2.2 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) y
          (List.mem_cons_of_mem _ hy)⟩
    refine ⟨?_, pairNext_nodup rest ancs hnd_sub⟩
    intro hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · have hsub := pairNext_subset rest ancs anc hm1
      rcases List.mem_append.mp hsub with hr | ha
      · exact (List.nodup_append.mp hnd).2.2 anc
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) anc (List.mem_cons_self ..) rfl
      · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (List.mem_of_mem_take ha)
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (List.mem_of_mem_drop hm2)
  | [a], ancs =>
    simpa [pairNext] using hnd
  | [], ancs =>
    simpa [pairNext] using hnd
  | _ :: _ :: _, [] =>
    simp [pairNext]

private theorem pairLayer_isClassicalLayer {N : ℕ} (cur ancs : List ℕ)
    (hnd : (cur ++ ancs).Nodup) (hlt : ∀ q ∈ cur ++ ancs, q < N) :
    IsClassicalLayer N (pairLayer cur ancs) := by
  match cur, ancs with
  | a :: b :: rest, anc :: ancs =>
    have h1 := List.nodup_append.mp hnd
    have hab : a ≠ b := fun h => (List.nodup_cons.mp h1.1).1 (h ▸ List.mem_cons_self ..)
    have hanca : anc ≠ a := Ne.symm (h1.2.2 a (List.mem_cons_self ..) anc (List.mem_cons_self ..))
    have hancb : anc ≠ b :=
      Ne.symm (h1.2.2 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        anc (List.mem_cons_self ..))
    have haN : a < N := hlt a (List.mem_append_left _ (List.mem_cons_self ..))
    have hbN : b < N :=
      hlt b (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hancN : anc < N := hlt anc (List.mem_append_right _ (List.mem_cons_self ..))
    have hnd_sub : (rest ++ ancs).Nodup := List.nodup_append.mpr
      ⟨(List.nodup_cons.mp (List.nodup_cons.mp h1.1).2).2, (List.nodup_cons.mp h1.2.1).2,
       fun x hx y hy => h1.2.2 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) y
         (List.mem_cons_of_mem _ hy)⟩
    have hlt_sub : ∀ q ∈ rest ++ ancs, q < N := by
      intro q hq
      rcases List.mem_append.mp hq with hr | ha
      · exact hlt q (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      · exact hlt q (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    have ih := pairLayer_isClassicalLayer rest ancs hnd_sub hlt_sub
    refine ⟨IsClassical.cons.mpr ⟨⟨rfl, by
      simp [WellFormed, hanca, hancb, hab, haN, hbN, hancN]⟩, ih.1⟩, ?_⟩
    rw [pairLayer, List.pairwise_cons]
    refine ⟨?_, ih.2⟩
    intro g hg q hq hqg
    have hqsub := (pairLayer_qubits_subset rest ancs g hg).1 q hqg
    simp only [gateQubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases List.mem_append.mp hqsub with hr | ha
    · rcases hq with hq | hq | hq
      · exact h1.2.2 anc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hq ▸ hr))) anc
          (List.mem_cons_self ..) rfl
      · exact (List.nodup_cons.mp h1.1).1 (List.mem_cons_of_mem _ (hq ▸ hr))
      · exact (List.nodup_cons.mp (List.nodup_cons.mp h1.1).2).1 (hq ▸ hr)
    · have ha' := List.mem_of_mem_take ha
      rcases hq with hq | hq | hq
      · exact (List.nodup_cons.mp h1.2.1).1 (hq ▸ ha')
      · exact h1.2.2 a (List.mem_cons_self ..) a (List.mem_cons_of_mem _ (hq ▸ ha')) rfl
      · exact h1.2.2 b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) b
          (List.mem_cons_of_mem _ (hq ▸ ha')) rfl
  | [], _ | [_], _ | _ :: _ :: _, [] =>
    exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

private theorem pairLayer_all_eq_aux {N : ℕ} {layer : List GateCode} (hL : IsClassicalLayer N layer)
    (x : Fin N → Bool) :
    ∀ (c a : List ℕ), c.length / 2 ≤ a.length →
      (∀ g ∈ pairLayer c a, g ∈ layer) →
      (∀ q ∈ c, ∀ g ∈ layer, target g ≠ q) →
      (∀ q ∈ a, readBit x q = false) →
      (pairNext c a).all (readBit (classicalRun layer x)) = c.all (readBit x)
  | [], _, _, _, _, _ => by simp [pairNext]
  | [u], _, _, _, hnt, _ => by
    simp only [pairNext, List.all_cons, List.all_nil, Bool.and_true]
    exact readBit_classicalRun_of_forall_ne (hnt u (List.mem_cons_self ..)) x
  | u :: v :: rest, w :: as, hlen, hsub, hnt, hzero => by
    simp only [pairNext, List.all_cons]
    have hgmem : (false, w, [u, v]) ∈ layer := hsub _ (List.mem_cons_self ..)
    have hw := readBit_classicalRun_layer_of_mem hL x hgmem
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      hzero w (List.mem_cons_self ..), Bool.false_xor] at hw
    rw [hw, Bool.and_assoc, pairLayer_all_eq_aux hL x rest as (by simp at hlen; omega)
      (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
      (fun q hq => hnt q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
      (fun q hq => hzero q (List.mem_cons_of_mem _ hq))]
  | _ :: _ :: _, [], hlen, _, _, _ => by simp at hlen

private theorem list_all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Two states agreeing on every qubit satisfying `P` continue to agree on `P` after running any
circuit whose gates only touch qubits satisfying `P`. -/
theorem readBit_classicalRun_congr_on {N : ℕ} {gs : List GateCode} (P : ℕ → Prop)
    (hP : ∀ g ∈ gs, ∀ q ∈ gateQubits g, P q) {x y : Fin N → Bool}
    (hxy : ∀ q, P q → readBit x q = readBit y q) :
    ∀ q, P q → readBit (classicalRun gs x) q = readBit (classicalRun gs y) q := by
  induction gs generalizing x y with
  | nil => exact hxy
  | cons g gs ih =>
    refine ih (fun g' hg' => hP g' (List.mem_cons_of_mem _ hg')) fun q hq => ?_
    rw [readBit_classicalStep, readBit_classicalStep, hxy q hq]
    congr 2
    exact list_all_congr fun c hc =>
      hxy c (hP g (List.mem_cons_self ..) c (List.mem_cons_of_mem _ hc))

/-- Two initial states agreeing on all qubits touched by `gs` remain equal on all qubits where
they initially agreed after running `gs`. -/
theorem readBit_classicalRun_congr_of_notMem {N : ℕ} {gs : List GateCode} {p : ℕ}
    (hp : ∀ g ∈ gs, p ∉ gateQubits g) {x y : Fin N → Bool}
    (hxy : ∀ q, q ≠ p → readBit x q = readBit y q) :
    ∀ q, q ≠ p → readBit (classicalRun gs x) q = readBit (classicalRun gs y) q :=
  readBit_classicalRun_congr_on (fun q => q ≠ p)
    (fun g hg _ hq heq => hp g hg (heq ▸ hq)) hxy

private theorem andTreeAux_depth_le (fuel : ℕ) (cur ancs : List ℕ) :
    layeredDepth (andTreeAux fuel cur ancs).1 ≤ fuel := by
  induction fuel generalizing cur ancs with
  | zero => simp [andTreeAux, layeredDepth]
  | succ fuel ih =>
    cases cur with
    | nil => simp [andTreeAux, layeredDepth]
    | cons a rest =>
      cases rest with
      | nil => simp [andTreeAux, layeredDepth]
      | cons b rest' =>
        change layeredDepth (pairLayer (a :: b :: rest') ancs ::
          (andTreeAux fuel (pairNext (a :: b :: rest') ancs)
            (ancs.drop ((a :: b :: rest').length / 2))).1) ≤ fuel + 1
        rw [layeredDepth_cons]
        exact Nat.succ_le_succ (ih _ _)

private theorem andTreeAux_spec {N : ℕ} (fuel : ℕ) (cur ancs : List ℕ)
    (hne : cur ≠ []) (hsize : cur.length ≤ 2 ^ fuel) (hancLen : cur.length - 1 ≤ ancs.length)
    (hnd : (cur ++ ancs).Nodup) (hlt : ∀ q ∈ cur ++ ancs, q < N) :
    let res := andTreeAux fuel cur ancs
    IsClassicalLayered N res.1 ∧
    res.2 ∈ cur ++ ancs ∧
    (∀ g ∈ res.1.flatten, (∀ q ∈ gateQubits g, q ∈ cur ++ ancs) ∧ target g ∈ ancs) ∧
    (∀ (x : Fin N → Bool), (∀ q ∈ ancs, readBit x q = false) →
      readBit (classicalRun res.1.flatten x) res.2 = cur.all (readBit x)) := by
  induction fuel generalizing cur ancs with
  | zero =>
    have hlen : cur.length = 1 := by
      have hpos : 0 < cur.length := List.length_pos_of_ne_nil hne
      simp only [Nat.pow_zero] at hsize; omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨IsClassicalLayered.nil N, List.mem_append_left _ (List.mem_cons_self ..),
      fun _ h => absurd h List.not_mem_nil, fun x _ => by simp [andTreeAux]⟩
  | succ fuel ih =>
    cases cur with
    | nil => exact absurd rfl hne
    | cons a rest =>
      cases rest with
      | nil =>
        refine ⟨IsClassicalLayered.nil N, List.mem_append_left _ (List.mem_cons_self ..),
          fun _ h => absurd h List.not_mem_nil, fun x _ => by simp [andTreeAux]⟩
      | cons b rest' =>
        set cur' := a :: b :: rest'
        let k := cur'.length / 2
        let layer := pairLayer cur' ancs
        let nextCur := pairNext cur' ancs
        have hL := pairLayer_isClassicalLayer cur' ancs hnd hlt
        have hk : k ≤ ancs.length := by simp only [k, cur', List.length_cons] at hancLen ⊢; omega
        have hnextLen : nextCur.length = (cur'.length + 1) / 2 := pairNext_length cur' ancs hk
        have hnextNe : nextCur ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          rw [hnextLen] at this
          simp only [cur', List.length_cons, List.length_nil] at this
          omega
        have hnextSize : nextCur.length ≤ 2 ^ fuel := by
          rw [hnextLen]
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow] at hsize
          omega
        have hnextAncLen : nextCur.length - 1 ≤ (ancs.drop k).length := by
          rw [hnextLen, List.length_drop]
          simp only [k, cur', List.length_cons] at hancLen ⊢
          omega
        have hnextNd : (nextCur ++ ancs.drop k).Nodup := pairNext_nodup cur' ancs hnd
        have hnextSub : ∀ q ∈ nextCur ++ ancs.drop k, q ∈ cur' ++ ancs := by
          intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · rcases List.mem_append.mp (pairNext_subset cur' ancs q h1) with hc | ha
            · exact List.mem_append_left _ hc
            · exact List.mem_append_right _ (List.mem_of_mem_take ha)
          · exact List.mem_append_right _ (List.mem_of_mem_drop h2)
        have hnextLt : ∀ q ∈ nextCur ++ ancs.drop k, q < N := fun q hq => hlt q (hnextSub q hq)
        obtain ⟨ihCls, ihRoot, ihSub, ihRun⟩ :=
          ih nextCur (ancs.drop k) hnextNe hnextSize hnextAncLen hnextNd hnextLt
        refine ⟨IsClassicalLayered.cons hL ihCls, hnextSub _ ihRoot, ?_, ?_⟩
        · intro g hg
          change g ∈ (layer :: (andTreeAux fuel nextCur (ancs.drop k)).1).flatten at hg
          rw [List.flatten_cons, List.mem_append] at hg
          rcases hg with hgL | hgR
          · obtain ⟨h1, h2⟩ := pairLayer_qubits_subset cur' ancs g hgL
            refine ⟨fun q hq => ?_, List.mem_of_mem_take h2⟩
            rcases List.mem_append.mp (h1 q hq) with hc | ha
            · exact List.mem_append_left _ hc
            · exact List.mem_append_right _ (List.mem_of_mem_take ha)
          · obtain ⟨h1, h2⟩ := ihSub g hgR
            exact ⟨fun q hq => hnextSub q (h1 q hq), List.mem_of_mem_drop h2⟩
        · intro x hzero
          change readBit (classicalRun (layer :: (andTreeAux fuel nextCur (ancs.drop k)).1).flatten
            x) (andTreeAux fuel nextCur (ancs.drop k)).2 = cur'.all (readBit x)
          rw [List.flatten_cons, classicalRun_append]
          have hzero' : ∀ q ∈ ancs.drop k, readBit (classicalRun layer x) q = false := by
            intro q hq
            have hnt : ∀ g ∈ layer, target g ≠ q := by
              intro g hg heq
              have hmt : q ∈ ancs.take k := heq ▸ (pairLayer_qubits_subset cur' ancs g hg).2
              have htd : (ancs.take k ++ ancs.drop k).Nodup := by
                rw [List.take_append_drop]; exact (List.nodup_append.mp hnd).2.1
              exact (List.nodup_append.mp htd).2.2 q hmt q hq rfl
            rw [readBit_classicalRun_of_forall_ne hnt x]
            exact hzero q (List.mem_of_mem_drop hq)
          rw [ihRun (classicalRun layer x) hzero']
          exact pairLayer_all_eq_aux hL x cur' ancs hk (fun _ hg => hg)
            (fun q hqc g hg heq =>
              (List.nodup_append.mp hnd).2.2 q hqc q
                (List.mem_of_mem_take (heq ▸ (pairLayer_qubits_subset cur' ancs g hg).2)) rfl)
            hzero

/-- **M-CNOT depth bound (§2.2)**:
`layeredDepth (mcnotCircuit ctrls tgt ancs) ≤ 2 * Nat.clog 2 ctrls.length + 1`. -/
theorem mcnotCircuit_depth_le (ctrls : List ℕ) (tgt : ℕ) (ancs : List ℕ) :
    layeredDepth (mcnotCircuit ctrls tgt ancs) ≤ 2 * Nat.clog 2 ctrls.length + 1 := by
  cases ctrls with
  | nil => simp [mcnotCircuit]
  | cons a rest =>
    simp only [mcnotCircuit, layeredDepth_append, layeredDepth_rev, layeredDepth_cons,
      layeredDepth_nil]
    have h := andTreeAux_depth_le (Nat.clog 2 (a :: rest).length) (a :: rest) ancs
    omega

/-- `mcnotCircuit ctrls tgt ancs` is a valid classical layered circuit on `N` qubits. -/
theorem mcnotCircuit_isClassicalLayered {N : ℕ} {ctrls : List ℕ} {tgt : ℕ} {ancs : List ℕ}
    (hancLen : ctrls.length - 1 ≤ ancs.length) (hnd : (tgt :: (ctrls ++ ancs)).Nodup)
    (hlt : ∀ q ∈ tgt :: (ctrls ++ ancs), q < N) :
    IsClassicalLayered N (mcnotCircuit ctrls tgt ancs) := by
  cases ctrls with
  | nil =>
    intro L hL
    obtain rfl := List.mem_singleton.mp hL
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [WellFormed, hlt tgt (List.mem_cons_self ..)]⟩
  | cons a rest =>
    have hnd' : ((a :: rest) ++ ancs).Nodup := (List.nodup_cons.mp hnd).2
    have htgtNot : tgt ∉ (a :: rest) ++ ancs := (List.nodup_cons.mp hnd).1
    have hlt' : ∀ q ∈ (a :: rest) ++ ancs, q < N :=
      fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    have hsize : (a :: rest).length ≤ 2 ^ Nat.clog 2 (a :: rest).length :=
      Nat.le_pow_clog (by decide) _
    obtain ⟨hcls, hroot, _, _⟩ :=
      andTreeAux_spec (Nat.clog 2 (a :: rest).length) (a :: rest) ancs (List.cons_ne_nil a rest)
        hsize hancLen hnd' hlt'
    refine IsClassicalLayered.append (IsClassicalLayered.append hcls ?_) hcls.rev
    intro L hL
    obtain rfl := List.mem_singleton.mp hL
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    set root := (andTreeAux (Nat.clog 2 (a :: rest).length) (a :: rest) ancs).2
    have hne : tgt ≠ root := fun h => htgtNot (h ▸ hroot)
    exact ⟨rfl, ⟨by simp only [List.length_singleton]; omega, by simp [hne], by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hlt q (List.mem_cons_self ..)
      · exact hlt' root hroot⟩⟩

/-- Every gate in `mcnotCircuit ctrls tgt ancs` touches only qubits in `tgt :: (ctrls ++ ancs)`. -/
theorem mcnotCircuit_qubits_subset {N : ℕ} {ctrls : List ℕ} {tgt : ℕ} {ancs : List ℕ}
    (hancLen : ctrls.length - 1 ≤ ancs.length) (hnd : (tgt :: (ctrls ++ ancs)).Nodup)
    (hlt : ∀ q ∈ tgt :: (ctrls ++ ancs), q < N) :
    ∀ g ∈ (mcnotCircuit ctrls tgt ancs).flatten,
      ∀ q ∈ gateQubits g, q ∈ tgt :: (ctrls ++ ancs) := by
  cases ctrls with
  | nil =>
    intro g hg q hq
    simp only [mcnotCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at hg
    subst hg
    simp only [gateQubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact List.mem_cons_self ..
  | cons a rest =>
    have hnd' : ((a :: rest) ++ ancs).Nodup := (List.nodup_cons.mp hnd).2
    have hlt' : ∀ q ∈ (a :: rest) ++ ancs, q < N :=
      fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    have hsize : (a :: rest).length ≤ 2 ^ Nat.clog 2 (a :: rest).length :=
      Nat.le_pow_clog (by decide) _
    obtain ⟨_, hroot, hsub, _⟩ :=
      andTreeAux_spec (Nat.clog 2 (a :: rest).length) (a :: rest) ancs (List.cons_ne_nil a rest)
        hsize hancLen hnd' hlt'
    intro g hg q hq
    simp only [mcnotCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, flatten_layeredRev, List.mem_append, List.mem_singleton,
      List.mem_reverse] at hg
    rcases hg with (hg1 | rfl) | hg3
    · exact List.mem_cons_of_mem _ ((hsub g hg1).1 q hq)
    · simp only [gateQubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ hroot
    · exact List.mem_cons_of_mem _ ((hsub g hg3).1 q hq)

/-- **Correctness & clean uncomputation of `mcnotCircuit` (§2.2)**: when all ancillas in `ancs`
start at `false`, `mcnotCircuit ctrls tgt ancs` flips `tgt` iff every wire in `ctrls` is `true`,
and restores every other wire (including all controls and all ancillas) to its initial value. -/
theorem readBit_classicalRun_mcnotCircuit {N : ℕ} {ctrls : List ℕ} {tgt : ℕ} {ancs : List ℕ}
    (hancLen : ctrls.length - 1 ≤ ancs.length) (hnd : (tgt :: (ctrls ++ ancs)).Nodup)
    (hlt : ∀ q ∈ tgt :: (ctrls ++ ancs), q < N)
    (x : Fin N → Bool) (hanc : ∀ q ∈ ancs, readBit x q = false) (q : ℕ) :
    readBit (classicalRun (mcnotCircuit ctrls tgt ancs).flatten x) q =
      if q = tgt then (readBit x tgt ^^ ctrls.all (readBit x)) else readBit x q := by
  have htgtLt : tgt < N := hlt tgt (List.mem_cons_self ..)
  cases ctrls with
  | nil =>
    simp only [mcnotCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_nil, htgtLt, and_true]
    by_cases hqt : q = tgt
    · subst hqt; simp
    · simp [hqt]
  | cons a rest =>
    have hnd' : ((a :: rest) ++ ancs).Nodup := (List.nodup_cons.mp hnd).2
    have htgtNot : tgt ∉ (a :: rest) ++ ancs := (List.nodup_cons.mp hnd).1
    have hlt' : ∀ q ∈ (a :: rest) ++ ancs, q < N :=
      fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    have hsize : (a :: rest).length ≤ 2 ^ Nat.clog 2 (a :: rest).length :=
      Nat.le_pow_clog (by decide) _
    obtain ⟨hcls, hroot, hsub, hrun⟩ :=
      andTreeAux_spec (Nat.clog 2 (a :: rest).length) (a :: rest) ancs (List.cons_ne_nil a rest)
        hsize hancLen hnd' hlt'
    let res := andTreeAux (Nat.clog 2 (a :: rest).length) (a :: rest) ancs
    have htgtNotRev : ∀ g ∈ (layeredRev res.1).flatten, tgt ∉ gateQubits g := by
      intro g hg hmem
      rw [flatten_layeredRev, List.mem_reverse] at hg
      exact htgtNot ((hsub g hg).1 tgt hmem)
    have htgtNotComp : ∀ g ∈ res.1.flatten, target g ≠ tgt := by
      intro g hg heq
      exact htgtNot (List.mem_append_right _ (heq ▸ (hsub g hg).2))
    simp only [mcnotCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, classicalRun_append, classicalRun_cons, classicalRun_nil]
    by_cases hqt : q = tgt
    · subst hqt
      rw [ite_eq_left rfl,
        readBit_classicalRun_of_forall_ne
          (fun g hg heq => htgtNotRev g hg (by rw [← heq]; exact List.mem_cons_self ..)),
        readBit_classicalStep, readBit_classicalRun_of_forall_ne htgtNotComp]
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, htgtLt,
        and_true, decide_true, Bool.true_and]
      exact congrArg (readBit x q ^^ ·) (hrun x hanc)
    · rw [ite_eq_right hqt]
      have hcongr := readBit_classicalRun_congr_of_notMem htgtNotRev
        (x := classicalStep (false, tgt, [res.2]) (classicalRun res.1.flatten x))
        (y := classicalRun res.1.flatten x)
        (fun p hp => by rw [readBit_classicalStep]; simp [hp]) q hqt
      rw [hcongr, classicalRun_rev_flatten hcls x]

end MCNOTTree

end Papers.arxiv_2308_11758
