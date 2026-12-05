module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for CNOT Circuit Depth Optimization

This module formalizes the core mathematical objects of Timothée Goubault de Brugière and
Simon Martiel, *"Shallower CNOT circuits on realistic quantum hardware"* (`arXiv:2303.07302`):

- Connectivity-constrained CNOT gates, depth-1 parallel layers (disjoint-qubit CNOT matchings),
  layered CNOT circuits, and their linear action over `ZMod 2` (Section 2.1).
- Matrix triangularity predicates (unit upper/lower/north-west triangular matrices and block
  analogues) and the exchange matrix `J_n` (Sections 2.2 and 3).
- Block-box subproblems `SolvesProblem1`, `SolvesProblem2`, and `SolvesProblem3` (Section 3).
- Concrete hardware connectivity graphs: Linear Nearest Neighbour (`SimpleGraph.pathGraph`),
  all-to-all block lines, rectangular grids, altered grids with `2L - 2` extra connections
  (Figure `fig:extra_edges`), and small-block local topologies (Section 4).
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Elementary CNOT Gates, Layers, and Layered Circuits -/

/-- A CNOT gate on qubit connectivity graph `G` with control `ctrl` and target `tgt`.
Hardware compliance requires `G.Adj ctrl tgt` (which implies `ctrl ≠ tgt`). -/
@[ext]
structure CNOTGate {V : Type*} (G : SimpleGraph V) where
  /-- The control qubit of the CNOT gate. -/
  ctrl : V
  /-- The target qubit of the CNOT gate. -/
  tgt : V
  /-- Hardware connectivity constraint: control and target are adjacent in `G`. -/
  adj : G.Adj ctrl tgt

namespace CNOTGate

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Control and target qubits of a CNOT gate are distinct. -/
theorem ne (g : CNOTGate G) : g.ctrl ≠ g.tgt :=
  G.ne_of_adj g.adj

/-- Target and control qubits of a CNOT gate are distinct. -/
theorem tgt_ne_ctrl (g : CNOTGate G) : g.tgt ≠ g.ctrl :=
  g.ne.symm

/-- The `ZMod 2` matrix `E_{ctrl, tgt} = I + e_{tgt, ctrl}` of a CNOT gate.
Left multiplication `g.toMatrix * A` adds row `g.ctrl` to row `g.tgt`. -/
def toMatrix [DecidableEq V] (g : CNOTGate G) : Matrix V V (ZMod 2) :=
  Matrix.transvection g.tgt g.ctrl 1

/-- Entrywise formula for a single CNOT gate matrix. -/
theorem toMatrix_apply [DecidableEq V] (g : CNOTGate G) (r c : V) :
    g.toMatrix r c =
      if r = g.tgt then (1 : Matrix V V (ZMod 2)) g.tgt c + (1 : Matrix V V (ZMod 2)) g.ctrl c
      else (1 : Matrix V V (ZMod 2)) r c := by
  simp only [toMatrix, Matrix.transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hr : r = g.tgt
  · subst hr
    by_cases hc : g.ctrl = c <;> simp [hc]
  · simp [hr, Ne.symm hr]

/-- Entrywise formula for left multiplication by a single CNOT gate matrix. -/
theorem toMatrix_mul_apply [Fintype V] [DecidableEq V] {α : Type*} (g : CNOTGate G)
    (A : Matrix V α (ZMod 2)) (r : V) (c : α) :
    (g.toMatrix * A) r c = if r = g.tgt then A g.tgt c + A g.ctrl c else A r c := by
  rw [toMatrix, Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.mul_apply]
  by_cases hr : r = g.tgt
  · subst hr
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single g.ctrl]
    · simp [Matrix.single]
    · intro k _ hk
      simp [Matrix.single, hk.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hr, ↓reduceIte]
    have hzero : ∑ j : V, Matrix.single g.tgt g.ctrl (1 : ZMod 2) r j * A j c = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Matrix.single, Ne.symm hr]
    rw [hzero, add_zero]

/-- Every CNOT gate matrix is an involution over `ZMod 2`. -/
theorem toMatrix_mul_self [Fintype V] [DecidableEq V] (g : CNOTGate G) :
    g.toMatrix * g.toMatrix = 1 := by
  ext r c
  rw [toMatrix_mul_apply]
  by_cases hr : r = g.tgt
  · subst hr
    simp only [↓reduceIte, toMatrix_apply, g.ne]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [add_assoc, h2, add_zero]
  · simp only [hr, ↓reduceIte, toMatrix_apply]

/-- Every CNOT gate matrix is invertible (`IsUnit`). -/
theorem isUnit_toMatrix [Fintype V] [DecidableEq V] (g : CNOTGate G) : IsUnit g.toMatrix :=
  ⟨⟨g.toMatrix, g.toMatrix, g.toMatrix_mul_self, g.toMatrix_mul_self⟩, rfl⟩

/-- The set of qubits acted on by a CNOT gate. -/
def support (g : CNOTGate G) : Set V :=
  {g.ctrl, g.tgt}

theorem support_eq (g : CNOTGate G) : g.support = {g.ctrl, g.tgt} := by
  rfl

/-- Two CNOT gates act on disjoint sets of qubits. -/
def Disjoint (g₁ g₂ : CNOTGate G) : Prop :=
  g₁.ctrl ≠ g₂.ctrl ∧ g₁.ctrl ≠ g₂.tgt ∧ g₁.tgt ≠ g₂.ctrl ∧ g₁.tgt ≠ g₂.tgt

theorem disjoint_iff_support (g₁ g₂ : CNOTGate G) :
    g₁.Disjoint g₂ ↔ _root_.Disjoint g₁.support g₂.support := by
  rw [Disjoint, support, support, Set.disjoint_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x ⟨hx1, hx2⟩
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; exact h ⟨Or.inl rfl, Or.inl heq⟩
    · intro heq; exact h ⟨Or.inl rfl, Or.inr heq⟩
    · intro heq; exact h ⟨Or.inr rfl, Or.inl heq⟩
    · intro heq; exact h ⟨Or.inr rfl, Or.inr heq⟩

theorem Disjoint.symm {g₁ g₂ : CNOTGate G} (h : g₁.Disjoint g₂) : g₂.Disjoint g₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Disjoint CNOT gates commute as matrices. -/
theorem commute_toMatrix_of_disjoint [Fintype V] [DecidableEq V] {g₁ g₂ : CNOTGate G}
    (h : g₁.Disjoint g₂) : g₁.toMatrix * g₂.toMatrix = g₂.toMatrix * g₁.toMatrix := by
  ext r c
  rw [toMatrix_mul_apply, toMatrix_mul_apply]
  by_cases hr1 : r = g₁.tgt
  · subst hr1
    simp only [↓reduceIte, h.2.2.2, h.2.1, toMatrix_apply]
  · by_cases hr2 : r = g₂.tgt
    · subst hr2
      simp only [hr1, ↓reduceIte, h.2.2.1.symm, toMatrix_apply]
    · simp only [hr1, hr2, ↓reduceIte, toMatrix_apply]

/-- Push a CNOT gate forward along a graph homomorphism. -/
def mapHom (f : G →g H) (g : CNOTGate G) : CNOTGate H where
  ctrl := f g.ctrl
  tgt := f g.tgt
  adj := f.map_rel g.adj

/-- Transport a CNOT gate across a subgraph inclusion `G ≤ G'`. -/
def ofLE {G' : SimpleGraph V} (h : G ≤ G') (g : CNOTGate G) : CNOTGate G' where
  ctrl := g.ctrl
  tgt := g.tgt
  adj := h g.adj

theorem toMatrix_ofLE [DecidableEq V] {G' : SimpleGraph V} (h : G ≤ G') (g : CNOTGate G) :
    (g.ofLE h).toMatrix = g.toMatrix := by
  rfl

theorem disjoint_mapHom {f : G →g H} (hf : Function.Injective f) {g₁ g₂ : CNOTGate G}
    (h : g₁.Disjoint g₂) : (g₁.mapHom f).Disjoint (g₂.mapHom f) :=
  ⟨fun heq ↦ h.1 (hf heq), fun heq ↦ h.2.1 (hf heq),
   fun heq ↦ h.2.2.1 (hf heq), fun heq ↦ h.2.2.2 (hf heq)⟩

end CNOTGate

/-- A depth-1 parallel CNOT layer on `G`: a list of CNOT gates acting on pairwise disjoint
qubits. -/
@[ext]
structure CNOTLayer {V : Type*} (G : SimpleGraph V) where
  /-- The CNOT gates executed simultaneously in this time step. -/
  gates : List (CNOTGate G)
  /-- Distinct gates in the same layer act on pairwise disjoint qubits. -/
  pairwise_disjoint : gates.Pairwise CNOTGate.Disjoint

namespace CNOTLayer

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The empty depth-1 layer (no gates). -/
def empty : CNOTLayer G where
  gates := []
  pairwise_disjoint := List.Pairwise.nil

/-- A depth-1 layer consisting of a single CNOT gate. -/
def singleton (g : CNOTGate G) : CNOTLayer G where
  gates := [g]
  pairwise_disjoint := List.pairwise_singleton _ _

/-- The set of qubits touched by at least one gate in the layer. -/
def support (L : CNOTLayer G) : Set V :=
  ⋃ g ∈ L.gates, g.support

theorem mem_support_iff {L : CNOTLayer G} {v : V} :
    v ∈ L.support ↔ ∃ g ∈ L.gates, v = g.ctrl ∨ v = g.tgt := by
  simp [support, CNOTGate.support]

theorem support_empty : (empty : CNOTLayer G).support = ∅ := by
  simp [support, empty]

theorem support_singleton (g : CNOTGate G) : (singleton g).support = g.support := by
  simp [support, singleton]

/-- The `ZMod 2` matrix of a depth-1 layer. Because gates in a layer act on pairwise
disjoint qubits, their elementary matrices commute and this product is order-independent. -/
def toMatrix [Fintype V] [DecidableEq V] (L : CNOTLayer G) : Matrix V V (ZMod 2) :=
  (L.gates.map CNOTGate.toMatrix).prod

theorem toMatrix_empty [Fintype V] [DecidableEq V] :
    (empty : CNOTLayer G).toMatrix = 1 := by
  rfl

theorem toMatrix_singleton [Fintype V] [DecidableEq V] (g : CNOTGate G) :
    (singleton g).toMatrix = g.toMatrix := by
  simp [toMatrix, singleton]

private theorem commute_prod_of_forall_disjoint [Fintype V] [DecidableEq V]
    (g : CNOTGate G) (gs : List (CNOTGate G)) (h : ∀ g' ∈ gs, g.Disjoint g') :
    g.toMatrix * (gs.map CNOTGate.toMatrix).prod =
      (gs.map CNOTGate.toMatrix).prod * g.toMatrix := by
  induction gs with
  | nil => simp
  | cons g' tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 : g.Disjoint g' := h g' (List.mem_cons_self ..)
    have h2 : ∀ g'' ∈ tl, g.Disjoint g'' := fun g'' hg'' ↦ h g'' (List.mem_cons_of_mem _ hg'')
    calc g.toMatrix * (g'.toMatrix * (tl.map CNOTGate.toMatrix).prod)
        = (g.toMatrix * g'.toMatrix) * (tl.map CNOTGate.toMatrix).prod := (Matrix.mul_assoc ..).symm
      _ = (g'.toMatrix * g.toMatrix) * (tl.map CNOTGate.toMatrix).prod := by
          rw [CNOTGate.commute_toMatrix_of_disjoint h1]
      _ = g'.toMatrix * (g.toMatrix * (tl.map CNOTGate.toMatrix).prod) := Matrix.mul_assoc ..
      _ = g'.toMatrix * ((tl.map CNOTGate.toMatrix).prod * g.toMatrix) := by rw [ih h2]
      _ = (g'.toMatrix * (tl.map CNOTGate.toMatrix).prod) * g.toMatrix := (Matrix.mul_assoc ..).symm

/-- Every depth-1 CNOT layer matrix is an involution over `ZMod 2`. -/
theorem toMatrix_mul_self [Fintype V] [DecidableEq V] (L : CNOTLayer G) :
    L.toMatrix * L.toMatrix = 1 := by
  rcases L with ⟨gs, hpd⟩
  change (gs.map CNOTGate.toMatrix).prod * (gs.map CNOTGate.toMatrix).prod = 1
  induction gs with
  | nil => simp
  | cons g tl ih =>
    rw [List.pairwise_cons] at hpd
    simp only [List.map_cons, List.prod_cons]
    calc (g.toMatrix * (tl.map CNOTGate.toMatrix).prod) *
          (g.toMatrix * (tl.map CNOTGate.toMatrix).prod)
        = g.toMatrix * (((tl.map CNOTGate.toMatrix).prod * g.toMatrix) *
            (tl.map CNOTGate.toMatrix).prod) := by simp [Matrix.mul_assoc]
      _ = g.toMatrix * ((g.toMatrix * (tl.map CNOTGate.toMatrix).prod) *
            (tl.map CNOTGate.toMatrix).prod) := by
          rw [commute_prod_of_forall_disjoint g tl hpd.1]
      _ = (g.toMatrix * g.toMatrix) *
            ((tl.map CNOTGate.toMatrix).prod * (tl.map CNOTGate.toMatrix).prod) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [g.toMatrix_mul_self, ih hpd.2, mul_one]

/-- Every depth-1 CNOT layer matrix is invertible (`IsUnit`). -/
theorem isUnit_toMatrix [Fintype V] [DecidableEq V] (L : CNOTLayer G) : IsUnit L.toMatrix :=
  ⟨⟨L.toMatrix, L.toMatrix, L.toMatrix_mul_self, L.toMatrix_mul_self⟩, rfl⟩

private theorem prod_mul_apply_of_not_tgt [Fintype V] [DecidableEq V] {α : Type*}
    (gs : List (CNOTGate G)) (A : Matrix V α (ZMod 2)) (r : V) (c : α)
    (hr : ∀ g ∈ gs, r ≠ g.tgt) :
    ((gs.map CNOTGate.toMatrix).prod * A) r c = A r c := by
  induction gs with
  | nil => simp
  | cons g tl ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rw [CNOTGate.toMatrix_mul_apply,
      ite_eq_right (fun heq ↦ absurd heq (hr g (List.mem_cons_self ..)))]
    exact ih (fun g' hg' ↦ hr g' (List.mem_cons_of_mem _ hg'))

/-- If a qubit `r` is not the target of any gate in `L`, row `r` is unchanged by `L`. -/
theorem toMatrix_mul_apply_of_not_tgt [Fintype V] [DecidableEq V] {α : Type*}
    (L : CNOTLayer G) (A : Matrix V α (ZMod 2)) (r : V) (c : α)
    (hr : ∀ g ∈ L.gates, r ≠ g.tgt) :
    (L.toMatrix * A) r c = A r c :=
  prod_mul_apply_of_not_tgt L.gates A r c hr

/-- If `g ∈ L.gates`, then `L` adds row `g.ctrl` of `A` to row `g.tgt` of `A`. -/
theorem toMatrix_mul_apply_of_mem [Fintype V] [DecidableEq V] {α : Type*}
    (L : CNOTLayer G) (A : Matrix V α (ZMod 2)) {g : CNOTGate G} (hg : g ∈ L.gates) (c : α) :
    (L.toMatrix * A) g.tgt c = A g.tgt c + A g.ctrl c := by
  rcases L with ⟨gs, hpd⟩
  change ((gs.map CNOTGate.toMatrix).prod * A) g.tgt c = A g.tgt c + A g.ctrl c
  induction gs with
  | nil => cases hg
  | cons g' tl ih =>
    rw [List.pairwise_cons] at hpd
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rcases List.mem_cons.mp hg with rfl | hmem
    · rw [CNOTGate.toMatrix_mul_apply]
      simp only [↓reduceIte]
      have h1 : ∀ g'' ∈ tl, g.tgt ≠ g''.tgt := fun g'' hg'' ↦ (hpd.1 g'' hg'').2.2.2
      have h2 : ∀ g'' ∈ tl, g.ctrl ≠ g''.tgt := fun g'' hg'' ↦ (hpd.1 g'' hg'').2.1
      rw [prod_mul_apply_of_not_tgt tl A g.tgt c h1,
          prod_mul_apply_of_not_tgt tl A g.ctrl c h2]
    · have hdisj : g'.Disjoint g := hpd.1 g hmem
      rw [CNOTGate.toMatrix_mul_apply,
        ite_eq_right (fun heq ↦ absurd heq hdisj.2.2.2.symm)]
      exact ih hpd.2 hmem

private theorem gate_support_subset_layer {L : CNOTLayer G} {g : CNOTGate G} (hg : g ∈ L.gates) :
    g.support ⊆ L.support := by
  intro v hv
  exact Set.mem_iUnion₂.mpr ⟨g, hg, hv⟩

/-- Merge two support-disjoint layers into a single depth-1 layer. -/
def merge (L₁ L₂ : CNOTLayer G) (h : Disjoint L₁.support L₂.support) : CNOTLayer G where
  gates := L₁.gates ++ L₂.gates
  pairwise_disjoint := by
    rw [List.pairwise_append]
    refine ⟨L₁.pairwise_disjoint, L₂.pairwise_disjoint, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    rw [CNOTGate.disjoint_iff_support]
    exact h.mono (gate_support_subset_layer hg₁) (gate_support_subset_layer hg₂)

theorem support_merge (L₁ L₂ : CNOTLayer G) (h : Disjoint L₁.support L₂.support) :
    (L₁.merge L₂ h).support = L₁.support ∪ L₂.support := by
  ext v
  simp [merge, mem_support_iff, or_and_right, exists_or]

theorem toMatrix_merge [Fintype V] [DecidableEq V] (L₁ L₂ : CNOTLayer G)
    (h : Disjoint L₁.support L₂.support) :
    (L₁.merge L₂ h).toMatrix = L₁.toMatrix * L₂.toMatrix := by
  simp [merge, toMatrix]

private theorem commute_prods_of_forall_disjoint [Fintype V] [DecidableEq V]
    (gs₁ gs₂ : List (CNOTGate G)) (hall : ∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, g₁.Disjoint g₂) :
    (gs₁.map CNOTGate.toMatrix).prod * (gs₂.map CNOTGate.toMatrix).prod =
      (gs₂.map CNOTGate.toMatrix).prod * (gs₁.map CNOTGate.toMatrix).prod := by
  induction gs₁ with
  | nil => simp
  | cons g tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 : ∀ g₂ ∈ gs₂, g.Disjoint g₂ := hall g (List.mem_cons_self ..)
    have h2 : ∀ g₁ ∈ tl, ∀ g₂ ∈ gs₂, g₁.Disjoint g₂ :=
      fun g₁ hg₁ ↦ hall g₁ (List.mem_cons_of_mem _ hg₁)
    calc (g.toMatrix * (tl.map CNOTGate.toMatrix).prod) * (gs₂.map CNOTGate.toMatrix).prod
        = g.toMatrix * ((tl.map CNOTGate.toMatrix).prod * (gs₂.map CNOTGate.toMatrix).prod) :=
          Matrix.mul_assoc ..
      _ = g.toMatrix * ((gs₂.map CNOTGate.toMatrix).prod * (tl.map CNOTGate.toMatrix).prod) := by
          rw [ih h2]
      _ = (g.toMatrix * (gs₂.map CNOTGate.toMatrix).prod) * (tl.map CNOTGate.toMatrix).prod :=
          (Matrix.mul_assoc ..).symm
      _ = ((gs₂.map CNOTGate.toMatrix).prod * g.toMatrix) * (tl.map CNOTGate.toMatrix).prod := by
          rw [commute_prod_of_forall_disjoint g gs₂ h1]
      _ = (gs₂.map CNOTGate.toMatrix).prod * (g.toMatrix * (tl.map CNOTGate.toMatrix).prod) :=
          Matrix.mul_assoc ..

/-- Support-disjoint layers commute as matrices. -/
theorem commute_toMatrix_of_disjoint [Fintype V] [DecidableEq V] {L₁ L₂ : CNOTLayer G}
    (h : Disjoint L₁.support L₂.support) :
    L₁.toMatrix * L₂.toMatrix = L₂.toMatrix * L₁.toMatrix := by
  refine commute_prods_of_forall_disjoint L₁.gates L₂.gates fun g₁ hg₁ g₂ hg₂ ↦ ?_
  rw [CNOTGate.disjoint_iff_support]
  exact h.mono (gate_support_subset_layer hg₁) (gate_support_subset_layer hg₂)

/-- Push a depth-1 layer forward along an injective graph homomorphism. -/
def mapHom (f : G →g H) (hf : Function.Injective f) (L : CNOTLayer G) : CNOTLayer H where
  gates := L.gates.map (CNOTGate.mapHom f)
  pairwise_disjoint := by
    rw [List.pairwise_map]
    exact L.pairwise_disjoint.imp (fun h ↦ CNOTGate.disjoint_mapHom hf h)

theorem support_mapHom (f : G →g H) (hf : Function.Injective f) (L : CNOTLayer G) :
    (L.mapHom f hf).support = f '' L.support := by
  ext w
  simp only [mem_support_iff, mapHom, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
    rcases h with rfl | rfl
    · exact ⟨g.ctrl, ⟨g, hg, Or.inl rfl⟩, rfl⟩
    · exact ⟨g.tgt, ⟨g, hg, Or.inr rfl⟩, rfl⟩
  · rintro ⟨v, ⟨g, hg, hv⟩, rfl⟩
    refine ⟨g.mapHom f, ⟨g, hg, rfl⟩, ?_⟩
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem support_mapHom_subset_range (f : G →g H) (hf : Function.Injective f) (L : CNOTLayer G) :
    (L.mapHom f hf).support ⊆ Set.range f := by
  rw [support_mapHom]
  exact Set.image_subset_range f L.support

/-- Action of a pushed-forward layer on rows in `Set.range f`. -/
theorem mapHom_toMatrix_mul_apply_image [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {α : Type*} (f : G →g H) (hf : Function.Injective f) (L : CNOTLayer G)
    (A : Matrix W α (ZMod 2)) (v : V) (c : α) :
    ((L.mapHom f hf).toMatrix * A) (f v) c =
      (L.toMatrix * A.submatrix f id) v c := by
  by_cases h : ∃ g ∈ L.gates, v = g.tgt
  · rcases h with ⟨g, hg, rfl⟩
    have hg' : g.mapHom f ∈ (L.mapHom f hf).gates := List.mem_map_of_mem hg
    have hL1 := toMatrix_mul_apply_of_mem (L.mapHom f hf) A hg' c
    have hL2 := toMatrix_mul_apply_of_mem L (A.submatrix f id) hg c
    simpa [CNOTGate.mapHom] using hL1.trans hL2.symm
  · push Not at h
    have h1 : ∀ g' ∈ (L.mapHom f hf).gates, f v ≠ g'.tgt := by
      intro g' hg' heq
      rw [mapHom, List.mem_map] at hg'
      rcases hg' with ⟨g, hg, rfl⟩
      exact h g hg (hf heq)
    rw [toMatrix_mul_apply_of_not_tgt (L.mapHom f hf) A (f v) c h1,
        toMatrix_mul_apply_of_not_tgt L (A.submatrix f id) v c h]
    rfl

/-- Action of a pushed-forward layer on rows outside `Set.range f`: those rows are unchanged. -/
theorem mapHom_toMatrix_mul_apply_of_not_mem_range [Fintype W] [DecidableEq W]
    {α : Type*} (f : G →g H) (hf : Function.Injective f)
    (L : CNOTLayer G) (A : Matrix W α (ZMod 2)) {w : W} (hw : w ∉ Set.range f) (c : α) :
    ((L.mapHom f hf).toMatrix * A) w c = A w c := by
  apply toMatrix_mul_apply_of_not_tgt
  intro g' hg' heq
  rw [mapHom, List.mem_map] at hg'
  rcases hg' with ⟨g, _, rfl⟩
  exact hw ⟨g.tgt, heq.symm⟩

/-- Transport a depth-1 layer across a subgraph inclusion `G ≤ G'`. -/
def ofLE {G' : SimpleGraph V} (h : G ≤ G') (L : CNOTLayer G) : CNOTLayer G' where
  gates := L.gates.map (CNOTGate.ofLE h)
  pairwise_disjoint := by
    rw [List.pairwise_map]
    exact L.pairwise_disjoint.imp (fun hg ↦ hg)

theorem toMatrix_ofLE [Fintype V] [DecidableEq V] {G' : SimpleGraph V} (h : G ≤ G')
    (L : CNOTLayer G) : (L.ofLE h).toMatrix = L.toMatrix := by
  simp only [ofLE, toMatrix, List.map_map]
  rfl

end CNOTLayer

/-- A layered CNOT circuit on `G`: a sequence of depth-1 parallel layers executed from head to
tail. Its depth is `layers.length`. -/
@[ext]
structure CNOTCircuit {V : Type*} (G : SimpleGraph V) where
  /-- Sequence of depth-1 parallel CNOT layers executed from head to tail. -/
  layers : List (CNOTLayer G)

namespace CNOTCircuit

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The depth (number of time steps) of a layered CNOT circuit. -/
def depth (C : CNOTCircuit G) : ℕ :=
  C.layers.length

/-- The empty circuit of depth `0`. -/
def empty : CNOTCircuit G :=
  ⟨[]⟩

/-- A depth-1 circuit consisting of a single layer. -/
def singleLayer (L : CNOTLayer G) : CNOTCircuit G :=
  ⟨[L]⟩

/-- A depth-1 circuit consisting of a single CNOT gate. -/
def singleGate (g : CNOTGate G) : CNOTCircuit G :=
  ⟨[CNOTLayer.singleton g]⟩

/-- Sequential composition: execute `C`, then execute `D`. -/
def append (C D : CNOTCircuit G) : CNOTCircuit G :=
  ⟨C.layers ++ D.layers⟩

/-- Reverse the order of layers in a circuit. -/
def reverse (C : CNOTCircuit G) : CNOTCircuit G :=
  ⟨C.layers.reverse⟩

theorem depth_empty : (empty : CNOTCircuit G).depth = 0 := by
  rfl

theorem depth_nil : (⟨[]⟩ : CNOTCircuit G).depth = 0 := by
  rfl

theorem depth_cons (L : CNOTLayer G) (ls : List (CNOTLayer G)) :
    (⟨L :: ls⟩ : CNOTCircuit G).depth = (⟨ls⟩ : CNOTCircuit G).depth + 1 := by
  rfl

theorem depth_singleLayer (L : CNOTLayer G) : (singleLayer L).depth = 1 := by
  rfl

theorem depth_singleGate (g : CNOTGate G) : (singleGate g).depth = 1 := by
  rfl

theorem depth_append (C D : CNOTCircuit G) : (C.append D).depth = C.depth + D.depth :=
  List.length_append

theorem depth_reverse (C : CNOTCircuit G) : C.reverse.depth = C.depth :=
  List.length_reverse

/-- The linear reversible matrix over `ZMod 2` computed by executing the layers of `C` in order
from head to tail (`(C.append D).toMatrix = D.toMatrix * C.toMatrix`). -/
def toMatrix [Fintype V] [DecidableEq V] (C : CNOTCircuit G) : Matrix V V (ZMod 2) :=
  (C.layers.reverse.map CNOTLayer.toMatrix).prod

theorem toMatrix_empty [Fintype V] [DecidableEq V] :
    (empty : CNOTCircuit G).toMatrix = 1 := by
  rfl

theorem toMatrix_nil [Fintype V] [DecidableEq V] :
    (⟨[]⟩ : CNOTCircuit G).toMatrix = 1 := by
  rfl

theorem toMatrix_singleLayer [Fintype V] [DecidableEq V] (L : CNOTLayer G) :
    (singleLayer L).toMatrix = L.toMatrix := by
  simp [toMatrix, singleLayer]

theorem toMatrix_singleGate [Fintype V] [DecidableEq V] (g : CNOTGate G) :
    (singleGate g).toMatrix = g.toMatrix := by
  simp [toMatrix, singleGate, CNOTLayer.toMatrix_singleton]

theorem toMatrix_append [Fintype V] [DecidableEq V] (C D : CNOTCircuit G) :
    (C.append D).toMatrix = D.toMatrix * C.toMatrix := by
  simp [toMatrix, append]

theorem toMatrix_cons [Fintype V] [DecidableEq V] (L : CNOTLayer G) (ls : List (CNOTLayer G)) :
    (⟨L :: ls⟩ : CNOTCircuit G).toMatrix = (⟨ls⟩ : CNOTCircuit G).toMatrix * L.toMatrix := by
  simp [toMatrix]

/-- Reversing a CNOT circuit computes its inverse matrix over `ZMod 2`. -/
theorem toMatrix_reverse_mul_self [Fintype V] [DecidableEq V] (C : CNOTCircuit G) :
    C.reverse.toMatrix * C.toMatrix = 1 := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => simp [toMatrix, reverse]
  | cons L tl ih =>
    have hrev : (⟨L :: tl⟩ : CNOTCircuit G).reverse =
        (⟨tl⟩ : CNOTCircuit G).reverse.append (singleLayer L) := by
      simp [reverse, append, singleLayer]
    rw [hrev, toMatrix_append, toMatrix_singleLayer, toMatrix_cons]
    calc (L.toMatrix * (⟨tl⟩ : CNOTCircuit G).reverse.toMatrix) *
          ((⟨tl⟩ : CNOTCircuit G).toMatrix * L.toMatrix)
        = L.toMatrix * (((⟨tl⟩ : CNOTCircuit G).reverse.toMatrix *
            (⟨tl⟩ : CNOTCircuit G).toMatrix) * L.toMatrix) := by simp [Matrix.mul_assoc]
      _ = L.toMatrix * L.toMatrix := by rw [ih, one_mul]
      _ = 1 := L.toMatrix_mul_self

theorem toMatrix_mul_reverse [Fintype V] [DecidableEq V] (C : CNOTCircuit G) :
    C.toMatrix * C.reverse.toMatrix = 1 := by
  have h := toMatrix_reverse_mul_self C.reverse
  have hrr : C.reverse.reverse = C := by
    rcases C with ⟨ls⟩
    simp [reverse]
  rwa [hrr] at h

/-- Every CNOT circuit implements an invertible matrix over `ZMod 2`. -/
theorem isUnit_toMatrix [Fintype V] [DecidableEq V] (C : CNOTCircuit G) : IsUnit C.toMatrix :=
  ⟨⟨C.toMatrix, C.reverse.toMatrix, C.toMatrix_mul_reverse, C.toMatrix_reverse_mul_self⟩, rfl⟩

/-- The set of qubits touched by any layer of `C`. -/
def support (C : CNOTCircuit G) : Set V :=
  ⋃ L ∈ C.layers, L.support

theorem support_empty : (empty : CNOTCircuit G).support = ∅ := by
  simp [support, empty]

theorem support_singleLayer (L : CNOTLayer G) : (singleLayer L).support = L.support := by
  simp [support, singleLayer]

theorem support_singleGate (g : CNOTGate G) : (singleGate g).support = g.support := by
  simp [support, singleGate, CNOTLayer.support_singleton]

theorem support_cons (L : CNOTLayer G) (ls : List (CNOTLayer G)) :
    (⟨L :: ls⟩ : CNOTCircuit G).support = L.support ∪ (⟨ls⟩ : CNOTCircuit G).support := by
  simp [support]

theorem support_append (C D : CNOTCircuit G) :
    (C.append D).support = C.support ∪ D.support := by
  ext v
  simp only [support, append, List.mem_append, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨L, hL | hL, hv⟩
    · exact Or.inl ⟨L, hL, hv⟩
    · exact Or.inr ⟨L, hL, hv⟩
  · rintro (⟨L, hL, hv⟩ | ⟨L, hL, hv⟩)
    · exact ⟨L, Or.inl hL, hv⟩
    · exact ⟨L, Or.inr hL, hv⟩

theorem support_reverse (C : CNOTCircuit G) : C.reverse.support = C.support := by
  ext v
  simp [support, reverse]

private theorem layer_support_subset_cons (L : CNOTLayer G) (ls : List (CNOTLayer G)) :
    L.support ⊆ ⋃ L' ∈ L :: ls, L'.support := fun _ hv ↦
  Set.mem_iUnion₂.mpr ⟨L, List.mem_cons_self .., hv⟩

private theorem tail_support_subset_cons (L : CNOTLayer G) (ls : List (CNOTLayer G)) :
    (⋃ L' ∈ ls, L'.support) ⊆ ⋃ L' ∈ L :: ls, L'.support := fun _ hv ↦ by
  rcases Set.mem_iUnion₂.mp hv with ⟨L', hL', hv'⟩
  exact Set.mem_iUnion₂.mpr ⟨L', List.mem_cons_of_mem _ hL', hv'⟩

private def zipLayers : (ls₁ ls₂ : List (CNOTLayer G)) →
    Disjoint (⋃ L ∈ ls₁, L.support) (⋃ L ∈ ls₂, L.support) → List (CNOTLayer G)
  | [], ls₂, _ => ls₂
  | ls₁, [], _ => ls₁
  | L₁ :: ls₁, L₂ :: ls₂, h =>
    have hL : Disjoint L₁.support L₂.support :=
      h.mono (layer_support_subset_cons L₁ ls₁) (layer_support_subset_cons L₂ ls₂)
    have htl : Disjoint (⋃ L ∈ ls₁, L.support) (⋃ L ∈ ls₂, L.support) :=
      h.mono (tail_support_subset_cons L₁ ls₁) (tail_support_subset_cons L₂ ls₂)
    L₁.merge L₂ hL :: zipLayers ls₁ ls₂ htl

private theorem length_zipLayers (ls₁ ls₂ : List (CNOTLayer G))
    (h : Disjoint (⋃ L ∈ ls₁, L.support) (⋃ L ∈ ls₂, L.support)) :
    (zipLayers ls₁ ls₂ h).length = max ls₁.length ls₂.length := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ ls₂ =>
      simp [zipLayers, ih, Nat.succ_max_succ]

private theorem support_zipLayers (ls₁ ls₂ : List (CNOTLayer G))
    (h : Disjoint (⋃ L ∈ ls₁, L.support) (⋃ L ∈ ls₂, L.support)) :
    (⋃ L ∈ zipLayers ls₁ ls₂ h, L.support) =
      (⋃ L ∈ ls₁, L.support) ∪ (⋃ L ∈ ls₂, L.support) := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ ls₂ =>
      simp only [zipLayers, List.mem_cons, Set.iUnion_iUnion_eq_or_left,
        CNOTLayer.support_merge, ih]
      ext v
      simp only [Set.mem_union]
      tauto

private theorem commute_layer_list_of_disjoint [Fintype V] [DecidableEq V]
    {L : CNOTLayer G} {ls : List (CNOTLayer G)}
    (h : Disjoint L.support (⋃ L' ∈ ls, L'.support)) :
    L.toMatrix * (⟨ls⟩ : CNOTCircuit G).toMatrix =
      (⟨ls⟩ : CNOTCircuit G).toMatrix * L.toMatrix := by
  induction ls with
  | nil => simp [toMatrix]
  | cons L' tl ih =>
    rw [toMatrix_cons]
    have hL : Disjoint L.support L'.support := h.mono le_rfl (layer_support_subset_cons L' tl)
    have htl : Disjoint L.support (⋃ L'' ∈ tl, L''.support) :=
      h.mono le_rfl (tail_support_subset_cons L' tl)
    calc L.toMatrix * ((⟨tl⟩ : CNOTCircuit G).toMatrix * L'.toMatrix)
        = (L.toMatrix * (⟨tl⟩ : CNOTCircuit G).toMatrix) * L'.toMatrix := (Matrix.mul_assoc ..).symm
      _ = ((⟨tl⟩ : CNOTCircuit G).toMatrix * L.toMatrix) * L'.toMatrix := by rw [ih htl]
      _ = (⟨tl⟩ : CNOTCircuit G).toMatrix * (L.toMatrix * L'.toMatrix) := Matrix.mul_assoc ..
      _ = (⟨tl⟩ : CNOTCircuit G).toMatrix * (L'.toMatrix * L.toMatrix) := by
          rw [CNOTLayer.commute_toMatrix_of_disjoint hL]
      _ = ((⟨tl⟩ : CNOTCircuit G).toMatrix * L'.toMatrix) * L.toMatrix := (Matrix.mul_assoc ..).symm

/-- Support-disjoint circuits commute as matrices. -/
theorem commute_toMatrix_of_disjoint [Fintype V] [DecidableEq V]
    {C₁ C₂ : CNOTCircuit G} (h : Disjoint C₁.support C₂.support) :
    C₁.toMatrix * C₂.toMatrix = C₂.toMatrix * C₁.toMatrix := by
  rcases C₁ with ⟨ls₁⟩
  rcases C₂ with ⟨ls₂⟩
  induction ls₁ with
  | nil => simp [toMatrix]
  | cons L₁ tl₁ ih =>
    rw [toMatrix_cons]
    have hL : Disjoint L₁.support (⋃ L ∈ ls₂, L.support) :=
      h.mono (layer_support_subset_cons L₁ tl₁) le_rfl
    have htl : Disjoint (⟨tl₁⟩ : CNOTCircuit G).support (⟨ls₂⟩ : CNOTCircuit G).support :=
      h.mono (tail_support_subset_cons L₁ tl₁) le_rfl
    calc (⟨tl₁⟩ : CNOTCircuit G).toMatrix * L₁.toMatrix * (⟨ls₂⟩ : CNOTCircuit G).toMatrix
        = (⟨tl₁⟩ : CNOTCircuit G).toMatrix *
            (L₁.toMatrix * (⟨ls₂⟩ : CNOTCircuit G).toMatrix) := Matrix.mul_assoc ..
      _ = (⟨tl₁⟩ : CNOTCircuit G).toMatrix *
            ((⟨ls₂⟩ : CNOTCircuit G).toMatrix * L₁.toMatrix) := by
          rw [commute_layer_list_of_disjoint hL]
      _ = ((⟨tl₁⟩ : CNOTCircuit G).toMatrix * (⟨ls₂⟩ : CNOTCircuit G).toMatrix) * L₁.toMatrix :=
          (Matrix.mul_assoc ..).symm
      _ = ((⟨ls₂⟩ : CNOTCircuit G).toMatrix * (⟨tl₁⟩ : CNOTCircuit G).toMatrix) * L₁.toMatrix := by
          rw [ih htl]
      _ = (⟨ls₂⟩ : CNOTCircuit G).toMatrix *
            ((⟨tl₁⟩ : CNOTCircuit G).toMatrix * L₁.toMatrix) := Matrix.mul_assoc ..

private theorem toMatrix_zipLayers [Fintype V] [DecidableEq V] (ls₁ ls₂ : List (CNOTLayer G))
    (h : Disjoint (⋃ L ∈ ls₁, L.support) (⋃ L ∈ ls₂, L.support)) :
    (⟨zipLayers ls₁ ls₂ h⟩ : CNOTCircuit G).toMatrix =
      (⟨ls₁⟩ : CNOTCircuit G).toMatrix * (⟨ls₂⟩ : CNOTCircuit G).toMatrix := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers, toMatrix]
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers, toMatrix]
    | cons L₂ ls₂ =>
      simp only [zipLayers]
      rw [toMatrix_cons, toMatrix_cons, toMatrix_cons, CNOTLayer.toMatrix_merge, ih]
      have hL12 : Disjoint L₁.support (⋃ L ∈ ls₂, L.support) :=
        h.mono (layer_support_subset_cons L₁ ls₁) (tail_support_subset_cons L₂ ls₂)
      calc ((⟨ls₁⟩ : CNOTCircuit G).toMatrix * (⟨ls₂⟩ : CNOTCircuit G).toMatrix) *
            (L₁.toMatrix * L₂.toMatrix)
          = (⟨ls₁⟩ : CNOTCircuit G).toMatrix *
              (((⟨ls₂⟩ : CNOTCircuit G).toMatrix * L₁.toMatrix) * L₂.toMatrix) := by
            simp [Matrix.mul_assoc]
        _ = (⟨ls₁⟩ : CNOTCircuit G).toMatrix *
              ((L₁.toMatrix * (⟨ls₂⟩ : CNOTCircuit G).toMatrix) * L₂.toMatrix) := by
            rw [← commute_layer_list_of_disjoint hL12]
        _ = ((⟨ls₁⟩ : CNOTCircuit G).toMatrix * L₁.toMatrix) *
              ((⟨ls₂⟩ : CNOTCircuit G).toMatrix * L₂.toMatrix) := by
            simp [Matrix.mul_assoc]

/-- Execute two support-disjoint circuits in parallel in depth `max C₁.depth C₂.depth`. -/
def parallel (C₁ C₂ : CNOTCircuit G) (h : Disjoint C₁.support C₂.support) : CNOTCircuit G :=
  ⟨zipLayers C₁.layers C₂.layers h⟩

theorem depth_parallel (C₁ C₂ : CNOTCircuit G) (h : Disjoint C₁.support C₂.support) :
    (parallel C₁ C₂ h).depth = max C₁.depth C₂.depth :=
  length_zipLayers C₁.layers C₂.layers h

theorem support_parallel (C₁ C₂ : CNOTCircuit G) (h : Disjoint C₁.support C₂.support) :
    (parallel C₁ C₂ h).support = C₁.support ∪ C₂.support :=
  support_zipLayers C₁.layers C₂.layers h

theorem toMatrix_parallel [Fintype V] [DecidableEq V] (C₁ C₂ : CNOTCircuit G)
    (h : Disjoint C₁.support C₂.support) :
    (parallel C₁ C₂ h).toMatrix = C₁.toMatrix * C₂.toMatrix :=
  toMatrix_zipLayers C₁.layers C₂.layers h

private def parallelListAux : (Cs : List (CNOTCircuit G)) →
    Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support) →
    { R : CNOTCircuit G // R.support = ⋃ C ∈ Cs, C.support }
  | [], _ => ⟨empty, by simp [support_empty]⟩
  | C :: Cs, h =>
    have hhead : ∀ C' ∈ Cs, Disjoint C.support C'.support := (List.pairwise_cons.mp h).1
    have hpd : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support) :=
      (List.pairwise_cons.mp h).2
    let recRes := parallelListAux Cs hpd
    have hdisj : Disjoint C.support recRes.1.support := by
      rw [recRes.2, Set.disjoint_iUnion₂_right]
      exact hhead
    ⟨parallel C recRes.1 hdisj, by
      rw [support_parallel, recRes.2]
      ext v
      simp [Set.mem_iUnion]⟩

/-- Execute a list of pairwise support-disjoint circuits in parallel. -/
def parallelList (Cs : List (CNOTCircuit G))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support)) : CNOTCircuit G :=
  (parallelListAux Cs h).1

theorem support_parallelList (Cs : List (CNOTCircuit G))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support)) :
    (parallelList Cs h).support = ⋃ C ∈ Cs, C.support :=
  (parallelListAux Cs h).2

theorem depth_parallelList_le (Cs : List (CNOTCircuit G))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support)) (d : ℕ)
    (hd : ∀ C ∈ Cs, C.depth ≤ d) :
    (parallelList Cs h).depth ≤ d := by
  induction Cs with
  | nil => simp [parallelList, parallelListAux, depth_empty]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, depth_parallel]
    exact max_le (hd C (List.mem_cons_self ..))
      (ih (List.pairwise_cons.mp h).2 fun C' hC' ↦ hd C' (List.mem_cons_of_mem _ hC'))

theorem toMatrix_parallelList [Fintype V] [DecidableEq V] (Cs : List (CNOTCircuit G))
    (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support)) :
    (parallelList Cs h).toMatrix = (Cs.map CNOTCircuit.toMatrix).prod := by
  induction Cs with
  | nil => simp [parallelList, parallelListAux, toMatrix_empty]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, toMatrix_parallel, List.map_cons, List.prod_cons]
    exact congrArg (C.toMatrix * ·) (ih (List.pairwise_cons.mp h).2)

/-- If a qubit `v` lies outside `C.support`, then `C` leaves row `v` unchanged. -/
theorem toMatrix_mul_apply_of_not_mem_support [Fintype V] [DecidableEq V] {α : Type*}
    (C : CNOTCircuit G) (A : Matrix V α (ZMod 2)) {v : V} (hv : v ∉ C.support) (c : α) :
    (C.toMatrix * A) v c = A v c := by
  rcases C with ⟨ls⟩
  induction ls generalizing A with
  | nil => simp [toMatrix]
  | cons L tl ih =>
    rw [toMatrix_cons, Matrix.mul_assoc]
    have hL : v ∉ L.support := fun h ↦ hv (layer_support_subset_cons L tl h)
    have htl : v ∉ (⟨tl⟩ : CNOTCircuit G).support := fun h ↦ hv (tail_support_subset_cons L tl h)
    rw [ih (L.toMatrix * A) htl]
    exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A v c fun g hg heq ↦
      hL (CNOTLayer.mem_support_iff.mpr ⟨g, hg, Or.inr heq⟩)

private theorem layer_mul_eq_of_eq_on_support [Fintype V] [DecidableEq V] {α : Type*}
    (L : CNOTLayer G) {A B : Matrix V α (ZMod 2)} (c : α)
    (hS : ∀ u ∈ L.support, A u c = B u c) {v : V} (hv : A v c = B v c) :
    (L.toMatrix * A) v c = (L.toMatrix * B) v c := by
  by_cases ht : ∃ g ∈ L.gates, v = g.tgt
  · rcases ht with ⟨g, hg, rfl⟩
    rw [CNOTLayer.toMatrix_mul_apply_of_mem L A hg c, CNOTLayer.toMatrix_mul_apply_of_mem L B hg c]
    have h1 : A g.tgt c = B g.tgt c := hS g.tgt (CNOTLayer.mem_support_iff.mpr ⟨g, hg, Or.inr rfl⟩)
    have h2 : A g.ctrl c = B g.ctrl c :=
      hS g.ctrl (CNOTLayer.mem_support_iff.mpr ⟨g, hg, Or.inl rfl⟩)
    rw [h1, h2]
  · push Not at ht
    rw [CNOTLayer.toMatrix_mul_apply_of_not_tgt L A v c ht,
        CNOTLayer.toMatrix_mul_apply_of_not_tgt L B v c ht, hv]

/-- If `A` and `B` agree in column `c` on `C.support ∪ {v}`, then `C.toMatrix * A` and
`C.toMatrix * B` agree at `(v, c)`. -/
theorem toMatrix_mul_eq_of_eq_on_support [Fintype V] [DecidableEq V] {α : Type*}
    (C : CNOTCircuit G) {A B : Matrix V α (ZMod 2)} (c : α)
    (hS : ∀ u ∈ C.support, A u c = B u c) {v : V} (hv : A v c = B v c) :
    (C.toMatrix * A) v c = (C.toMatrix * B) v c := by
  rcases C with ⟨ls⟩
  induction ls generalizing A B with
  | nil => simpa [toMatrix] using hv
  | cons L tl ih =>
    rw [toMatrix_cons, Matrix.mul_assoc, Matrix.mul_assoc]
    have hL_sub : L.support ⊆ (⟨L :: tl⟩ : CNOTCircuit G).support := layer_support_subset_cons L tl
    have htl_sub : (⟨tl⟩ : CNOTCircuit G).support ⊆ (⟨L :: tl⟩ : CNOTCircuit G).support :=
      tail_support_subset_cons L tl
    have hS_L : ∀ u ∈ L.support, A u c = B u c := fun u hu ↦ hS u (hL_sub hu)
    refine ih (layer_mul_eq_of_eq_on_support L c hS_L hv)
      (fun u hu ↦ layer_mul_eq_of_eq_on_support L c hS_L (hS u (htl_sub hu)))

/-- Action of a parallel composition of support-disjoint circuits on a row `v` that lies outside
the support of all circuits other than `C₀ ∈ Cs`: it agrees with `C₀` alone. -/
theorem toMatrix_parallelList_mul_apply_of_mem [Fintype V] [DecidableEq V] {α : Type*}
    (Cs : List (CNOTCircuit G)) (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support))
    (A : Matrix V α (ZMod 2)) {C₀ : CNOTCircuit G} (hmem : C₀ ∈ Cs) {v : V} (c : α)
    (hdisj : ∀ C ∈ Cs, C ≠ C₀ → v ∉ C.support) :
    ((parallelList Cs h).toMatrix * A) v c = (C₀.toMatrix * A) v c := by
  rw [toMatrix_parallelList]
  induction Cs generalizing A with
  | nil => cases hmem
  | cons C tl ih =>
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · have hrest : ∀ u ∈ C₀.support, ((tl.map CNOTCircuit.toMatrix).prod * A) u c = A u c := by
        intro u hu
        rw [← toMatrix_parallelList tl h.2]
        refine toMatrix_mul_apply_of_not_mem_support (parallelList tl h.2) A ?_ c
        rw [support_parallelList]
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro C' hC' hu'
        exact Set.disjoint_left.mp (h.1 C' hC') hu hu'
      have hv_rest : ((tl.map CNOTCircuit.toMatrix).prod * A) v c = A v c := by
        rw [← toMatrix_parallelList tl h.2]
        refine toMatrix_mul_apply_of_not_mem_support (parallelList tl h.2) A ?_ c
        rw [support_parallelList]
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro C' hC' hv'
        by_cases heq : C' = C₀
        · subst heq
          exact Set.disjoint_left.mp (h.1 C' hC') hv' hv'
        · exact hdisj C' (List.mem_cons_of_mem _ hC') heq hv'
      exact toMatrix_mul_eq_of_eq_on_support C₀ c hrest hv_rest
    · have hvC : v ∉ C.support := by
        by_cases heq : C = C₀
        · subst heq
          intro hv'
          exact Set.disjoint_left.mp (h.1 C hmem_tl) hv' hv'
        · exact hdisj C (List.mem_cons_self ..) heq
      rw [toMatrix_mul_apply_of_not_mem_support C _ hvC c]
      exact ih h.2 A hmem_tl fun C' hC' hne ↦ hdisj C' (List.mem_cons_of_mem _ hC') hne

/-- Action of a parallel composition on a row `v` outside the support of every component circuit. -/
theorem toMatrix_parallelList_mul_apply_of_not_mem [Fintype V] [DecidableEq V] {α : Type*}
    (Cs : List (CNOTCircuit G)) (h : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support))
    (A : Matrix V α (ZMod 2)) {v : V} (c : α) (hv : ∀ C ∈ Cs, v ∉ C.support) :
    ((parallelList Cs h).toMatrix * A) v c = A v c := by
  refine toMatrix_mul_apply_of_not_mem_support (parallelList Cs h) A ?_ c
  rw [support_parallelList]
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
  exact hv

/-- Push a layered circuit forward along an injective graph homomorphism. -/
def mapHom (f : G →g H) (hf : Function.Injective f) (C : CNOTCircuit G) : CNOTCircuit H :=
  ⟨C.layers.map (CNOTLayer.mapHom f hf)⟩

theorem depth_mapHom (f : G →g H) (hf : Function.Injective f) (C : CNOTCircuit G) :
    (C.mapHom f hf).depth = C.depth :=
  List.length_map _

theorem support_mapHom (f : G →g H) (hf : Function.Injective f) (C : CNOTCircuit G) :
    (C.mapHom f hf).support = f '' C.support := by
  ext w
  simp only [support, mapHom, List.mem_map, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, hw⟩
    rw [CNOTLayer.support_mapHom] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact ⟨v, ⟨L, hL, hv⟩, rfl⟩
  · rintro ⟨v, ⟨L, hL, hv⟩, rfl⟩
    refine ⟨L.mapHom f hf, ⟨L, hL, rfl⟩, ?_⟩
    rw [CNOTLayer.support_mapHom]
    exact ⟨v, hv, rfl⟩

theorem support_mapHom_subset_range (f : G →g H) (hf : Function.Injective f) (C : CNOTCircuit G) :
    (C.mapHom f hf).support ⊆ Set.range f := by
  rw [support_mapHom]
  exact Set.image_subset_range f C.support

/-- Action of a pushed-forward circuit on rows in `Set.range f`. -/
theorem mapHom_toMatrix_mul_apply_image [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {α : Type*} (f : G →g H) (hf : Function.Injective f) (C : CNOTCircuit G)
    (A : Matrix W α (ZMod 2)) (v : V) (c : α) :
    ((C.mapHom f hf).toMatrix * A) (f v) c = (C.toMatrix * A.submatrix f id) v c := by
  rcases C with ⟨ls⟩
  induction ls generalizing A with
  | nil => simp [mapHom, toMatrix]
  | cons L tl ih =>
    have hcons : mapHom f hf ⟨L :: tl⟩ = ⟨L.mapHom f hf :: (mapHom f hf ⟨tl⟩).layers⟩ := rfl
    rw [hcons, toMatrix_cons, toMatrix_cons, Matrix.mul_assoc, Matrix.mul_assoc]
    have hrec := ih ((L.mapHom f hf).toMatrix * A)
    have hsub : ((L.mapHom f hf).toMatrix * A).submatrix f id =
        L.toMatrix * A.submatrix f id := by
      ext u d
      exact CNOTLayer.mapHom_toMatrix_mul_apply_image f hf L A u d
    rw [hsub] at hrec
    exact hrec

/-- Action of a pushed-forward circuit on rows outside `Set.range f`: those rows are unchanged. -/
theorem mapHom_toMatrix_mul_apply_of_not_mem_range [Fintype W] [DecidableEq W]
    {α : Type*} (f : G →g H) (hf : Function.Injective f)
    (C : CNOTCircuit G) (A : Matrix W α (ZMod 2)) {w : W} (hw : w ∉ Set.range f) (c : α) :
    ((C.mapHom f hf).toMatrix * A) w c = A w c := by
  rcases C with ⟨ls⟩
  induction ls generalizing A with
  | nil => simp [mapHom, toMatrix]
  | cons L tl ih =>
    have hcons : mapHom f hf ⟨L :: tl⟩ = ⟨L.mapHom f hf :: (mapHom f hf ⟨tl⟩).layers⟩ := rfl
    rw [hcons, toMatrix_cons, Matrix.mul_assoc]
    have hrec := ih ((L.mapHom f hf).toMatrix * A)
    rw [CNOTLayer.mapHom_toMatrix_mul_apply_of_not_mem_range f hf L A hw c] at hrec
    exact hrec

/-- Transport a layered circuit across a graph isomorphism `G ≃g H`. -/
def mapIso (e : G ≃g H) (C : CNOTCircuit G) : CNOTCircuit H :=
  C.mapHom e.toHom e.injective

theorem depth_mapIso (e : G ≃g H) (C : CNOTCircuit G) :
    (C.mapIso e).depth = C.depth :=
  depth_mapHom _ _ _

theorem toMatrix_mapIso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : G ≃g H) (C : CNOTCircuit G) :
    (C.mapIso e).toMatrix = Matrix.reindex e.toEquiv e.toEquiv C.toMatrix := by
  ext w₁ w₂
  obtain ⟨v₁, rfl⟩ := e.surjective w₁
  obtain ⟨v₂, rfl⟩ := e.surjective w₂
  have h := mapHom_toMatrix_mul_apply_image e.toHom e.injective C
    (1 : Matrix W W (ZMod 2)) v₁ (e v₂)
  rw [mul_one] at h
  change (C.mapHom e.toHom e.injective).toMatrix (e.toHom v₁) (e v₂) =
    Matrix.reindex e.toEquiv e.toEquiv C.toMatrix (e v₁) (e v₂)
  rw [h, Matrix.reindex_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single v₂]
  · change C.toMatrix v₁ v₂ * (if e v₂ = e v₂ then 1 else 0) =
      C.toMatrix (e.symm (e v₁)) (e.symm (e v₂))
    simp
  · intro b _ hb
    have hne : e b ≠ e v₂ := fun heq ↦ hb (e.injective heq)
    change C.toMatrix v₁ b * (if e b = e v₂ then 1 else 0) = 0
    simp [hne]
  · intro hv₂
    exact absurd (Finset.mem_univ v₂) hv₂

/-- Transport a layered circuit across a subgraph inclusion `G ≤ G'`. -/
def ofLE {G' : SimpleGraph V} (h : G ≤ G') (C : CNOTCircuit G) : CNOTCircuit G' :=
  ⟨C.layers.map (CNOTLayer.ofLE h)⟩

theorem depth_ofLE {G' : SimpleGraph V} (h : G ≤ G') (C : CNOTCircuit G) :
    (C.ofLE h).depth = C.depth :=
  List.length_map _

theorem toMatrix_ofLE [Fintype V] [DecidableEq V] {G' : SimpleGraph V} (h : G ≤ G')
    (C : CNOTCircuit G) : (C.ofLE h).toMatrix = C.toMatrix := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L tl ih =>
    simp only [ofLE, List.map_cons]
    rw [toMatrix_cons, toMatrix_cons, CNOTLayer.toMatrix_ofLE]
    exact congrArg (· * L.toMatrix) ih

end CNOTCircuit

/-! ## Synthesis Predicates -/

/-- A linear reversible operator `A` over `ZMod 2` can be synthesized on hardware connectivity
graph `G` in depth at most `d`. -/
def Synthesizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (A : Matrix V V (ZMod 2)) : Prop :=
  ∃ C : CNOTCircuit G, C.depth ≤ d ∧ C.toMatrix = A

theorem synthesizes_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    {A : Matrix V V (ZMod 2)} :
    Synthesizes G d A ↔ ∃ C : CNOTCircuit G, C.depth ≤ d ∧ C.toMatrix = A :=
  Iff.rfl

section Synthesizes

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Synthesizing `A` in depth `≤ d` is equivalent to reducing `A` to the identity in depth `≤ d`
(Section 2.1, `main.tex:150-154`, Algorithm 1 line 622). -/
theorem synthesizes_iff_reduce {G : SimpleGraph V} {d : ℕ} {A : Matrix V V (ZMod 2)} :
    Synthesizes G d A ↔ ∃ C : CNOTCircuit G, C.depth ≤ d ∧ C.toMatrix * A = 1 := by
  constructor
  · rintro ⟨C, hlen, rfl⟩
    exact ⟨C.reverse, by simpa [CNOTCircuit.depth_reverse] using hlen, C.toMatrix_reverse_mul_self⟩
  · rintro ⟨C, hlen, hred⟩
    refine ⟨C.reverse, by simpa [CNOTCircuit.depth_reverse] using hlen, ?_⟩
    calc C.reverse.toMatrix
        = C.reverse.toMatrix * 1 := (mul_one _).symm
      _ = C.reverse.toMatrix * (C.toMatrix * A) := by rw [hred]
      _ = (C.reverse.toMatrix * C.toMatrix) * A := (Matrix.mul_assoc ..).symm
      _ = A := by rw [C.toMatrix_reverse_mul_self, one_mul]

theorem Synthesizes.mono_depth {G : SimpleGraph V} {d₁ d₂ : ℕ} {A : Matrix V V (ZMod 2)}
    (h : Synthesizes G d₁ A) (hd : d₁ ≤ d₂) : Synthesizes G d₂ A := by
  rcases h with ⟨C, hlen, hmat⟩
  exact ⟨C, hlen.trans hd, hmat⟩

theorem Synthesizes.mono_graph {G₁ G₂ : SimpleGraph V} {d : ℕ} {A : Matrix V V (ZMod 2)}
    (h : Synthesizes G₁ d A) (hG : G₁ ≤ G₂) : Synthesizes G₂ d A := by
  rcases h with ⟨C, hlen, hmat⟩
  exact ⟨C.ofLE hG, by simpa [CNOTCircuit.depth_ofLE] using hlen,
    by simpa [CNOTCircuit.toMatrix_ofLE] using hmat⟩

theorem Synthesizes.one (G : SimpleGraph V) : Synthesizes G 0 1 :=
  ⟨CNOTCircuit.empty, le_rfl, CNOTCircuit.toMatrix_empty⟩

theorem Synthesizes.mul {G : SimpleGraph V} {d₁ d₂ : ℕ} {A B : Matrix V V (ZMod 2)}
    (hA : Synthesizes G d₁ A) (hB : Synthesizes G d₂ B) :
    Synthesizes G (d₁ + d₂) (A * B) := by
  rcases hA with ⟨C₁, hlen₁, rfl⟩
  rcases hB with ⟨C₂, hlen₂, rfl⟩
  refine ⟨C₂.append C₁, ?_, CNOTCircuit.toMatrix_append C₂ C₁⟩
  rw [CNOTCircuit.depth_append]
  omega

theorem Synthesizes.iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ}
    {A : Matrix V V (ZMod 2)} (h : Synthesizes G d A) :
    Synthesizes H d (Matrix.reindex e.toEquiv e.toEquiv A) := by
  rcases h with ⟨C, hlen, rfl⟩
  exact ⟨C.mapIso e, by simpa [CNOTCircuit.depth_mapIso] using hlen, C.toMatrix_mapIso e⟩

theorem synthesizes_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ}
    (h : ∀ A : Matrix V V (ZMod 2), IsUnit A → Synthesizes G d A)
    (B : Matrix W W (ZMod 2)) (hB : IsUnit B) : Synthesizes H d B := by
  let A : Matrix V V (ZMod 2) := Matrix.reindex e.symm.toEquiv e.symm.toEquiv B
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det] at hB ⊢
    simpa [A] using hB
  have hsyn := (h A hA).iso e
  have hB_eq : Matrix.reindex e.toEquiv e.toEquiv A = B := by
    ext i j
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply]
    change B (e (e.symm i)) (e (e.symm j)) = B i j
    simp
  rwa [hB_eq] at hsyn

end Synthesizes

/-! ## Triangular Matrix Predicates and Exchange Matrix -/

/-- The `n × n` exchange matrix `J_n` with `1`s on the anti-diagonal (`i = j.rev`). -/
def exchangeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j.rev then 1 else 0

theorem exchangeMatrix_apply {n : ℕ} (i j : Fin n) :
    exchangeMatrix n i j = if i = j.rev then 1 else 0 := by
  rfl

theorem exchangeMatrix_mul_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) α (ZMod 2))
    (i : Fin n) (c : α) :
    (exchangeMatrix n * A) i c = A i.rev c := by
  simp only [Matrix.mul_apply, exchangeMatrix_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk
    have hne : i ≠ k.rev := fun heq ↦ hk (by simpa using congrArg Fin.rev heq.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_exchangeMatrix_apply {n : ℕ} {α : Type*} (A : Matrix α (Fin n) (ZMod 2))
    (r : α) (j : Fin n) :
    (A * exchangeMatrix n) r j = A r j.rev := by
  simp only [Matrix.mul_apply, exchangeMatrix_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem exchangeMatrix_mul_self (n : ℕ) : exchangeMatrix n * exchangeMatrix n = 1 := by
  ext i j
  rw [exchangeMatrix_mul_apply, exchangeMatrix_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.rev ≠ j.rev := fun heq ↦ h (Fin.rev_injective heq)
    simp [h, hne]

/-- A matrix `U : Matrix (Fin n) (Fin n) (ZMod 2)` is unit upper triangular: `U i j = 0` for
`j < i` and `U i i = 1`. -/
def IsUnitUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : Fin n, j < i → U i j = 0) ∧ ∀ i : Fin n, U i i = 1

theorem isUnitUpperTriangular_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} :
    IsUnitUpperTriangular U ↔ (∀ i j : Fin n, j < i → U i j = 0) ∧ ∀ i : Fin n, U i i = 1 :=
  Iff.rfl

/-- A matrix `L : Matrix (Fin n) (Fin n) (ZMod 2)` is unit lower triangular: `L i j = 0` for
`i < j` and `L i i = 1`. -/
def IsUnitLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : Fin n, i < j → L i j = 0) ∧ ∀ i : Fin n, L i i = 1

theorem isUnitLowerTriangular_iff {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)} :
    IsUnitLowerTriangular L ↔ (∀ i j : Fin n, i < j → L i j = 0) ∧ ∀ i : Fin n, L i i = 1 :=
  Iff.rfl

/-- A matrix `W : Matrix (Fin n) (Fin n) (ZMod 2)` is unit north-west triangular:
`W i j = 0` whenever `i.val + j.val > n - 1`, and `W i i.rev = 1` on the anti-diagonal
(Section 2.2, `main.tex:204`). -/
def IsUnitNWTriangular {n : ℕ} (W : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : Fin n, n - 1 < i.val + j.val → W i j = 0) ∧ ∀ i : Fin n, W i i.rev = 1

theorem isUnitNWTriangular_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod 2)} :
    IsUnitNWTriangular W ↔
      (∀ i j : Fin n, n - 1 < i.val + j.val → W i j = 0) ∧ ∀ i : Fin n, W i i.rev = 1 :=
  Iff.rfl

/-- Block upper triangular matrix on `m` blocks of size `p` with invertible diagonal blocks
(Section 3.1, `main.tex:473`). -/
def IsBlockUpperTriangular {m p : ℕ}
    (U : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) : Prop :=
  (∀ i j : Fin m, j < i → ∀ a b : Fin p, U (i, a) (j, b) = 0) ∧
    ∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ U (i, a) (i, b))

theorem isBlockUpperTriangular_iff {m p : ℕ}
    {U : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} :
    IsBlockUpperTriangular U ↔
      (∀ i j : Fin m, j < i → ∀ a b : Fin p, U (i, a) (j, b) = 0) ∧
        ∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ U (i, a) (i, b)) :=
  Iff.rfl

/-- Block north-west triangular matrix on `m` blocks of size `p` with invertible anti-diagonal
blocks (Section 3.1, `main.tex:489-538`). -/
def IsBlockNWTriangular {m p : ℕ}
    (W : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) : Prop :=
  (∀ i j : Fin m, m - 1 < i.val + j.val → ∀ a b : Fin p, W (i, a) (j, b) = 0) ∧
    ∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ W (i, a) (i.rev, b))

theorem isBlockNWTriangular_iff {m p : ℕ}
    {W : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} :
    IsBlockNWTriangular W ↔
      (∀ i j : Fin m, m - 1 < i.val + j.val → ∀ a b : Fin p, W (i, a) (j, b) = 0) ∧
        ∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ W (i, a) (i.rev, b)) :=
  Iff.rfl

/-- Block diagonal matrix on `m` blocks of size `p` with invertible diagonal blocks
(Section 3.1, `main.tex:538-549`). -/
def IsBlockDiagonal {m p : ℕ}
    (D : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) : Prop :=
  (∀ i j : Fin m, i ≠ j → ∀ a b : Fin p, D (i, a) (j, b) = 0) ∧
    ∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ D (i, a) (i, b))

theorem isBlockDiagonal_iff {m p : ℕ}
    {D : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} :
    IsBlockDiagonal D ↔
      (∀ i j : Fin m, i ≠ j → ∀ a b : Fin p, D (i, a) (j, b) = 0) ∧
        ∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ D (i, a) (i, b)) :=
  Iff.rfl

/-! ## Block Subproblems (Section 3, Problems 1, 2, and 3) -/

/-- **Problem 1** (`main.tex:559-566`): given a `2p`-qubit local connectivity graph `G` on
`Fin p ⊕ Fin p`, every full-rank `2p × p` binary matrix `B` can be reduced in depth `≤ d₁`
so that its bottom `p` rows (`Sum.inr`) are zero. -/
def SolvesProblem1 {p : ℕ} (G : SimpleGraph (Fin p ⊕ Fin p)) (d₁ : ℕ) : Prop :=
  ∀ B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2), B.rank = p →
    ∃ C : CNOTCircuit G, C.depth ≤ d₁ ∧ ∀ a j : Fin p, (C.toMatrix * B) (Sum.inr a) j = 0

/-- **Problem 2** (`main.tex:574-581`): given a `2p`-qubit local connectivity graph `G` on
`Fin p ⊕ Fin p`, every `2p × 2p` binary matrix `[[A₁, A₃], [A₂, 0]]` with `A₂, A₃` invertible
can be reduced in depth `≤ d₂` to block-diagonal form `[[A₄, 0], [0, A₅]]`. -/
def SolvesProblem2 {p : ℕ} (G : SimpleGraph (Fin p ⊕ Fin p)) (d₂ : ℕ) : Prop :=
  ∀ A₁ A₂ A₃ : Matrix (Fin p) (Fin p) (ZMod 2), IsUnit A₂ → IsUnit A₃ →
    ∃ C : CNOTCircuit G, C.depth ≤ d₂ ∧
      let M := C.toMatrix * Matrix.fromBlocks A₁ A₃ A₂ 0
      (∀ a b : Fin p, M (Sum.inl a) (Sum.inr b) = 0) ∧
      (∀ a b : Fin p, M (Sum.inr a) (Sum.inl b) = 0)

/-- **Problem 3** (`main.tex:583`): every invertible `p × p` binary matrix can be synthesized
on the single-block connectivity graph `G` in depth at most `dStar`. -/
def SolvesProblem3 {p : ℕ} (G : SimpleGraph (Fin p)) (dStar : ℕ) : Prop :=
  ∀ A : Matrix (Fin p) (Fin p) (ZMod 2), IsUnit A → Synthesizes G dStar A

theorem solvesProblem1_iff {p : ℕ} {G : SimpleGraph (Fin p ⊕ Fin p)} {d₁ : ℕ} :
    SolvesProblem1 G d₁ ↔
      ∀ B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2), B.rank = p →
        ∃ C : CNOTCircuit G, C.depth ≤ d₁ ∧ ∀ a j : Fin p, (C.toMatrix * B) (Sum.inr a) j = 0 :=
  Iff.rfl

theorem solvesProblem2_iff {p : ℕ} {G : SimpleGraph (Fin p ⊕ Fin p)} {d₂ : ℕ} :
    SolvesProblem2 G d₂ ↔
      ∀ A₁ A₂ A₃ : Matrix (Fin p) (Fin p) (ZMod 2), IsUnit A₂ → IsUnit A₃ →
        ∃ C : CNOTCircuit G, C.depth ≤ d₂ ∧
          let M := C.toMatrix * Matrix.fromBlocks A₁ A₃ A₂ 0
          (∀ a b : Fin p, M (Sum.inl a) (Sum.inr b) = 0) ∧
          (∀ a b : Fin p, M (Sum.inr a) (Sum.inl b) = 0) :=
  Iff.rfl

theorem solvesProblem3_iff {p : ℕ} {G : SimpleGraph (Fin p)} {dStar : ℕ} :
    SolvesProblem3 G dStar ↔
      ∀ A : Matrix (Fin p) (Fin p) (ZMod 2), IsUnit A → Synthesizes G dStar A :=
  Iff.rfl

theorem SolvesProblem1.mono_depth {p : ℕ} {G : SimpleGraph (Fin p ⊕ Fin p)} {d₁ d₂ : ℕ}
    (h : SolvesProblem1 G d₁) (hd : d₁ ≤ d₂) : SolvesProblem1 G d₂ := by
  intro B hB
  rcases h B hB with ⟨C, hlen, hzero⟩
  exact ⟨C, hlen.trans hd, hzero⟩

theorem SolvesProblem1.mono_graph {p : ℕ} {G₁ G₂ : SimpleGraph (Fin p ⊕ Fin p)} {d : ℕ}
    (h : SolvesProblem1 G₁ d) (hG : G₁ ≤ G₂) : SolvesProblem1 G₂ d := by
  intro B hB
  rcases h B hB with ⟨C, hlen, hzero⟩
  exact ⟨C.ofLE hG, by simpa [CNOTCircuit.depth_ofLE] using hlen,
    by simpa [CNOTCircuit.toMatrix_ofLE] using hzero⟩

theorem SolvesProblem2.mono_depth {p : ℕ} {G : SimpleGraph (Fin p ⊕ Fin p)} {d₁ d₂ : ℕ}
    (h : SolvesProblem2 G d₁) (hd : d₁ ≤ d₂) : SolvesProblem2 G d₂ := by
  intro A₁ A₂ A₃ hA₂ hA₃
  rcases h A₁ A₂ A₃ hA₂ hA₃ with ⟨C, hlen, hzero⟩
  exact ⟨C, hlen.trans hd, hzero⟩

theorem SolvesProblem2.mono_graph {p : ℕ} {G₁ G₂ : SimpleGraph (Fin p ⊕ Fin p)} {d : ℕ}
    (h : SolvesProblem2 G₁ d) (hG : G₁ ≤ G₂) : SolvesProblem2 G₂ d := by
  intro A₁ A₂ A₃ hA₂ hA₃
  rcases h A₁ A₂ A₃ hA₂ hA₃ with ⟨C, hlen, hzero⟩
  exact ⟨C.ofLE hG, by simpa [CNOTCircuit.depth_ofLE] using hlen,
    by simpa [CNOTCircuit.toMatrix_ofLE] using hzero⟩

/-! ## Hardware Connectivity Graphs -/

/-- A hardware topology of `m` blocks of `p` qubits arranged in a line, with full connectivity
within every block and between every pair of consecutive blocks (Section 4.3, `main.tex:1090`). -/
def allToAllBlockLineGraph (m p : ℕ) : SimpleGraph (Fin m × Fin p) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)
  symm := ⟨by
    rintro u v ⟨hne, h | h | h⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Rectangular `H × W` grid connectivity graph on `Fin H × Fin W`. -/
def gridGraph (H W : ℕ) : SimpleGraph (Fin H × Fin W) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨by
    rintro u v (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Altered `2L × 2K` grid connectivity graph (`fig:extra_edges`, Proposition 2,
`main.tex:988-1074`): the standard `2L × 2K` grid augmented with `2L - 2` extra edges connecting
the right end of strip `2r` to the right end of strip `2r + 1` (for even `r`, connecting
`(2r, 2K-1)` to `(2r+2, 2K-1)` and `(2r+1, 2K-1)` to `(2r+3, 2K-1)`) and the left end of strip
`2r + 1` to the left end of strip `2r + 2` (for odd `s`, connecting `(2s, 0)` to `(2s+2, 0)`
and `(2s+1, 0)` to `(2s+3, 0)`). -/
def alteredGridGraph (L K : ℕ) : SimpleGraph (Fin (2 * L) × Fin (2 * K)) where
  Adj u v :=
    (gridGraph (2 * L) (2 * K)).Adj u v ∨
    (u.2 = v.2 ∧
      ((u.2.val + 1 = 2 * K ∧
          ((u.1.val / 2 % 2 = 0 ∧ u.1.val + 2 = v.1.val) ∨
           (v.1.val / 2 % 2 = 0 ∧ v.1.val + 2 = u.1.val))) ∨
       (u.2.val = 0 ∧
          ((u.1.val / 2 % 2 = 1 ∧ u.1.val + 2 = v.1.val) ∨
           (v.1.val / 2 % 2 = 1 ∧ v.1.val + 2 = u.1.val)))))
  symm := ⟨by
    rintro u v (h | ⟨hc, ⟨hK, ⟨h0, heq⟩ | ⟨h0, heq⟩⟩ | ⟨h0, ⟨h1, heq⟩ | ⟨h1, heq⟩⟩⟩)
    · exact Or.inl ((gridGraph (2 * L) (2 * K)).symm.symm _ _ h)
    · exact Or.inr ⟨hc.symm, Or.inl ⟨hc ▸ hK, Or.inr ⟨h0, heq⟩⟩⟩
    · exact Or.inr ⟨hc.symm, Or.inl ⟨hc ▸ hK, Or.inl ⟨h0, heq⟩⟩⟩
    · exact Or.inr ⟨hc.symm, Or.inr ⟨hc ▸ h0, Or.inr ⟨h1, heq⟩⟩⟩
    · exact Or.inr ⟨hc.symm, Or.inr ⟨hc ▸ h0, Or.inl ⟨h1, heq⟩⟩⟩⟩
  loopless := ⟨by
    rintro u (h | ⟨_, ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩)
    · exact (gridGraph _ _).loopless.irrefl u h
    all_goals omega⟩

/-- Altered `2L × 2K` grid with diagonals within every 2-row strip `(2r, 2r + 1)` and `2L - 2`
extra strip-turning connections (Proposition 3, `main.tex:1077-1079`). -/
def alteredGridDiagGraph (L K : ℕ) : SimpleGraph (Fin (2 * L) × Fin (2 * K)) where
  Adj u v :=
    (alteredGridGraph L K).Adj u v ∨
    (u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1 ∧
      (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))
  symm := ⟨by
    rintro u v (h | ⟨hs, hne, hc | hc⟩)
    · exact Or.inl ((alteredGridGraph L K).symm.symm _ _ h)
    · exact Or.inr ⟨hs.symm, hne.symm, Or.inr hc⟩
    · exact Or.inr ⟨hs.symm, hne.symm, Or.inl hc⟩⟩
  loopless := ⟨by
    rintro u (h | ⟨_, hne, _⟩)
    · exact (alteredGridGraph L K).loopless.irrefl u h
    · exact hne rfl⟩

/-- Local `4`-qubit connectivity graph of two adjacent blocks in a Width-2 ladder:
a `2 × 2` grid (`0-1` in block 0, `0-1` in block 1, and horizontal rungs `inl a - inr a`). -/
def width2LadderPair : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inr a, Sum.inr b => a ≠ b
    | Sum.inl a, Sum.inr b => a = b
    | Sum.inr a, Sum.inl b => a = b
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

/-- Local `4`-qubit connectivity graph of a Width-2 ladder with diagonals (`K_4`). -/
def width2LadderDiagPair : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  ⊤

/-- Local `8`-qubit connectivity graph of two adjacent `2 × 2` blocks in a rectangular grid
(forming a `2 × 4` grid). Within each block `Fin 4`: `0 = (0,0)`, `1 = (1,0)`, `2 = (0,1)`,
`3 = (1,1)`; block 0's right column `{2, 3}` connects to block 1's left column `{0, 1}`. -/
def grid2x4Pair : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b =>
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
    | Sum.inr a, Sum.inr b =>
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
    | Sum.inl a, Sum.inr b => (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1)
    | Sum.inr a, Sum.inl b => (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3)
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp only at h ⊢ <;> tauto⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl a | inr a => fin_cases a <;> simp at h⟩

/-- Local `8`-qubit connectivity graph of two adjacent `2 × 2` blocks in a `2 × 4` grid
with diagonals in all three `1 × 1` squares (Table 2 `Grid + diagonals`, `main.tex:897`). -/
def grid2x4DiagPair : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inr a, Sum.inr b => a ≠ b
    | Sum.inl a, Sum.inr b => (a = 2 ∨ a = 3) ∧ (b = 0 ∨ b = 1)
    | Sum.inr a, Sum.inl b => (a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3)
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

/-- Local `8`-qubit connectivity graph at a vertical strip-turn between two vertically adjacent
`2 × 2` blocks in `alteredGridDiagGraph` (each block is `K_4`, joined by two vertical grid edges
`(2, 0)` and `(3, 1)` plus the two extra turn edges `(1, 1)` and `(3, 3)`). -/
def alteredGridDiagTurnPair : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inr a, Sum.inr b => a ≠ b
    | Sum.inl a, Sum.inr b => (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 3)
    | Sum.inr a, Sum.inl b => (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 3)
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp only at h ⊢ <;> tauto⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

/-! ### Adjacency Characterizations for Hardware Connectivity Graphs -/

theorem allToAllBlockLineGraph_adj {m p : ℕ} {u v : Fin m × Fin p} :
    (allToAllBlockLineGraph m p).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) := by
  rfl

theorem gridGraph_adj {H W : ℕ} {u v : Fin H × Fin W} :
    (gridGraph H W).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  rfl

theorem alteredGridGraph_adj {L K : ℕ} {u v : Fin (2 * L) × Fin (2 * K)} :
    (alteredGridGraph L K).Adj u v ↔
      (gridGraph (2 * L) (2 * K)).Adj u v ∨
      (u.2 = v.2 ∧
        ((u.2.val + 1 = 2 * K ∧
            ((u.1.val / 2 % 2 = 0 ∧ u.1.val + 2 = v.1.val) ∨
             (v.1.val / 2 % 2 = 0 ∧ v.1.val + 2 = u.1.val))) ∨
         (u.2.val = 0 ∧
            ((u.1.val / 2 % 2 = 1 ∧ u.1.val + 2 = v.1.val) ∨
             (v.1.val / 2 % 2 = 1 ∧ v.1.val + 2 = u.1.val))))) := by
  rfl

theorem alteredGridDiagGraph_adj {L K : ℕ} {u v : Fin (2 * L) × Fin (2 * K)} :
    (alteredGridDiagGraph L K).Adj u v ↔
      (alteredGridGraph L K).Adj u v ∨
      (u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1 ∧
        (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by
  rfl

theorem width2LadderPair_adj {u v : Fin 2 ⊕ Fin 2} :
    width2LadderPair.Adj u v ↔
      match u, v with
      | Sum.inl a, Sum.inl b => a ≠ b
      | Sum.inr a, Sum.inr b => a ≠ b
      | Sum.inl a, Sum.inr b => a = b
      | Sum.inr a, Sum.inl b => a = b := by
  rfl

theorem width2LadderDiagPair_eq_top : width2LadderDiagPair = ⊤ := by
  rfl

theorem grid2x4Pair_adj {u v : Fin 4 ⊕ Fin 4} :
    grid2x4Pair.Adj u v ↔
      match u, v with
      | Sum.inl a, Sum.inl b =>
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
      | Sum.inr a, Sum.inr b =>
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
      | Sum.inl a, Sum.inr b => (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1)
      | Sum.inr a, Sum.inl b => (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) := by
  rfl

theorem grid2x4DiagPair_adj {u v : Fin 4 ⊕ Fin 4} :
    grid2x4DiagPair.Adj u v ↔
      match u, v with
      | Sum.inl a, Sum.inl b => a ≠ b
      | Sum.inr a, Sum.inr b => a ≠ b
      | Sum.inl a, Sum.inr b => (a = 2 ∨ a = 3) ∧ (b = 0 ∨ b = 1)
      | Sum.inr a, Sum.inl b => (a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3) := by
  rfl

theorem alteredGridDiagTurnPair_adj {u v : Fin 4 ⊕ Fin 4} :
    alteredGridDiagTurnPair.Adj u v ↔
      match u, v with
      | Sum.inl a, Sum.inl b => a ≠ b
      | Sum.inr a, Sum.inr b => a ≠ b
      | Sum.inl a, Sum.inr b =>
        (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 3)
      | Sum.inr a, Sum.inl b =>
        (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 3) := by
  rfl

end Papers.arxiv_2303_07302

end
