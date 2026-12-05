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

public import Papers.arxiv_2303_07302.Defs
public import Papers.arxiv_2303_07302.SmallBlocksBase

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_07302.AllToAllBlocks
import Papers.arxiv_2303_07302.BlockFramework

/-!
# Shared 4-Qubit Kernel Reflection Engine and Block-Pair Composition Helpers

This module provides shared infrastructure for the `8`-qubit small-block depth bounds:

1. Exact `width2LadderDiagPair` (`K_4`) Problem 1 (`depth ≤ 3`) and Problem 2 (`depth ≤ 4`) bounds
   derived directly from `allToAll_solvesProblem1_linear 2` and `allToAll_solvesProblem2_linear 2`.
2. Circuit dual-transpose (`CNOTCircuit.flipGates`) proving `(C.flipGates).toMatrix =
   (C.reverse.toMatrix)ᵀ` in identical depth on any undirected graph `G`, yielding Problem 2
   transpose-inverse duality `A ↦ J Aᵀ J` on `grid2x4Pair`.
3. Parallel block-pair lifting (`liftBlockPair`) combining two `4`-qubit circuits on `Fin 4`
   into a block-diagonal `8`-qubit circuit on `Fin 4 ⊕ Fin 4` in depth `max d₀ d₁`.
4. Pure-`Bool` `4 × 4` binary matrix engine (`R4`, `M4`) and `17`-layer `C_4` / `25`-layer `K_4`
   tables with kernel-verifiable soundness bridges to `CNOTCircuit`.

## Main definitions

- `R4`, `M4`: pure-`Bool` 4-bit row and `4 × 4` binary matrix types for fast kernel reflection.
- `CNOTCircuit.flipGates`: gate-direction reversal implementing `(C.toMatrix)⁻¹ᵀ`.
- `liftBlockPair`: parallel composition of top and bottom `4`-qubit block circuits.
- `c4Layer`, `k4Layer`: enumerated depth-1 layers on `grid2x2Graph` (`C_4`) and `⊤` (`K_4`).

## Main results

- `width2LadderDiagPair_solvesProblem1`: `SolvesProblem1 width2LadderDiagPair 3`.
- `width2LadderDiagPair_solvesProblem2`: `SolvesProblem2 width2LadderDiagPair 4`.
- `solvesProblem2_grid2x4_of_block_pre`, `solvesProblem2_grid2x4_flip4`,
  `solvesProblem2_grid2x4_dual4`: block pre-multiplication and `4`-fold symmetry for Problem 2
  on `grid2x4Pair`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Width-2 Ladder with Diagonals (`K_4`, `p = 2`) -/

/-- **Width-2 ladder + diagonals Problem 1 (`main.tex:861`)**:
`SolvesProblem1 width2LadderDiagPair 3`. -/
theorem width2LadderDiagPair_solvesProblem1 : SolvesProblem1 width2LadderDiagPair 3 := by
  rw [width2LadderDiagPair_eq_top]
  simpa using allToAll_solvesProblem1_linear 2

/-- **Width-2 ladder + diagonals Problem 2 (`main.tex:862`)**:
`SolvesProblem2 width2LadderDiagPair 4`. -/
theorem width2LadderDiagPair_solvesProblem2 : SolvesProblem2 width2LadderDiagPair 4 := by
  rw [width2LadderDiagPair_eq_top]
  simpa using allToAll_solvesProblem2_linear 2

/-! ## Gate-Reversal Transpose (`(C.toMatrix)⁻¹ᵀ`) -/

/-- Reverse control and target of a CNOT gate on an undirected graph `G`. -/
def CNOTGate.flip {V : Type*} {G : SimpleGraph V} (g : CNOTGate G) : CNOTGate G where
  ctrl := g.tgt
  tgt := g.ctrl
  adj := G.symm.symm _ _ g.adj

theorem CNOTGate.support_flip {V : Type*} {G : SimpleGraph V} (g : CNOTGate G) :
    g.flip.support = g.support := by
  rw [CNOTGate.support_eq, CNOTGate.support_eq]
  exact Set.pair_comm g.tgt g.ctrl

theorem CNOTGate.disjoint_flip {V : Type*} {G : SimpleGraph V} {g₁ g₂ : CNOTGate G}
    (h : g₁.Disjoint g₂) : g₁.flip.Disjoint g₂.flip := by
  rw [CNOTGate.disjoint_iff_support, CNOTGate.support_flip, CNOTGate.support_flip]
  exact (CNOTGate.disjoint_iff_support ..).mp h

/-- Flip control and target of every gate in a depth-1 layer. -/
def CNOTLayer.flipGates {V : Type*} {G : SimpleGraph V} (L : CNOTLayer G) : CNOTLayer G where
  gates := L.gates.map CNOTGate.flip
  pairwise_disjoint := by
    rw [List.pairwise_map]
    exact L.pairwise_disjoint.imp fun h ↦ CNOTGate.disjoint_flip h

theorem CNOTLayer.toMatrix_flipGates {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (L : CNOTLayer G) : L.flipGates.toMatrix = L.toMatrix.transpose := by
  ext r c
  rw [Matrix.transpose_apply]
  have h1 : (L.flipGates.toMatrix * (1 : Matrix V V (ZMod 2))) r c = L.flipGates.toMatrix r c :=
    by rw [Matrix.mul_one]
  have h2 : (L.toMatrix * (1 : Matrix V V (ZMod 2))) c r = L.toMatrix c r :=
    by rw [Matrix.mul_one]
  rw [← h1, ← h2]
  by_cases hrf : ∃ g ∈ L.gates, r = g.ctrl
  · rcases hrf with ⟨g, hg, rfl⟩
    have hgf : g.flip ∈ L.flipGates.gates := List.mem_map_of_mem hg
    have hfl := CNOTLayer.toMatrix_mul_apply_of_mem L.flipGates (1 : Matrix V V (ZMod 2)) hgf c
    change (L.flipGates.toMatrix * (1 : Matrix V V (ZMod 2))) g.ctrl c =
      (1 : Matrix V V (ZMod 2)) g.ctrl c + (1 : Matrix V V (ZMod 2)) g.tgt c at hfl
    rw [hfl]
    by_cases hct : c = g.tgt
    · subst hct
      rw [CNOTLayer.toMatrix_mul_apply_of_mem L (1 : Matrix V V (ZMod 2)) hg g.ctrl]
      simp [g.ne, g.ne.symm]
    · by_cases hct' : ∃ g' ∈ L.gates, c = g'.tgt
      · rcases hct' with ⟨g', hg', rfl⟩
        rw [CNOTLayer.toMatrix_mul_apply_of_mem L (1 : Matrix V V (ZMod 2)) hg' g.ctrl]
        have hne_gg' : g ≠ g' := fun heq ↦ hct (heq ▸ rfl)
        have hdisj : g.Disjoint g' := by
          have hmem := L.pairwise_disjoint
          have h1' : g ∈ L.gates := hg
          have h2' : g' ∈ L.gates := hg'
          generalize L.gates = gs at hmem h1' h2'
          induction gs with
          | nil => cases h1'
          | cons x tl ih =>
            rw [List.pairwise_cons] at hmem
            rcases List.mem_cons.mp h1' with rfl | h1tl <;>
              rcases List.mem_cons.mp h2' with rfl | h2tl
            · exact absurd rfl hne_gg'
            · exact hmem.1 _ h2tl
            · exact (hmem.1 _ h1tl).symm
            · exact ih hmem.2 h1tl h2tl
        have hdisjS := (CNOTGate.disjoint_iff_support g g').mp hdisj
        rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left] at hdisjS
        have hcg' : g.ctrl ≠ g'.tgt := fun heq ↦
          hdisjS (Set.mem_insert g.ctrl _) (Set.mem_insert_of_mem _ (heq ▸ Set.mem_singleton _))
        have hcc' : g.ctrl ≠ g'.ctrl := fun heq ↦
          hdisjS (Set.mem_insert g.ctrl _) (heq ▸ Set.mem_insert _ _)
        have htg' : g.tgt ≠ g'.tgt := fun heq ↦
          hdisjS (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            (Set.mem_insert_of_mem _ (heq ▸ Set.mem_singleton _))
        simp [hcg', hcg'.symm, hcc'.symm, htg']
      · push Not at hct'
        rw [CNOTLayer.toMatrix_mul_apply_of_not_tgt L (1 : Matrix V V (ZMod 2)) c g.ctrl hct']
        simp [Matrix.one_apply, Ne.symm hct, eq_comm]
  · push Not at hrf
    have hnot : ∀ g' ∈ L.flipGates.gates, r ≠ g'.tgt := by
      intro g' hg' heq
      rw [CNOTLayer.flipGates, List.mem_map] at hg'
      rcases hg' with ⟨g, hg, rfl⟩
      exact hrf g hg heq
    rw [CNOTLayer.toMatrix_mul_apply_of_not_tgt L.flipGates (1 : Matrix V V (ZMod 2)) r c hnot]
    by_cases hct' : ∃ g' ∈ L.gates, c = g'.tgt
    · rcases hct' with ⟨g', hg', rfl⟩
      rw [CNOTLayer.toMatrix_mul_apply_of_mem L (1 : Matrix V V (ZMod 2)) hg' r]
      have hne : g'.ctrl ≠ r := fun heq ↦ hrf g' hg' heq.symm
      simp [Matrix.one_apply, hne, eq_comm]
    · push Not at hct'
      rw [CNOTLayer.toMatrix_mul_apply_of_not_tgt L (1 : Matrix V V (ZMod 2)) c r hct']
      simp [Matrix.one_apply, eq_comm]

private def foldFlipLayers {V : Type*} {G : SimpleGraph V} :
    List (CNOTLayer G) → CNOTCircuit G
  | [] => CNOTCircuit.empty
  | L :: tl => (CNOTCircuit.singleLayer L.flipGates).append (foldFlipLayers tl)

private theorem depth_foldFlipLayers {V : Type*} {G : SimpleGraph V} (ls : List (CNOTLayer G)) :
    (foldFlipLayers ls).depth = (⟨ls⟩ : CNOTCircuit G).depth := by
  induction ls with
  | nil => simp [foldFlipLayers, CNOTCircuit.depth_empty, CNOTCircuit.depth_nil]
  | cons L tl ih =>
    simp only [foldFlipLayers, CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer,
      CNOTCircuit.depth_cons, ih]
    omega

private theorem toMatrix_foldFlipLayers_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (ls : List (CNOTLayer G)) :
    (foldFlipLayers ls).toMatrix * (⟨ls⟩ : CNOTCircuit G).toMatrix.transpose = 1 := by
  induction ls with
  | nil =>
    rw [foldFlipLayers, CNOTCircuit.toMatrix_empty, CNOTCircuit.toMatrix_nil,
      Matrix.transpose_one, Matrix.mul_one]
  | cons L tl ih =>
    rw [foldFlipLayers, CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleLayer,
      CNOTCircuit.toMatrix_cons, Matrix.transpose_mul, CNOTLayer.toMatrix_flipGates]
    calc ((foldFlipLayers tl).toMatrix * L.toMatrix.transpose) *
          (L.toMatrix.transpose * (⟨tl⟩ : CNOTCircuit G).toMatrix.transpose)
        = (foldFlipLayers tl).toMatrix *
            ((L.toMatrix.transpose * L.toMatrix.transpose) *
              (⟨tl⟩ : CNOTCircuit G).toMatrix.transpose) := by simp [Matrix.mul_assoc]
      _ = (foldFlipLayers tl).toMatrix * (⟨tl⟩ : CNOTCircuit G).toMatrix.transpose := by
          have hsq : L.toMatrix.transpose * L.toMatrix.transpose = 1 := by
            rw [← Matrix.transpose_mul, L.toMatrix_mul_self, Matrix.transpose_one]
          rw [hsq, Matrix.one_mul]
      _ = 1 := ih

/-- Flip control and target of every gate in every layer of `C`. Because each layer is an
involution, `(C.flipGates).toMatrix = (C.reverse.toMatrix)ᵀ = (C.toMatrix)⁻¹ᵀ`. -/
def CNOTCircuit.flipGates {V : Type*} {G : SimpleGraph V} (C : CNOTCircuit G) :
    CNOTCircuit G :=
  foldFlipLayers C.layers

theorem CNOTCircuit.depth_flipGates {V : Type*} {G : SimpleGraph V} (C : CNOTCircuit G) :
    C.flipGates.depth = C.depth := by
  rcases C with ⟨ls⟩
  exact depth_foldFlipLayers ls

theorem CNOTCircuit.toMatrix_flipGates {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : CNOTCircuit G) :
    C.flipGates.toMatrix = C.reverse.toMatrix.transpose := by
  have h1 : C.flipGates.toMatrix * C.toMatrix.transpose = 1 :=
    toMatrix_foldFlipLayers_mul_transpose C.layers
  have h2 : C.toMatrix.transpose * C.reverse.toMatrix.transpose = 1 := by
    rw [← Matrix.transpose_mul, C.toMatrix_reverse_mul_self, Matrix.transpose_one]
  calc C.flipGates.toMatrix
      = C.flipGates.toMatrix * 1 := (Matrix.mul_one _).symm
    _ = C.flipGates.toMatrix * (C.toMatrix.transpose * C.reverse.toMatrix.transpose) := by rw [h2]
    _ = (C.flipGates.toMatrix * C.toMatrix.transpose) * C.reverse.toMatrix.transpose :=
        (Matrix.mul_assoc ..).symm
    _ = C.reverse.toMatrix.transpose := by rw [h1, Matrix.one_mul]

/-! ## Parallel Lifting of Top & Bottom Block Circuits -/

/-- Lift two `p`-qubit circuits `C₀` (on `G₀`) and `C₁` (on `G₁`) into a parallel block-diagonal
circuit on `G : SimpleGraph (Fin p ⊕ Fin p)` in depth `max C₀.depth C₁.depth`. -/
def liftBlockPair {p : ℕ} {G₀ G₁ : SimpleGraph (Fin p)} {G : SimpleGraph (Fin p ⊕ Fin p)}
    (h₀ : ∀ a b : Fin p, G₀.Adj a b → G.Adj (Sum.inl a) (Sum.inl b))
    (h₁ : ∀ a b : Fin p, G₁.Adj a b → G.Adj (Sum.inr a) (Sum.inr b))
    (C₀ : CNOTCircuit G₀) (C₁ : CNOTCircuit G₁) : CNOTCircuit G :=
  let f₀ : G₀ →g G := ⟨Sum.inl, fun h ↦ h₀ _ _ h⟩
  let f₁ : G₁ →g G := ⟨Sum.inr, fun h ↦ h₁ _ _ h⟩
  let D₀ : CNOTCircuit G := C₀.mapHom f₀ Sum.inl_injective
  let D₁ : CNOTCircuit G := C₁.mapHom f₁ Sum.inr_injective
  have hdisj : Disjoint D₀.support D₁.support := by
    rw [Set.disjoint_left]
    intro v hv0 hv1
    have h0' := CNOTCircuit.support_mapHom_subset_range f₀ Sum.inl_injective C₀ hv0
    have h1' := CNOTCircuit.support_mapHom_subset_range f₁ Sum.inr_injective C₁ hv1
    rcases h0' with ⟨a, ha⟩
    rcases h1' with ⟨b, hb⟩
    exact Sum.inl_ne_inr (ha.trans hb.symm)
  D₀.parallel D₁ hdisj

theorem depth_liftBlockPair {p : ℕ} {G₀ G₁ : SimpleGraph (Fin p)}
    {G : SimpleGraph (Fin p ⊕ Fin p)}
    (h₀ : ∀ a b : Fin p, G₀.Adj a b → G.Adj (Sum.inl a) (Sum.inl b))
    (h₁ : ∀ a b : Fin p, G₁.Adj a b → G.Adj (Sum.inr a) (Sum.inr b))
    (C₀ : CNOTCircuit G₀) (C₁ : CNOTCircuit G₁) :
    (liftBlockPair h₀ h₁ C₀ C₁).depth = max C₀.depth C₁.depth := by
  unfold liftBlockPair
  rw [CNOTCircuit.depth_parallel, CNOTCircuit.depth_mapHom, CNOTCircuit.depth_mapHom]

theorem toMatrix_liftBlockPair {p : ℕ} {G₀ G₁ : SimpleGraph (Fin p)}
    {G : SimpleGraph (Fin p ⊕ Fin p)}
    (h₀ : ∀ a b : Fin p, G₀.Adj a b → G.Adj (Sum.inl a) (Sum.inl b))
    (h₁ : ∀ a b : Fin p, G₁.Adj a b → G.Adj (Sum.inr a) (Sum.inr b))
    (C₀ : CNOTCircuit G₀) (C₁ : CNOTCircuit G₁) :
    (liftBlockPair h₀ h₁ C₀ C₁).toMatrix =
      Matrix.fromBlocks C₀.toMatrix 0 0 C₁.toMatrix := by
  let f₀ : G₀ →g G := ⟨Sum.inl, fun h ↦ h₀ _ _ h⟩
  let f₁ : G₁ →g G := ⟨Sum.inr, fun h ↦ h₁ _ _ h⟩
  let D₀ : CNOTCircuit G := C₀.mapHom f₀ Sum.inl_injective
  let D₁ : CNOTCircuit G := C₁.mapHom f₁ Sum.inr_injective
  have hdisj : Disjoint D₀.support D₁.support := by
    rw [Set.disjoint_left]
    intro v hv0 hv1
    have h0' := CNOTCircuit.support_mapHom_subset_range f₀ Sum.inl_injective C₀ hv0
    have h1' := CNOTCircuit.support_mapHom_subset_range f₁ Sum.inr_injective C₁ hv1
    rcases h0' with ⟨a, ha⟩; rcases h1' with ⟨b, hb⟩
    exact Sum.inl_ne_inr (ha.trans hb.symm)
  have hD₀ : D₀.toMatrix = Matrix.fromBlocks C₀.toMatrix 0 0 1 := by
    ext x y
    have hmul : (D₀.toMatrix * (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2))) x y =
        D₀.toMatrix x y := by rw [Matrix.mul_one]
    rw [← hmul]
    cases x with
    | inl a =>
      have h1 := CNOTCircuit.mapHom_toMatrix_mul_apply_image f₀ Sum.inl_injective C₀
        (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2)) a y
      change ((C₀.mapHom f₀ Sum.inl_injective).toMatrix *
        (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2))) (f₀ a) y = _
      rw [h1]
      cases y with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.submatrix_apply]
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
          (by rw [← Matrix.mul_apply, Matrix.mul_one])
        simp [f₀, Matrix.one_apply]
      | inr b =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply,
          Matrix.submatrix_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [f₀]
    | inr a =>
      have hnot : (Sum.inr a : Fin p ⊕ Fin p) ∉ D₀.support := fun hmem ↦ by
        rcases CNOTCircuit.support_mapHom_subset_range f₀ Sum.inl_injective C₀ hmem with ⟨b, hb⟩
        exact Sum.inl_ne_inr hb
      rw [CNOTCircuit.toMatrix_mul_apply_of_not_mem_support D₀ _ hnot y]
      cases y with
      | inl b => simp
      | inr b => simp [Matrix.one_apply]
  have hD₁ : D₁.toMatrix = Matrix.fromBlocks 1 0 0 C₁.toMatrix := by
    ext x y
    have hmul : (D₁.toMatrix * (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2))) x y =
        D₁.toMatrix x y := by rw [Matrix.mul_one]
    rw [← hmul]
    cases x with
    | inl a =>
      have hnot : (Sum.inl a : Fin p ⊕ Fin p) ∉ D₁.support := fun hmem ↦ by
        rcases CNOTCircuit.support_mapHom_subset_range f₁ Sum.inr_injective C₁ hmem with ⟨b, hb⟩
        exact Sum.inl_ne_inr hb.symm
      rw [CNOTCircuit.toMatrix_mul_apply_of_not_mem_support D₁ _ hnot y]
      cases y with
      | inl b => simp [Matrix.one_apply]
      | inr b => simp
    | inr a =>
      have h1 := CNOTCircuit.mapHom_toMatrix_mul_apply_image f₁ Sum.inr_injective C₁
        (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2)) a y
      change ((C₁.mapHom f₁ Sum.inr_injective).toMatrix *
        (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2))) (f₁ a) y = _
      rw [h1]
      cases y with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply,
          Matrix.submatrix_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [f₁]
      | inr b =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.submatrix_apply]
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
          (by rw [← Matrix.mul_apply, Matrix.mul_one])
        simp [f₁, Matrix.one_apply]
  change (D₀.parallel D₁ hdisj).toMatrix = _
  rw [CNOTCircuit.toMatrix_parallel, hD₀, hD₁, Matrix.fromBlocks_multiply]
  simp

/-! ## Problem 2 Pre-Multiplication and 4-Fold Symmetry on `grid2x4Pair` -/

/-- Canonical Problem 2 input block matrix `[[A, I], [I, 0]]` on `Fin 4 ⊕ Fin 4`. -/
abbrev p2CanonMat (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  Matrix.fromBlocks A 1 1 0

theorem p2CanonMat_apply_inl_inl (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4) :
    p2CanonMat A (Sum.inl a) (Sum.inl b) = A a b :=
  rfl

theorem p2CanonMat_apply_inl_inr (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4) :
    p2CanonMat A (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0 := by
  simp [p2CanonMat, Matrix.one_apply]

theorem p2CanonMat_apply_inr_inl (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4) :
    p2CanonMat A (Sum.inr a) (Sum.inl b) = if a = b then 1 else 0 := by
  simp [p2CanonMat, Matrix.one_apply]

theorem p2CanonMat_apply_inr_inr (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4) :
    p2CanonMat A (Sum.inr a) (Sum.inr b) = 0 :=
  rfl

/-- Canonical Problem 2 solvability predicate at a specific `4 × 4` matrix `A` and depth `d`. -/
def SolvesP2At (G : SimpleGraph (Fin 4 ⊕ Fin 4)) (A : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (d : ℕ) : Prop :=
  ∃ C : CNOTCircuit G, C.depth ≤ d ∧
    (∀ a b : Fin 4, (C.toMatrix * p2CanonMat A) (Sum.inl a) (Sum.inr b) = 0) ∧
    (∀ a b : Fin 4, (C.toMatrix * p2CanonMat A) (Sum.inr a) (Sum.inl b) = 0)

theorem solvesP2At_iff_blocks (G : SimpleGraph (Fin 4 ⊕ Fin 4))
    (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (d : ℕ) :
    SolvesP2At G A d ↔
      ∃ C : CNOTCircuit G, C.depth ≤ d ∧
        (∀ a b : Fin 4, C.toMatrix (Sum.inl a) (Sum.inl b) = 0) ∧
        (∀ a b : Fin 4,
          (∑ k : Fin 4, C.toMatrix (Sum.inr a) (Sum.inl k) * A k b) +
            C.toMatrix (Sum.inr a) (Sum.inr b) = 0) := by
  constructor
  · rintro ⟨C, hd, h12, h21⟩
    refine ⟨C, hd, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have h := h12 a b
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
      simpa [Matrix.one_apply] using h
    · have h := h21 a b
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
      simpa [Matrix.one_apply] using h
  · rintro ⟨C, hd, h00, h10⟩
    refine ⟨C, hd, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simpa [Matrix.one_apply] using h00 a b
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simpa [Matrix.one_apply] using h10 a b

private theorem grid2x2_to_grid2x4_inl (a b : Fin 4) (h : grid2x2Graph.Adj a b) :
    grid2x4Pair.Adj (Sum.inl a) (Sum.inl b) := by
  rw [grid2x2Graph_adj] at h
  rw [grid2x4Pair_adj]
  exact h

private theorem grid2x2_to_grid2x4_inr (a b : Fin 4) (h : grid2x2Graph.Adj a b) :
    grid2x4Pair.Adj (Sum.inr a) (Sum.inr b) := by
  rw [grid2x2Graph_adj] at h
  rw [grid2x4Pair_adj]
  exact h

/-- Prepending parallel `grid2x2Graph` circuits `S₀` (top) and `S₁.reverse` (bottom) reduces
Problem 2 for `A` to Problem 2 for `S₀.toMatrix * A * S₁.toMatrix`. -/
theorem solvesProblem2_grid2x4_of_block_pre {A M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    {dS dM : ℕ} (S₀ S₁ : CNOTCircuit grid2x2Graph)
    (hS₀ : S₀.depth ≤ dS) (hS₁ : S₁.depth ≤ dS)
    (hEq : S₀.toMatrix * A * S₁.toMatrix = M)
    (hM : SolvesP2At grid2x4Pair M dM) :
    SolvesP2At grid2x4Pair A (dS + dM) := by
  rcases hM with ⟨CM, hCM_d, hCM_12, hCM_21⟩
  let pre : CNOTCircuit grid2x4Pair :=
    liftBlockPair grid2x2_to_grid2x4_inl grid2x2_to_grid2x4_inr S₀ S₁.reverse
  have hmul : pre.toMatrix * p2CanonMat A =
      p2CanonMat M *
        (Matrix.fromBlocks S₁.reverse.toMatrix 0 0 S₀.toMatrix :
          Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) := by
    rw [toMatrix_liftBlockPair, p2CanonMat, p2CanonMat,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hS1 : S₁.toMatrix * S₁.reverse.toMatrix = 1 := S₁.toMatrix_mul_reverse
    have hM' : M * S₁.reverse.toMatrix = S₀.toMatrix * A := by
      rw [← hEq, Matrix.mul_assoc, hS1, Matrix.mul_one]
    simp [hM']
  refine ⟨pre.append CM, ?_, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, depth_liftBlockPair, CNOTCircuit.depth_reverse]
    omega
  · intro a b
    rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, hmul, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hsum1 : ∑ k : Fin 4,
        (CM.toMatrix * p2CanonMat M) (Sum.inl a) (Sum.inl k) *
        (Matrix.fromBlocks S₁.reverse.toMatrix 0 0 S₀.toMatrix :
          Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) (Sum.inl k) (Sum.inr b) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ by simp
    have hsum2 : ∑ k : Fin 4,
        (CM.toMatrix * p2CanonMat M) (Sum.inl a) (Sum.inr k) *
        (Matrix.fromBlocks S₁.reverse.toMatrix 0 0 S₀.toMatrix :
          Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) (Sum.inr k) (Sum.inr b) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ by rw [hCM_12 a k, zero_mul]
    rw [hsum1, hsum2, add_zero]
  · intro a b
    rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, hmul, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hsum1 : ∑ k : Fin 4,
        (CM.toMatrix * p2CanonMat M) (Sum.inr a) (Sum.inl k) *
        (Matrix.fromBlocks S₁.reverse.toMatrix 0 0 S₀.toMatrix :
          Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) (Sum.inl k) (Sum.inl b) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ by rw [hCM_21 a k, zero_mul]
    have hsum2 : ∑ k : Fin 4,
        (CM.toMatrix * p2CanonMat M) (Sum.inr a) (Sum.inr k) *
        (Matrix.fromBlocks S₁.reverse.toMatrix 0 0 S₀.toMatrix :
          Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) (Sum.inr k) (Sum.inl b) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hsum1, hsum2, add_zero]

/-- Horizontal rail-flip permutation `0 ↔ 1, 2 ↔ 3` on `Fin 4`. -/
def flipPerm4 : Fin 4 ≃ Fin 4 where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

theorem flipPerm4_self (x : Fin 4) : flipPerm4 (flipPerm4 x) = x := by
  fin_cases x <;> decide

/-- Left-right block-mirror permutation `0 ↔ 2, 1 ↔ 3` on `Fin 4`. -/
def mirrorPerm4 : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

theorem mirrorPerm4_self (x : Fin 4) : mirrorPerm4 (mirrorPerm4 x) = x := by
  fin_cases x <;> decide

/-- Rail-flip symmetry `A ↦ A.submatrix flipPerm4 flipPerm4` preserves Problem 2 depth on
`grid2x4Pair`. -/
theorem solvesProblem2_grid2x4_flip4 {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} {d : ℕ}
    (h : SolvesP2At grid2x4Pair (A.submatrix flipPerm4 flipPerm4) d) :
    SolvesP2At grid2x4Pair A d := by
  let f : grid2x4Pair →g grid2x4Pair :=
    { toFun := Sum.map flipPerm4 flipPerm4
      map_rel' := by
        intro u v huv
        rw [grid2x4Pair_adj] at huv ⊢
        cases u with
        | inl a =>
          cases v with
          | inl b => fin_cases a <;> fin_cases b <;> simp [flipPerm4] at huv ⊢
          | inr b => fin_cases a <;> fin_cases b <;> simp [flipPerm4] at huv ⊢
        | inr a =>
          cases v with
          | inl b => fin_cases a <;> fin_cases b <;> simp [flipPerm4] at huv ⊢
          | inr b => fin_cases a <;> fin_cases b <;> simp [flipPerm4] at huv ⊢ }
  have hf_inj : Function.Injective f :=
    Sum.map_injective.mpr ⟨flipPerm4.injective, flipPerm4.injective⟩
  rcases h with ⟨C, hd, h12, h21⟩
  refine ⟨C.mapHom f hf_inj, by rw [CNOTCircuit.depth_mapHom]; exact hd, ?_, ?_⟩
  · intro a b
    have hfa : Sum.inl a = f (Sum.inl (flipPerm4 a)) := by simp [f, flipPerm4_self]
    rw [hfa, CNOTCircuit.mapHom_toMatrix_mul_apply_image]
    have hsub :
        (fun x ↦ (p2CanonMat A).submatrix f id x (Sum.inr b)) =
        (fun x ↦ (p2CanonMat (A.submatrix flipPerm4 flipPerm4)) x (Sum.inr (flipPerm4 b))) := by
      ext x
      cases x with
      | inl k =>
        have hiff : (flipPerm4 k = b) ↔ (k = flipPerm4 b) :=
          ⟨fun h ↦ by rw [← h, flipPerm4_self], fun h ↦ by rw [h, flipPerm4_self]⟩
        simp [p2CanonMat, f, Matrix.one_apply, hiff]
      | inr k => simp [p2CanonMat, f]
    have hEq :
        (C.toMatrix * (p2CanonMat A).submatrix f id) (Sum.inl (flipPerm4 a)) (Sum.inr b) =
        (C.toMatrix * p2CanonMat (A.submatrix flipPerm4 flipPerm4))
          (Sum.inl (flipPerm4 a)) (Sum.inr (flipPerm4 b)) := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hsub k]
    rw [hEq, h12]
  · intro a b
    have hfa : Sum.inr a = f (Sum.inr (flipPerm4 a)) := by simp [f, flipPerm4_self]
    rw [hfa, CNOTCircuit.mapHom_toMatrix_mul_apply_image]
    have hsub :
        (fun x ↦ (p2CanonMat A).submatrix f id x (Sum.inl b)) =
        (fun x ↦ (p2CanonMat (A.submatrix flipPerm4 flipPerm4)) x (Sum.inl (flipPerm4 b))) := by
      ext x
      cases x with
      | inl k => simp [p2CanonMat, f, Matrix.submatrix_apply, flipPerm4_self]
      | inr k =>
        have hiff : (flipPerm4 k = b) ↔ (k = flipPerm4 b) :=
          ⟨fun h ↦ by rw [← h, flipPerm4_self], fun h ↦ by rw [h, flipPerm4_self]⟩
        simp [p2CanonMat, f, Matrix.one_apply, hiff]
    have hEq :
        (C.toMatrix * (p2CanonMat A).submatrix f id) (Sum.inr (flipPerm4 a)) (Sum.inl b) =
        (C.toMatrix * p2CanonMat (A.submatrix flipPerm4 flipPerm4))
          (Sum.inr (flipPerm4 a)) (Sum.inl (flipPerm4 b)) := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hsub k]
    rw [hEq, h21]

/-- Transpose-inverse duality `A ↦ (Aᵀ).submatrix mirrorPerm4 mirrorPerm4` preserves Problem 2
depth on `grid2x4Pair` via `CNOTCircuit.flipGates` conjugated by the left-right mirror
automorphism `inl a ↔ inr (mirrorPerm4 a)`. -/
theorem solvesProblem2_grid2x4_dual4 {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} {d : ℕ}
    (h : SolvesP2At grid2x4Pair (A.transpose.submatrix mirrorPerm4 mirrorPerm4) d) :
    SolvesP2At grid2x4Pair A d := by
  let tauFun : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
    | Sum.inl a => Sum.inr (mirrorPerm4 a)
    | Sum.inr a => Sum.inl (mirrorPerm4 a)
  have htau_inv : ∀ x, tauFun (tauFun x) = x := by
    rintro (a | a) <;> simp [tauFun, mirrorPerm4_self]
  have htau_inj : Function.Injective tauFun :=
    Function.LeftInverse.injective htau_inv
  let tau : grid2x4Pair →g grid2x4Pair :=
    { toFun := tauFun
      map_rel' := by
        intro u v huv
        rw [grid2x4Pair_adj] at huv ⊢
        cases u with
        | inl a =>
          cases v with
          | inl b => fin_cases a <;> fin_cases b <;> simp [tauFun, mirrorPerm4] at huv ⊢
          | inr b => fin_cases a <;> fin_cases b <;> simp [tauFun, mirrorPerm4] at huv ⊢
        | inr a =>
          cases v with
          | inl b => fin_cases a <;> fin_cases b <;> simp [tauFun, mirrorPerm4] at huv ⊢
          | inr b => fin_cases a <;> fin_cases b <;> simp [tauFun, mirrorPerm4] at huv ⊢ }
  rw [solvesP2At_iff_blocks] at h ⊢
  rcases h with ⟨C, hd, hC00, hC10⟩
  let D : CNOTCircuit grid2x4Pair := C.flipGates.mapHom tau htau_inj
  have hD_apply : ∀ x y : Fin 4 ⊕ Fin 4,
      D.toMatrix x y = C.reverse.toMatrix (tauFun y) (tauFun x) := by
    intro x y
    have hx : x = tau (tauFun x) := (htau_inv x).symm
    have hmul : (D.toMatrix * (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2))) x y =
        D.toMatrix x y := by rw [Matrix.mul_one]
    rw [← hmul, hx]
    dsimp only [D]
    rw [CNOTCircuit.mapHom_toMatrix_mul_apply_image, CNOTCircuit.toMatrix_flipGates]
    rw [Matrix.mul_apply]
    have honly : ∀ k : Fin 4 ⊕ Fin 4, k ≠ tauFun y →
        C.reverse.toMatrix.transpose (tauFun x) k *
          ((1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)).submatrix tau id k y) = 0 := by
      intro k hk
      have hne : tauFun k ≠ y := fun heq ↦ hk (by rw [← htau_inv k, heq])
      simp [tau, hne]
    rw [Finset.sum_eq_single (tauFun y) (fun k _ hk ↦ honly k hk)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [tau, htau_inv, Matrix.one_apply]
  let U : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.toMatrix (Sum.inr a) (Sum.inl b)
  let V : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.toMatrix (Sum.inl a) (Sum.inr b)
  let W : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.toMatrix (Sum.inr a) (Sum.inr b)
  let R00 : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.reverse.toMatrix (Sum.inl a) (Sum.inl b)
  let R01 : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.reverse.toMatrix (Sum.inl a) (Sum.inr b)
  let R10 : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.reverse.toMatrix (Sum.inr a) (Sum.inl b)
  let R11 : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun a b ↦ C.reverse.toMatrix (Sum.inr a) (Sum.inr b)
  have hC_blk : C.toMatrix = Matrix.fromBlocks 0 V U W := by
    ext (a | a) (b | b)
    · exact hC00 a b
    · rfl
    · rfl
    · rfl
  have hR_blk : C.reverse.toMatrix = Matrix.fromBlocks R00 R01 R10 R11 := by
    ext (a | a) (b | b) <;> rfl
  have hCR : C.toMatrix * C.reverse.toMatrix = 1 := C.toMatrix_mul_reverse
  rw [hC_blk, hR_blk, Matrix.fromBlocks_multiply] at hCR
  have hVR10 : V * R10 = 1 := by
    ext a b
    have h := congrFun (congrFun hCR (Sum.inl a)) (Sum.inl b)
    simpa [Matrix.one_apply] using h
  have hVR11 : V * R11 = 0 := by
    ext a b
    have h := congrFun (congrFun hCR (Sum.inl a)) (Sum.inr b)
    simpa [Matrix.one_apply] using h
  have hUR00 : U * R00 + W * R10 = 0 := by
    ext a b
    have h := congrFun (congrFun hCR (Sum.inr a)) (Sum.inl b)
    simpa [Matrix.one_apply] using h
  have hR10V : R10 * V = 1 := mul_eq_one_comm.mp hVR10
  have hR11_zero : R11 = 0 := by
    calc R11 = (R10 * V) * R11 := by rw [hR10V, Matrix.one_mul]
      _ = R10 * (V * R11) := Matrix.mul_assoc ..
      _ = 0 := by rw [hVR11, Matrix.mul_zero]
  have hR01U : R01 * U = 1 := by
    have hUR01 : U * R01 = 1 := by
      ext a b
      have h := congrFun (congrFun hCR (Sum.inr a)) (Sum.inr b)
      rw [hR11_zero] at h
      simpa [Matrix.one_apply] using h
    exact mul_eq_one_comm.mp hUR01
  let Ad : Matrix (Fin 4) (Fin 4) (ZMod 2) := A.transpose.submatrix mirrorPerm4 mirrorPerm4
  have hW_eq : W = U * Ad := by
    ext a b
    have h := hC10 a b
    have hadd := congrArg (· + W a b) h
    have hself : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> rfl
    change (U * Ad) a b + W a b = 0 at h
    rw [add_assoc, hself, add_zero, zero_add] at hadd
    exact hadd.symm
  have hR00_eq : R00 + Ad * R10 = 0 := by
    have h1 : U * (R00 + Ad * R10) = 0 := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← hW_eq]
      exact hUR00
    calc R00 + Ad * R10 = (R01 * U) * (R00 + Ad * R10) := by rw [hR01U, Matrix.one_mul]
      _ = R01 * (U * (R00 + Ad * R10)) := Matrix.mul_assoc ..
      _ = 0 := by rw [h1, Matrix.mul_zero]
  refine ⟨D, by rw [CNOTCircuit.depth_mapHom, CNOTCircuit.depth_flipGates]; exact hd, ?_, ?_⟩
  · intro a b
    rw [hD_apply]
    change R11 (mirrorPerm4 b) (mirrorPerm4 a) = 0
    rw [hR11_zero]; rfl
  · intro a b
    simp only [hD_apply]
    change (∑ k : Fin 4, R10 (mirrorPerm4 k) (mirrorPerm4 a) * A k b) +
      R00 (mirrorPerm4 b) (mirrorPerm4 a) = 0
    have hsum : ∑ k : Fin 4, R10 (mirrorPerm4 k) (mirrorPerm4 a) * A k b =
        (Ad * R10) (mirrorPerm4 b) (mirrorPerm4 a) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp mirrorPerm4]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change R10 (mirrorPerm4 (mirrorPerm4 k)) (mirrorPerm4 a) * A (mirrorPerm4 k) b =
        A (mirrorPerm4 k) (mirrorPerm4 (mirrorPerm4 b)) * R10 k (mirrorPerm4 a)
      rw [mirrorPerm4_self, mirrorPerm4_self, mul_comm]
    rw [hsum, add_comm]
    exact congrFun (congrFun hR00_eq (mirrorPerm4 b)) (mirrorPerm4 a)

/-! ## Fast Pure-`Bool` 4-Qubit Kernel Engine (`R4`, `M4`) -/

/-- Pure-`Bool` 4-bit row vector for fast kernel reflection. -/
structure R4 where
  /-- Bit 0. -/
  b0 : Bool
  /-- Bit 1. -/
  b1 : Bool
  /-- Bit 2. -/
  b2 : Bool
  /-- Bit 3. -/
  b3 : Bool
deriving DecidableEq

/-- Pure-`Bool` `4 × 4` binary matrix (four `R4` rows) for fast kernel reflection. -/
structure M4 where
  /-- Row 0. -/
  r0 : R4
  /-- Row 1. -/
  r1 : R4
  /-- Row 2. -/
  r2 : R4
  /-- Row 3. -/
  r3 : R4
deriving DecidableEq

/-- Coordinate-wise XOR of two `R4` rows. -/
@[expose, inline] def R4.xor (x y : R4) : R4 :=
  ⟨x.b0 ^^ y.b0, x.b1 ^^ y.b1, x.b2 ^^ y.b2, x.b3 ^^ y.b3⟩

/-- Zero `R4` row. -/
@[expose] def R4.zero : R4 := ⟨false, false, false, false⟩

/-- Standard basis row `e₀`. -/
@[expose] def R4.e0 : R4 := ⟨true, false, false, false⟩
/-- Standard basis row `e₁`. -/
@[expose] def R4.e1 : R4 := ⟨false, true, false, false⟩
/-- Standard basis row `e₂`. -/
@[expose] def R4.e2 : R4 := ⟨false, false, true, false⟩
/-- Standard basis row `e₃`. -/
@[expose] def R4.e3 : R4 := ⟨false, false, false, true⟩

/-- Index entry `j : Fin 4` of an `R4` row as `Bool`. -/
@[expose] def R4.get (r : R4) (j : Fin 4) : Bool :=
  match j.val with
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | _ => r.b3

/-- Convert `R4` to `Fin 4 → ZMod 2`. -/
@[expose] def R4.toVec (r : R4) (j : Fin 4) : ZMod 2 :=
  if r.get j then 1 else 0

/-- Convert `Fin 4 → ZMod 2` to `R4`. -/
@[expose] def R4.ofVec (v : Fin 4 → ZMod 2) : R4 :=
  ⟨v 0 == 1, v 1 == 1, v 2 == 1, v 3 == 1⟩

/-- Decode a 4-bit `Nat` (`< 16`) into `R4`. -/
@[expose] def R4.ofNat (n : ℕ) : R4 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1⟩

/-- Encode `R4` as a `Nat < 16`. -/
@[expose] def R4.toNat (r : R4) : ℕ :=
  (if r.b0 then 1 else 0) + (if r.b1 then 2 else 0) +
    (if r.b2 then 4 else 0) + (if r.b3 then 8 else 0)

theorem R4.ofNat_b3_of_lt (r : ℕ) (hr : r < 16) : (R4.ofNat r).b3 = (r / 8 == 1) := by
  have hr8 : (r / 8) % 2 = r / 8 := by omega
  simp [R4.ofNat, hr8]

theorem R4.toNat_lt (r : R4) : r.toNat < 16 := by
  rcases r with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem R4.ofNat_toNat (r : R4) : R4.ofNat r.toNat = r := by
  rcases r with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem R4.toNat_ofNat (n : ℕ) (hn : n < 16) : (R4.ofNat n).toNat = n := by
  interval_cases n <;> decide

theorem R4.toVec_xor (x y : R4) (j : Fin 4) :
    (x.xor y).toVec j = x.toVec j + y.toVec j := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  fin_cases j <;> cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;>
    cases y0 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl

theorem R4.toVec_ofVec (v : Fin 4 → ZMod 2) (j : Fin 4) :
    (R4.ofVec v).toVec j = v j := by
  have h1 : ∀ z : ZMod 2, (if (z == 1) then (1 : ZMod 2) else 0) = z := by
    intro z; fin_cases z <;> rfl
  fin_cases j <;> exact h1 _

/-- Identity `M4`. -/
@[expose] def M4.id : M4 := ⟨R4.e0, R4.e1, R4.e2, R4.e3⟩

/-- Zero `M4`. -/
@[expose] def M4.zero : M4 := ⟨R4.zero, R4.zero, R4.zero, R4.zero⟩

/-- Index row `i : Fin 4` of `M4`. -/
@[expose] def M4.row (A : M4) (i : Fin 4) : R4 :=
  match i.val with
  | 0 => A.r0
  | 1 => A.r1
  | 2 => A.r2
  | _ => A.r3

/-- Convert `M4` to `Matrix (Fin 4) (Fin 4) (ZMod 2)`. -/
@[expose] def M4.toMatrix (A : M4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j ↦ (A.row i).toVec j

/-- Convert `Matrix (Fin 4) (Fin 4) (ZMod 2)` to `M4`. -/
@[expose] def M4.ofMatrix (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : M4 :=
  ⟨R4.ofVec (A 0), R4.ofVec (A 1), R4.ofVec (A 2), R4.ofVec (A 3)⟩

theorem M4.toMatrix_ofMatrix (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    (M4.ofMatrix A).toMatrix = A := by
  ext i j
  fin_cases i <;> exact R4.toVec_ofVec _ j

/-- Encode `M4` as a 16-bit `Nat < 65536`. -/
@[expose] def M4.toNat (A : M4) : ℕ :=
  A.r0.toNat + 16 * A.r1.toNat + 256 * A.r2.toNat + 4096 * A.r3.toNat

/-- Decode a 16-bit `Nat` into `M4`. -/
@[expose] def M4.ofNat (n : ℕ) : M4 :=
  ⟨R4.ofNat (n % 16), R4.ofNat ((n / 16) % 16),
   R4.ofNat ((n / 256) % 16), R4.ofNat ((n / 4096) % 16)⟩

theorem M4.ofNat_toNat (A : M4) : M4.ofNat A.toNat = A := by
  rcases A with ⟨r0, r1, r2, r3⟩
  have h0 := r0.toNat_lt; have h1 := r1.toNat_lt
  have h2 := r2.toNat_lt; have h3 := r3.toNat_lt
  have e0 : (r0.toNat + 16 * r1.toNat + 256 * r2.toNat + 4096 * r3.toNat) % 16 =
      r0.toNat := by omega
  have e1 : ((r0.toNat + 16 * r1.toNat + 256 * r2.toNat + 4096 * r3.toNat) / 16) % 16 =
      r1.toNat := by omega
  have e2 : ((r0.toNat + 16 * r1.toNat + 256 * r2.toNat + 4096 * r3.toNat) / 256) % 16 =
      r2.toNat := by omega
  have e3 : ((r0.toNat + 16 * r1.toNat + 256 * r2.toNat + 4096 * r3.toNat) / 4096) % 16 =
      r3.toNat := by omega
  simp only [M4.ofNat, M4.toNat, e0, e1, e2, e3, R4.ofNat_toNat]

theorem M4.toNat_lt (A : M4) : A.toNat < 65536 := by
  have h0 := A.r0.toNat_lt; have h1 := A.r1.toNat_lt
  have h2 := A.r2.toNat_lt; have h3 := A.r3.toNat_lt
  unfold M4.toNat
  omega

theorem M4.toNat_ofNat (n : ℕ) (hn : n < 65536) : (M4.ofNat n).toNat = n := by
  have h0 : n % 16 < 16 := by omega
  have h1 : (n / 16) % 16 < 16 := by omega
  have h2 : (n / 256) % 16 < 16 := by omega
  have h3 : (n / 4096) % 16 < 16 := by omega
  simp only [M4.toNat, M4.ofNat, R4.toNat_ofNat _ h0, R4.toNat_ofNat _ h1,
    R4.toNat_ofNat _ h2, R4.toNat_ofNat _ h3]
  omega

theorem M4.ofNat_pack (a b c d : ℕ) (ha : a < 16) (hb : b < 16)
    (hc : c < 16) (hd : d < 16) :
    M4.ofNat (a + 16 * b + 256 * c + 4096 * d) =
      ⟨R4.ofNat a, R4.ofNat b, R4.ofNat c, R4.ofNat d⟩ := by
  have e0 : (a + 16 * b + 256 * c + 4096 * d) % 16 = a := by omega
  have e1 : ((a + 16 * b + 256 * c + 4096 * d) / 16) % 16 = b := by omega
  have e2 : ((a + 16 * b + 256 * c + 4096 * d) / 256) % 16 = c := by omega
  have e3 : ((a + 16 * b + 256 * c + 4096 * d) / 4096) % 16 = d := by omega
  simp only [M4.ofNat, e0, e1, e2, e3]

theorem M4.ofNat_lt65536 (n : ℕ) (hn : n < 65536) :
    M4.ofNat n = ⟨R4.ofNat (n % 16), R4.ofNat ((n / 16) % 16),
      R4.ofNat ((n / 256) % 16), R4.ofNat (n / 4096)⟩ := by
  have h3m : (n / 4096) % 16 = n / 4096 := by omega
  simp only [M4.ofNat, h3m]

/-- Transpose of `M4`. -/
@[expose] def M4.transpose (A : M4) : M4 :=
  ⟨⟨A.r0.b0, A.r1.b0, A.r2.b0, A.r3.b0⟩,
   ⟨A.r0.b1, A.r1.b1, A.r2.b1, A.r3.b1⟩,
   ⟨A.r0.b2, A.r1.b2, A.r2.b2, A.r3.b2⟩,
   ⟨A.r0.b3, A.r1.b3, A.r2.b3, A.r3.b3⟩⟩

/-- Rail-flip `0 ↔ 1, 2 ↔ 3` on both rows and columns of `M4`. -/
@[expose] def M4.flip4 (A : M4) : M4 :=
  let f (r : R4) : R4 := ⟨r.b1, r.b0, r.b3, r.b2⟩
  ⟨f A.r1, f A.r0, f A.r3, f A.r2⟩

/-- Transpose-mirror dual `J Aᵀ J` (`0 ↔ 2, 1 ↔ 3`) of `M4`. -/
@[expose] def M4.dual4 (A : M4) : M4 :=
  let m (r : R4) : R4 := ⟨r.b2, r.b3, r.b0, r.b1⟩
  let T := A.transpose
  ⟨m T.r2, m T.r3, m T.r0, m T.r1⟩

theorem M4.toMatrix_flip4 (A : M4) :
    A.flip4.toMatrix = A.toMatrix.submatrix flipPerm4 flipPerm4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem M4.toMatrix_dual4 (A : M4) :
    A.dual4.toMatrix = A.toMatrix.transpose.submatrix mirrorPerm4 mirrorPerm4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem M4.flip4_toNat_ofNat (n : ℕ) (hn : n < 65536) :
    (M4.ofNat n).flip4.toNat =
      (let f (r : R4) : R4 := ⟨r.b1, r.b0, r.b3, r.b2⟩
       (f (R4.ofNat ((n / 16) % 16))).toNat +
       16 * (f (R4.ofNat (n % 16))).toNat +
       256 * (f (R4.ofNat (n / 4096))).toNat +
       4096 * (f (R4.ofNat ((n / 256) % 16))).toNat) := by
  have h3m : (n / 4096) % 16 = n / 4096 := by omega
  simp only [M4.flip4, M4.toNat, M4.ofNat, h3m]

theorem M4.dual4_toNat_ofNat (n : ℕ) (hn : n < 65536) :
    (M4.ofNat n).dual4.toNat =
      let r0 := R4.ofNat (n % 16); let r1 := R4.ofNat ((n / 16) % 16)
      let r2 := R4.ofNat ((n / 256) % 16); let r3 := R4.ofNat (n / 4096)
      ((if r2.b2 then 1 else 0) + (if r3.b2 then 2 else 0) +
        (if r0.b2 then 4 else 0) + (if r1.b2 then 8 else 0)) +
      16 * ((if r2.b3 then 1 else 0) + (if r3.b3 then 2 else 0) +
        (if r0.b3 then 4 else 0) + (if r1.b3 then 8 else 0)) +
      256 * ((if r2.b0 then 1 else 0) + (if r3.b0 then 2 else 0) +
        (if r0.b0 then 4 else 0) + (if r1.b0 then 8 else 0)) +
      4096 * ((if r2.b1 then 1 else 0) + (if r3.b1 then 2 else 0) +
        (if r0.b1 then 4 else 0) + (if r1.b1 then 8 else 0)) := by
  have h3m : (n / 4096) % 16 = n / 4096 := by omega
  simp only [M4.dual4, M4.transpose, M4.toNat, M4.ofNat, h3m, R4.toNat]

/-- Fast row-vector × `M4` product. -/
@[expose, inline] def R4.mulM4 (r : R4) (B : M4) : R4 :=
  let a0 := if r.b0 then B.r0 else R4.zero
  let a1 := if r.b1 then a0.xor B.r1 else a0
  let a2 := if r.b2 then a1.xor B.r2 else a1
  if r.b3 then a2.xor B.r3 else a2

theorem R4.mulM4_mk (r b0 b1 b2 b3 : R4) :
    r.mulM4 ⟨b0, b1, b2, b3⟩ =
      let a0 := if r.b0 then b0 else R4.zero
      let a1 := if r.b1 then a0.xor b1 else a0
      let a2 := if r.b2 then a1.xor b2 else a1
      if r.b3 then a2.xor b3 else a2 :=
  rfl

/-- Fast `M4` matrix multiplication. -/
@[expose, inline] def M4.mul (A B : M4) : M4 :=
  ⟨A.r0.mulM4 B, A.r1.mulM4 B, A.r2.mulM4 B, A.r3.mulM4 B⟩

theorem M4.mul_ofNat (a b : ℕ) (ha : a < 65536) (hb : b < 65536) :
    (M4.ofNat a).mul (M4.ofNat b) =
      let B : M4 := ⟨R4.ofNat (b % 16), R4.ofNat ((b / 16) % 16),
        R4.ofNat ((b / 256) % 16), R4.ofNat (b / 4096)⟩
      ⟨(R4.ofNat (a % 16)).mulM4 B, (R4.ofNat ((a / 16) % 16)).mulM4 B,
       (R4.ofNat ((a / 256) % 16)).mulM4 B, (R4.ofNat (a / 4096)).mulM4 B⟩ := by
  have ha3m : (a / 4096) % 16 = a / 4096 := by omega
  have hb3m : (b / 4096) % 16 = b / 4096 := by omega
  simp only [M4.mul, M4.ofNat, ha3m, hb3m]

private theorem R4.toVec_mulM4 (r : R4) (B : M4) (j : Fin 4) :
    (r.mulM4 B).toVec j = ∑ k : Fin 4, r.toVec k * B.toMatrix k j := by
  have hb : ∀ (c : Bool) (x y : R4),
      ((if c then x.xor y else x).toVec j) =
        x.toVec j + (if c then 1 else 0) * y.toVec j := by
    intro c x y
    cases c
    · simp
    · simp [R4.toVec_xor]
  unfold R4.mulM4
  rw [hb, hb, hb, Fin.sum_univ_four]
  have h0 : (if r.b0 then B.r0 else R4.zero).toVec j =
      (if r.b0 then 1 else 0) * B.r0.toVec j := by
    cases r.b0 <;> fin_cases j <;> simp [R4.zero, R4.toVec, R4.get]
  rw [h0]
  fin_cases j <;> simp [R4.toVec, R4.get, M4.toMatrix, M4.row]

theorem M4.toMatrix_mul (A B : M4) :
    (A.mul B).toMatrix = A.toMatrix * B.toMatrix := by
  ext i j
  fin_cases i <;> exact R4.toVec_mulM4 _ B j

/-! ## Enumerated Depth-1 Layers on `C_4` (`17` layers) and `K_4` (`25` layers) -/

/-- Decidable adjacency predicate for `grid2x2Graph` (`C_4`) on `Fin 4`. -/
@[expose] def c4Adj (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 0, 2 | 2, 0 | 1, 3 | 3, 1 => true
  | _, _ => false

theorem c4Adj_sound (u v : Fin 4) (h : c4Adj u v = true) : grid2x2Graph.Adj u v := by
  rw [grid2x2Graph_adj]
  fin_cases u <;> fin_cases v <;> simp [c4Adj] at h ⊢

/-- Decidable adjacency predicate for `⊤` (`K_4`) on `Fin 4`. -/
@[expose] def k4Adj (u v : Fin 4) : Bool :=
  u != v

theorem k4Adj_sound (u v : Fin 4) (h : k4Adj u v = true) :
    (⊤ : SimpleGraph (Fin 4)).Adj u v := by
  simpa [k4Adj] using h

/-- All 17 depth-1 CNOT layers on `grid2x2Graph` (`C_4`), indexed by `0..16` (`0` = empty). -/
@[expose] def c4Layer (idx : ℕ) : RawLayer 4 :=
  match idx with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(1, 0)]
  | 3 => [(2, 3)]
  | 4 => [(3, 2)]
  | 5 => [(0, 1), (2, 3)]
  | 6 => [(0, 1), (3, 2)]
  | 7 => [(1, 0), (2, 3)]
  | 8 => [(1, 0), (3, 2)]
  | 9 => [(0, 2)]
  | 10 => [(2, 0)]
  | 11 => [(1, 3)]
  | 12 => [(3, 1)]
  | 13 => [(0, 2), (1, 3)]
  | 14 => [(0, 2), (3, 1)]
  | 15 => [(2, 0), (1, 3)]
  | 16 => [(2, 0), (3, 1)]
  | _ => []

/-- All 25 depth-1 CNOT layers on `K_4`, extending `c4Layer` (`0..16`) with the 8 diagonal layers
`17..24`. -/
@[expose] def k4Layer (idx : ℕ) : RawLayer 4 :=
  match idx with
  | 17 => [(0, 3)]
  | 18 => [(3, 0)]
  | 19 => [(1, 2)]
  | 20 => [(2, 1)]
  | 21 => [(0, 3), (1, 2)]
  | 22 => [(0, 3), (2, 1)]
  | 23 => [(3, 0), (1, 2)]
  | 24 => [(3, 0), (2, 1)]
  | n => c4Layer n

theorem valid_c4Layer (idx : ℕ) : validRawLayer c4Adj (c4Layer idx) = true := by
  by_cases h : idx < 17
  · interval_cases idx <;> decide
  · have : c4Layer idx = [] := by
      unfold c4Layer
      split <;> first | omega | rfl
    rw [this]; decide

theorem valid_k4Layer (idx : ℕ) : validRawLayer k4Adj (k4Layer idx) = true := by
  by_cases h : idx < 25
  · interval_cases idx <;> decide
  · have : k4Layer idx = [] := by
      unfold k4Layer c4Layer
      split <;> first | omega | (split <;> first | omega | rfl)
    rw [this]; decide

/-- Fast direct `M4` row-action of `k4Layer idx` (`0..24`, including `c4Layer` `0..16`). -/
@[expose] def applyK4LayerM4 (idx : ℕ) (A : M4) : M4 :=
  match idx with
  | 1 => ⟨A.r0, A.r1.xor A.r0, A.r2, A.r3⟩
  | 2 => ⟨A.r0.xor A.r1, A.r1, A.r2, A.r3⟩
  | 3 => ⟨A.r0, A.r1, A.r2, A.r3.xor A.r2⟩
  | 4 => ⟨A.r0, A.r1, A.r2.xor A.r3, A.r3⟩
  | 5 => ⟨A.r0, A.r1.xor A.r0, A.r2, A.r3.xor A.r2⟩
  | 6 => ⟨A.r0, A.r1.xor A.r0, A.r2.xor A.r3, A.r3⟩
  | 7 => ⟨A.r0.xor A.r1, A.r1, A.r2, A.r3.xor A.r2⟩
  | 8 => ⟨A.r0.xor A.r1, A.r1, A.r2.xor A.r3, A.r3⟩
  | 9 => ⟨A.r0, A.r1, A.r2.xor A.r0, A.r3⟩
  | 10 => ⟨A.r0.xor A.r2, A.r1, A.r2, A.r3⟩
  | 11 => ⟨A.r0, A.r1, A.r2, A.r3.xor A.r1⟩
  | 12 => ⟨A.r0, A.r1.xor A.r3, A.r2, A.r3⟩
  | 13 => ⟨A.r0, A.r1, A.r2.xor A.r0, A.r3.xor A.r1⟩
  | 14 => ⟨A.r0, A.r1.xor A.r3, A.r2.xor A.r0, A.r3⟩
  | 15 => ⟨A.r0.xor A.r2, A.r1, A.r2, A.r3.xor A.r1⟩
  | 16 => ⟨A.r0.xor A.r2, A.r1.xor A.r3, A.r2, A.r3⟩
  | 17 => ⟨A.r0, A.r1, A.r2, A.r3.xor A.r0⟩
  | 18 => ⟨A.r0.xor A.r3, A.r1, A.r2, A.r3⟩
  | 19 => ⟨A.r0, A.r1, A.r2.xor A.r1, A.r3⟩
  | 20 => ⟨A.r0, A.r1.xor A.r2, A.r2, A.r3⟩
  | 21 => ⟨A.r0, A.r1, A.r2.xor A.r1, A.r3.xor A.r0⟩
  | 22 => ⟨A.r0, A.r1.xor A.r2, A.r2, A.r3.xor A.r0⟩
  | 23 => ⟨A.r0.xor A.r3, A.r1, A.r2.xor A.r1, A.r3⟩
  | 24 => ⟨A.r0.xor A.r3, A.r1.xor A.r2, A.r2, A.r3⟩
  | _ => A

/-- Matrix of `k4Layer idx` applied to `M4.id`. -/
@[expose] def k4LayerMat (idx : ℕ) : M4 := applyK4LayerM4 idx M4.id

theorem toMatrix_applyK4LayerM4 (idx : ℕ) (A : M4) (i j : Fin 4) :
    (applyK4LayerM4 idx A).toMatrix i j =
      applyRawLayer (k4Layer idx) (fun k ↦ A.toMatrix k j) i := by
  by_cases h : idx < 25
  · interval_cases idx <;> fin_cases i <;>
      simp [applyK4LayerM4, k4Layer, c4Layer, applyRawLayer_nil, applyRawLayer_cons,
        M4.toMatrix, M4.row, R4.toVec_xor]
  · have h1 : applyK4LayerM4 idx A = A := by
      unfold applyK4LayerM4; split <;> first | omega | rfl
    have h2 : k4Layer idx = [] := by
      unfold k4Layer c4Layer; split <;> first | omega | (split <;> first | omega | rfl)
    rw [h1, h2]; rfl

/-- Build a `CNOTCircuit grid2x2Graph` from a list of `C_4` layer indices (`< 17`). -/
theorem buildC4Circuit (idxs : List ℕ) (h : ∀ x ∈ idxs, x < 17) :
    ∃ C : CNOTCircuit grid2x2Graph,
      C.depth = idxs.length ∧
      ∀ A : M4, C.toMatrix * A.toMatrix =
        (idxs.foldl (fun acc i ↦ applyK4LayerM4 i acc) A).toMatrix := by
  have hval : validRawCircuit c4Adj (idxs.map c4Layer) = true :=
    (validRawCircuit_map c4Adj c4Layer idxs).mpr (fun x _ ↦ valid_c4Layer x)
  obtain ⟨circ, hdepth, hact⟩ :=
    buildCNOTCircuit_of_valid (Equiv.refl (Fin 4)) c4Adj c4Adj_sound (idxs.map c4Layer) hval
  refine ⟨circ, by rw [hdepth, List.length_map], fun A ↦ ?_⟩
  ext i j
  have hact' := hact A.toMatrix i j
  dsimp only [Equiv.refl_symm, Equiv.refl_apply] at hact'
  rw [hact']
  clear circ hdepth hact hact' hval
  induction idxs generalizing A i with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, applyRawCircuit_cons, List.foldl_cons]
    have hx : x < 17 := h x (List.mem_cons_self ..)
    have htl : ∀ y ∈ tl, y < 17 := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hkc : c4Layer x = k4Layer x := by
      interval_cases x <;> rfl
    have hstep : applyRawLayer (c4Layer x) (fun k ↦ A.toMatrix k j) =
        fun k ↦ (applyK4LayerM4 x A).toMatrix k j := by
      ext k
      rw [hkc, ← toMatrix_applyK4LayerM4 x A k j]
    rw [hstep]
    exact ih htl (applyK4LayerM4 x A) i

/-- Build a `CNOTCircuit (⊤ : SimpleGraph (Fin 4))` from a list of `K_4` layer indices. -/
theorem buildK4Circuit (idxs : List ℕ) :
    ∃ C : CNOTCircuit (⊤ : SimpleGraph (Fin 4)),
      C.depth = idxs.length ∧
      ∀ A : M4, C.toMatrix * A.toMatrix =
        (idxs.foldl (fun acc i ↦ applyK4LayerM4 i acc) A).toMatrix := by
  have hval : validRawCircuit k4Adj (idxs.map k4Layer) = true :=
    (validRawCircuit_map k4Adj k4Layer idxs).mpr (fun x _ ↦ valid_k4Layer x)
  obtain ⟨circ, hdepth, hact⟩ :=
    buildCNOTCircuit_of_valid (Equiv.refl (Fin 4)) k4Adj k4Adj_sound (idxs.map k4Layer) hval
  refine ⟨circ, by rw [hdepth, List.length_map], fun A ↦ ?_⟩
  ext i j
  have hact' := hact A.toMatrix i j
  dsimp only [Equiv.refl_symm, Equiv.refl_apply] at hact'
  rw [hact']
  clear circ hdepth hact hact' hval
  induction idxs generalizing A i with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, applyRawCircuit_cons, List.foldl_cons]
    have hstep : applyRawLayer (k4Layer x) (fun k ↦ A.toMatrix k j) =
        fun k ↦ (applyK4LayerM4 x A).toMatrix k j := by
      ext k
      rw [← toMatrix_applyK4LayerM4 x A k j]
    rw [hstep]
    exact ih (applyK4LayerM4 x A) i

end Papers.arxiv_2303_07302

end
