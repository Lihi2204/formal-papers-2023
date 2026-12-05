module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Papers.arxiv_2308_13342.MatrixPivot

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Chip Firing on Eulerian Directed Multigraphs

Formalizes dollar-game chip firing on strongly connected Eulerian directed multigraphs: unique
stabilization, the Least Action Lemma, equivalence of recurrent, once-per-vertex, and nonempty-loop
criticality, existence and uniqueness of a critical state per zero-sum Laplacian coset, and
canonical group isomorphisms between the critical-state group and both the zero-sum and reduced
Laplacian cokernels under standard Lean axioms. The undirected multigraph dollar game and symmetric
bidirection equivalence are formalized in `Papers.«arxiv-2308.13342».ChipFiringGraph`.

## Main declarations

- `Papers.«arxiv-2308.13342».DollarGameState`, `Papers.«arxiv-2308.13342».CriticalCosetGroup`,
  `Papers.«arxiv-2308.13342».existsUnique_coset_of_mod_rowSpan`.
- `Papers.«arxiv-2308.13342».digraphAdjMatrix`, `Papers.«arxiv-2308.13342».digraphLaplacian`,
  `Papers.«arxiv-2308.13342».IsEulerianDigraph`,
  `Papers.«arxiv-2308.13342».IsStronglyConnectedDigraph`,
  `Papers.«arxiv-2308.13342».vecMul_digraphLaplacian_eq_zero_iff`,
  `Papers.«arxiv-2308.13342».det_digraphReducedLaplacian_pos`.
- `Papers.«arxiv-2308.13342».DigraphChipState`, `Papers.«arxiv-2308.13342».ValidDigraphFiring`,
  `Papers.«arxiv-2308.13342».ValidNonQDigraphFiring`,
  `Papers.«arxiv-2308.13342».validNonQDigraphFiring_count_le`,
  `Papers.«arxiv-2308.13342».existsUnique_isStabilizationDigraph`,
  `Papers.«arxiv-2308.13342».stabilizeDigraph`.
- `Papers.«arxiv-2308.13342».IsCriticalDigraphState`,
  `Papers.«arxiv-2308.13342».isCriticalDigraphState_iff_onceFiring`,
  `Papers.«arxiv-2308.13342».isCriticalDigraphState_iff_loop`,
  `Papers.«arxiv-2308.13342».existsUnique_criticalDigraphState_in_coset`,
  `Papers.«arxiv-2308.13342».CriticalDigraphGroup`,
  `Papers.«arxiv-2308.13342».criticalDigraphGroupEquivZeroSumCokernel`,
  `Papers.«arxiv-2308.13342».criticalDigraphGroupEquivReducedCokernel`.

## Source correspondence

- Merino, Moffatt, and Noble, *The critical group of a combinatorial map* (`arXiv:2308.13342v2`),
  Section 8 (`\label{sec:chip}`), Eulerian digraph critical-state theorem (`\label{psndf}`).
-/

public section

namespace Papers.arxiv_2308_13342

open Matrix

/-! ### 1. Dollar-Game States and Critical Coset Groups -/

section DollarGameBase

variable {V : Type*}

private theorem sum_univ_eq_add_sum_ne [Fintype V] [DecidableEq V] (q : V) (f : V → ℤ) :
    ∑ v : V, f v = f q + ∑ x : {u : V // u ≠ q}, f x.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  refine congrArg (f q + ·) (Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl))

/-- Dollar-game chip-firing state on vertex set `V` with distinguished vertex `q`: an integer
configuration summing to zero that is nonnegative away from `q`. -/
@[ext] structure DollarGameState (V : Type*) [Fintype V] (q : V) where
  /-- Number of chips on each vertex. -/ val : V → ℤ
  /-- Nonnegativity away from `q`. -/ nonneg_of_ne : ∀ v : V, v ≠ q → 0 ≤ val v
  /-- Total chip sum is zero. -/ sum_eq_zero : ∑ v : V, val v = 0

instance instZeroDollarGameState [Fintype V] (q : V) : Zero (DollarGameState V q) :=
  ⟨⟨0, fun _ _ ↦ le_refl 0, by simp⟩⟩
instance instAddDollarGameState [Fintype V] (q : V) : Add (DollarGameState V q) :=
  ⟨fun s₁ s₂ ↦ ⟨s₁.val + s₂.val, fun v hv ↦ add_nonneg (s₁.nonneg_of_ne v hv)
    (s₂.nonneg_of_ne v hv), by simp [Finset.sum_add_distrib, s₁.sum_eq_zero, s₂.sum_eq_zero]⟩⟩
instance instSMulNatDollarGameState [Fintype V] (q : V) : SMul ℕ (DollarGameState V q) :=
  ⟨fun n s ↦ ⟨n • s.val, fun v hv ↦ nsmul_nonneg (s.nonneg_of_ne v hv) n, by
    change ∑ v : V, (n : ℤ) * s.val v = 0; rw [← Finset.mul_sum, s.sum_eq_zero, mul_zero]⟩⟩
instance instAddCommMonoidDollarGameState [Fintype V] (q : V) :
    AddCommMonoid (DollarGameState V q) where
  add_assoc _ _ _ := DollarGameState.ext (add_assoc _ _ _)
  zero_add _ := DollarGameState.ext (zero_add _)
  add_zero _ := DollarGameState.ext (add_zero _)
  nsmul n s := n • s
  nsmul_zero _ := DollarGameState.ext (zero_smul ℕ _)
  nsmul_succ n s := DollarGameState.ext (succ_nsmul s.val n)
  add_comm _ _ := DollarGameState.ext (add_comm _ _)

/-- Zero state has zero chips at every vertex. -/
@[simp, grind =] theorem DollarGameState.val_zero [Fintype V] (q : V) :
    (0 : DollarGameState V q).val = 0 := by rfl
/-- Pointwise addition of chip-firing states. -/
@[simp, grind =] theorem DollarGameState.val_add [Fintype V] (q : V)
    (s₁ s₂ : DollarGameState V q) : (s₁ + s₂).val = s₁.val + s₂.val := by rfl
/-- Natural scalar multiplication of chip-firing states. -/
@[simp, grind =] theorem DollarGameState.val_nsmul [Fintype V] (q : V) (n : ℕ)
    (s : DollarGameState V q) : (n • s).val = n • s.val := by rfl
/-- Embedding of a chip-firing state into `zeroSumSubmodule V`. -/
def DollarGameState.toZeroSum [Fintype V] {q : V} (s : DollarGameState V q) :
    zeroSumSubmodule V := ⟨s.val, mem_zeroSumSubmodule_iff.mpr s.sum_eq_zero⟩
/-- Underlying vector of `DollarGameState.toZeroSum`. -/
@[simp, grind =] theorem DollarGameState.coe_toZeroSum [Fintype V] {q : V}
    (s : DollarGameState V q) : (s.toZeroSum : V → ℤ) = s.val := by rfl
/-- Additivity of `DollarGameState.toZeroSum`. -/
@[simp] theorem DollarGameState.toZeroSum_add [Fintype V] {q : V}
    (s₁ s₂ : DollarGameState V q) : (s₁ + s₂).toZeroSum = s₁.toZeroSum + s₂.toZeroSum := by rfl

/-- Critical-state coset group for predicate `P` having a unique representative per coset in
`zeroSumCokernel M`. -/
@[ext] structure CriticalCosetGroup [Fintype V] (M : Matrix V V ℤ) (q : V)
    (P : DollarGameState V q → Prop) where
  /-- Underlying chip-firing state. -/ state : DollarGameState V q
  /-- Criticality witness. -/ isCritical : P state

/-- Canonical representative of a coset in `CriticalCosetGroup M q P`. -/
noncomputable def CriticalCosetGroup.rep [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c)
    (c : zeroSumCokernel M) : CriticalCosetGroup M q P :=
  ⟨(hU c).choose, (hU c).choose_spec.1.1⟩

/-- The canonical representative `CriticalCosetGroup.rep hU c` projects back to `c`. -/
theorem CriticalCosetGroup.mk_rep [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c)
    (c : zeroSumCokernel M) :
    (Submodule.Quotient.mk (CriticalCosetGroup.rep hU c).state.toZeroSum :
      zeroSumCokernel M) = c :=
  (hU c).choose_spec.1.2

/-- Two elements of `CriticalCosetGroup M q P` with the same coset are equal. -/
theorem CriticalCosetGroup.ext_coset_of [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c)
    {s₁ s₂ : CriticalCosetGroup M q P}
    (h : (Submodule.Quotient.mk s₁.state.toZeroSum : zeroSumCokernel M) =
      Submodule.Quotient.mk s₂.state.toZeroSum) : s₁ = s₂ := by
  ext : 1; exact (hU _).unique ⟨s₁.isCritical, h⟩ ⟨s₂.isCritical, rfl⟩

/-- `AddCommGroup` on `CriticalCosetGroup M q P` induced by unique coset representatives. -/
@[instance_reducible]
noncomputable def CriticalCosetGroup.addCommGroup [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c) :
    AddCommGroup (CriticalCosetGroup M q P) :=
  let zero := CriticalCosetGroup.rep hU 0
  let add (s₁ s₂ : CriticalCosetGroup M q P) :=
    CriticalCosetGroup.rep hU (Submodule.Quotient.mk (s₁.state + s₂.state).toZeroSum)
  let neg (s : CriticalCosetGroup M q P) :=
    CriticalCosetGroup.rep hU (-Submodule.Quotient.mk s.state.toZeroSum)
  let _ : Zero (CriticalCosetGroup M q P) := ⟨zero⟩
  let _ : Add (CriticalCosetGroup M q P) := ⟨add⟩
  let _ : Neg (CriticalCosetGroup M q P) := ⟨neg⟩
  let mkAdd (s₁ s₂ : CriticalCosetGroup M q P) :
      (Submodule.Quotient.mk (add s₁ s₂).state.toZeroSum : zeroSumCokernel M) =
        Submodule.Quotient.mk s₁.state.toZeroSum + Submodule.Quotient.mk s₂.state.toZeroSum :=
    (CriticalCosetGroup.mk_rep hU _).trans
      (by rw [DollarGameState.toZeroSum_add, Submodule.Quotient.mk_add])
  { zero := zero, add := add, neg := neg, nsmul := nsmulRec, zsmul := zsmulRec
    add_assoc := fun a b c ↦ CriticalCosetGroup.ext_coset_of hU <| by
      change (Submodule.Quotient.mk (add (add a b) c).state.toZeroSum : zeroSumCokernel M) =
        Submodule.Quotient.mk (add a (add b c)).state.toZeroSum
      rw [mkAdd, mkAdd, mkAdd, mkAdd, add_assoc]
    zero_add := fun a ↦ CriticalCosetGroup.ext_coset_of hU <| by
      change (Submodule.Quotient.mk (add zero a).state.toZeroSum : zeroSumCokernel M) =
        Submodule.Quotient.mk a.state.toZeroSum
      rw [mkAdd, CriticalCosetGroup.mk_rep hU 0, zero_add]
    add_zero := fun a ↦ CriticalCosetGroup.ext_coset_of hU <| by
      change (Submodule.Quotient.mk (add a zero).state.toZeroSum : zeroSumCokernel M) =
        Submodule.Quotient.mk a.state.toZeroSum
      rw [mkAdd, CriticalCosetGroup.mk_rep hU 0, add_zero]
    neg_add_cancel := fun a ↦ CriticalCosetGroup.ext_coset_of hU <| by
      change (Submodule.Quotient.mk (add (neg a) a).state.toZeroSum : zeroSumCokernel M) =
        Submodule.Quotient.mk zero.state.toZeroSum
      rw [mkAdd, CriticalCosetGroup.mk_rep hU _, neg_add_cancel, CriticalCosetGroup.mk_rep hU 0]
    add_comm := fun a b ↦ CriticalCosetGroup.ext_coset_of hU <| by
      change (Submodule.Quotient.mk (add a b).state.toZeroSum : zeroSumCokernel M) =
        Submodule.Quotient.mk (add b a).state.toZeroSum
      rw [mkAdd, mkAdd, add_comm] }

/-- Canonical isomorphism `CriticalCosetGroup M q P ≃+ zeroSumCokernel M`. -/
noncomputable def CriticalCosetGroup.equivZeroSumCokernel [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c) :
    let _ := CriticalCosetGroup.addCommGroup hU
    CriticalCosetGroup M q P ≃+ zeroSumCokernel M :=
  let _ := CriticalCosetGroup.addCommGroup hU
  { toFun := fun s ↦ Submodule.Quotient.mk s.state.toZeroSum
    invFun := CriticalCosetGroup.rep hU
    left_inv := fun _ ↦ CriticalCosetGroup.ext_coset_of hU (CriticalCosetGroup.mk_rep hU _)
    right_inv := CriticalCosetGroup.mk_rep hU
    map_add' := fun s₁ s₂ ↦ (CriticalCosetGroup.mk_rep hU _).trans
      (by rw [DollarGameState.toZeroSum_add, Submodule.Quotient.mk_add]) }

/-- The zero element of `CriticalCosetGroup M q P` represents the zero coset. -/
theorem CriticalCosetGroup.mk_zero [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c) :
    let _ := CriticalCosetGroup.addCommGroup hU
    (Submodule.Quotient.mk (0 : CriticalCosetGroup M q P).state.toZeroSum :
      zeroSumCokernel M) = 0 :=
  CriticalCosetGroup.mk_rep hU 0

/-- Addition in `CriticalCosetGroup M q P` maps to coset addition. -/
theorem CriticalCosetGroup.mk_add [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c)
    (s₁ s₂ : CriticalCosetGroup M q P) :
    let _ := CriticalCosetGroup.addCommGroup hU
    (Submodule.Quotient.mk (s₁ + s₂).state.toZeroSum : zeroSumCokernel M) =
      Submodule.Quotient.mk s₁.state.toZeroSum + Submodule.Quotient.mk s₂.state.toZeroSum :=
  (CriticalCosetGroup.mk_rep hU _).trans
    (by rw [DollarGameState.toZeroSum_add, Submodule.Quotient.mk_add])

/-- Negation in `CriticalCosetGroup M q P` maps to coset negation. -/
theorem CriticalCosetGroup.mk_neg [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c)
    (s : CriticalCosetGroup M q P) :
    let _ := CriticalCosetGroup.addCommGroup hU
    (Submodule.Quotient.mk (-s).state.toZeroSum : zeroSumCokernel M) =
      -Submodule.Quotient.mk s.state.toZeroSum :=
  CriticalCosetGroup.mk_rep hU _

/-- Evaluation of `CriticalCosetGroup.equivZeroSumCokernel`. -/
@[simp] theorem CriticalCosetGroup.equivZeroSumCokernel_apply [Fintype V] {M : Matrix V V ℤ}
    {q : V} {P : DollarGameState V q → Prop}
    (hU : ∀ c : zeroSumCokernel M, ∃! s, P s ∧ Submodule.Quotient.mk s.toZeroSum = c)
    (s : CriticalCosetGroup M q P) :
    CriticalCosetGroup.equivZeroSumCokernel hU s = Submodule.Quotient.mk s.state.toZeroSum := by
  rfl

/-- Transfers a unique coset-representative theorem from `zeroSumSubmodule V` modulo `rowSpan M`
to `zeroSumCokernel M`. -/
theorem existsUnique_coset_of_mod_rowSpan [Fintype V] {M : Matrix V V ℤ} {q : V}
    {P : DollarGameState V q → Prop}
    (hMod : ∀ z : zeroSumSubmodule V,
      ∃! s : DollarGameState V q, P s ∧ s.val - z.1 ∈ rowSpan M)
    (c : zeroSumCokernel M) :
    ∃! s : DollarGameState V q, P s ∧ Submodule.Quotient.mk s.toZeroSum = c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hiff : ∀ s : DollarGameState V q,
      (Submodule.Quotient.mk s.toZeroSum : zeroSumCokernel M) = Submodule.Quotient.mk z ↔
        s.val - z.1 ∈ rowSpan M := fun s ↦ by
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]; rfl
  simpa only [hiff] using hMod z

end DollarGameBase

/-! ### 2. Directed Adjacency, Unweighted Laplacian, Eulerian & Strongly Connected Digraphs -/

section DigraphLaplacian

variable {V E : Type*}

/-- Directed adjacency matrix `Θ(G)`, counting directed edges from `u` to `v`. -/
def digraphAdjMatrix [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Matrix V V ℤ :=
  Matrix.of fun u v ↦ (((G.outEdges u).filter (fun e ↦ G.tgt e = v)).card : ℤ)

/-- Entrywise formula for `digraphAdjMatrix`. -/
@[simp, grind =] theorem digraphAdjMatrix_apply [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (u v : V) :
    digraphAdjMatrix G u v = (((G.outEdges u).filter (fun e ↦ G.tgt e = v)).card : ℤ) := by rfl

private theorem filter_outEdges_tgt_eq_filter_inEdges_src [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (u v : V) :
    (G.outEdges u).filter (fun e ↦ G.tgt e = v) = (G.inEdges v).filter (fun e ↦ G.src e = u) := by
  ext e; simp [G.mem_outEdges, G.mem_inEdges, and_comm]

/-- Column `v` of `digraphAdjMatrix G` sums to `(G.indeg v : ℤ)`. -/
theorem sum_col_digraphAdjMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) : ∑ u : V, digraphAdjMatrix G u v = (G.indeg v : ℤ) := by
  simp only [digraphAdjMatrix_apply, filter_outEdges_tgt_eq_filter_inEdges_src, ← Nat.cast_sum,
    G.indeg_def]
  exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise (f := G.src) (s := G.inEdges v)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Unweighted outgoing Laplacian matrix `Δ(G)` of a directed multigraph `G`. -/
def digraphLaplacian [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Matrix V V ℤ :=
  G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))

/-- Definitional expansion of `digraphLaplacian`. -/
theorem digraphLaplacian_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    digraphLaplacian G = G.outLaplacianMatrix (fun _ ↦ (1 : ℤ)) := by rfl

/-- Entrywise formula for `digraphLaplacian`. -/
@[simp, grind =] theorem digraphLaplacian_apply [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (u v : V) :
    digraphLaplacian G u v = (if u = v then (G.outdeg u : ℤ) else 0) - digraphAdjMatrix G u v := by
  simp [digraphLaplacian, G.outdeg_def]

/-- Decomposition `Δ(G) = diag(d⁺) - Θ(G)` of the unweighted directed Laplacian. -/
theorem digraphLaplacian_eq_diagonal_sub_adj [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    digraphLaplacian G = Matrix.diagonal (fun v ↦ (G.outdeg v : ℤ)) - digraphAdjMatrix G := by
  ext u v; simp [Matrix.diagonal_apply]

/-- Reduced outgoing Laplacian `Δ^q(G)` obtained by deleting row and column `q`. -/
abbrev digraphReducedLaplacian [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (q : V) :
    Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℤ :=
  (digraphLaplacian G).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `digraphReducedLaplacian`. -/
theorem digraphReducedLaplacian_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (q : V) :
    digraphReducedLaplacian G q = (digraphLaplacian G).submatrix Subtype.val Subtype.val := by rfl

/-- Zero-sum Laplacian cokernel `(ℤ^V ∩ 1^⊥) / ⟨Δ(G)⟩` of a directed multigraph. -/
abbrev DigraphZeroSumCokernel [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) : Type _ := zeroSumCokernel (digraphLaplacian G)

/-- Reduced Laplacian cokernel `K(G) = ℤ^{V \ {q}} / ⟨Δ^q(G)⟩` of a directed multigraph. -/
abbrev DigraphCriticalGroup [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (q : V) : Type _ := rowCokernel (digraphReducedLaplacian G q)

/-- Every row of `digraphLaplacian G` sums to zero. -/
theorem sum_row_digraphLaplacian [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (u : V) : ∑ v : V, digraphLaplacian G u v = 0 :=
  G.sum_row_outLaplacianMatrix (fun _ ↦ (1 : ℤ)) u

/-- A directed multigraph is Eulerian if every vertex has equal indegree and outdegree. -/
def IsEulerianDigraph [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Prop :=
  ∀ v : V, G.indeg v = G.outdeg v

/-- Definitional characterization of `IsEulerianDigraph`. -/
@[simp, grind =] theorem isEulerianDigraph_iff [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) : IsEulerianDigraph G ↔ ∀ v : V, G.indeg v = G.outdeg v := by rfl

/-- Every column of `digraphLaplacian G` sums to zero when `G` is Eulerian. -/
theorem sum_col_digraphLaplacian_of_eulerian [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (hEuler : IsEulerianDigraph G) (v : V) :
    ∑ u : V, digraphLaplacian G u v = 0 := by
  simp only [digraphLaplacian_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sum_col_digraphAdjMatrix, hEuler v, sub_self]

/-- The all-ones vector lies in the left kernel of `digraphLaplacian G` when `G` is Eulerian. -/
theorem ones_vecMul_digraphLaplacian_of_eulerian [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (hEuler : IsEulerianDigraph G) :
    (fun _ : V ↦ (1 : ℤ)) ᵥ* digraphLaplacian G = 0 := by
  ext v; simpa [vecMul, dotProduct] using sum_col_digraphLaplacian_of_eulerian G hEuler v

/-- A directed multigraph is strongly connected if every pair of vertices is joined by a walk. -/
def IsStronglyConnectedDigraph [Fintype E] (G : DirectedMultigraph V E) : Prop :=
  ∀ u v : V, G.ReachesIn Finset.univ u v

/-- Definitional characterization of `IsStronglyConnectedDigraph`. -/
@[simp, grind =] theorem isStronglyConnectedDigraph_iff [Fintype E] (G : DirectedMultigraph V E) :
    IsStronglyConnectedDigraph G ↔ ∀ u v : V, G.ReachesIn Finset.univ u v := by rfl

private theorem vecMul_digraphLaplacian_apply [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (c : V → ℤ) (v : V) :
    (c ᵥ* digraphLaplacian G) v =
      c v * (G.outdeg v : ℤ) - ∑ u : V, c u * digraphAdjMatrix G u v := by
  change (∑ u : V, c u * digraphLaplacian G u v) = _
  simp [digraphLaplacian_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left-kernel characterization for strongly connected Eulerian digraphs: `c ᵥ* Δ(G) = 0` iff `c`
is constant across all vertices. -/
theorem vecMul_digraphLaplacian_eq_zero_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (hEuler : IsEulerianDigraph G)
    (hSC : IsStronglyConnectedDigraph G) (c : V → ℤ) :
    c ᵥ* digraphLaplacian G = 0 ↔ ∀ u v : V, c u = c v := by
  refine ⟨fun hc u v ↦ ?_, fun hconst ↦ ?_⟩
  · obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ c ⟨u, Finset.mem_univ u⟩
    suffices hall : ∀ x : V, c x = c v₀ by rw [hall u, hall v]
    have hstep : ∀ {y : V}, c y = c v₀ → ∀ e ∈ G.inEdges y, c (G.src e) = c v₀ := by
      intro y hy e he
      have hin : ∑ x : V, c x * digraphAdjMatrix G x y = ∑ e' ∈ G.inEdges y, c (G.src e') := by
        simp only [digraphAdjMatrix_apply, filter_outEdges_tgt_eq_filter_inEdges_src]
        rw [← Finset.sum_fiberwise_of_maps_to (g := G.src) (s := G.inEdges y) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _) (fun e' ↦ c (G.src e'))]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun e' he' ↦ by rw [(Finset.mem_filter.mp he').2]
      have hcy := congrFun hc y
      rw [vecMul_digraphLaplacian_apply, hin, ← hEuler y, G.indeg_def, mul_comm,
        ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib, Pi.zero_apply] at hcy
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        sub_nonneg.mpr (hy ▸ hv₀ (G.src e') (Finset.mem_univ _))).mp hcy e he]
    have hwalk : ∀ {a b : V}, G.DirectedWalk Finset.univ a b → c b = c v₀ → c a = c v₀ := by
      intro a b p; induction p with
      | nil => exact id
      | cons e _ hs ht _ ih =>
        subst hs ht; exact fun hb ↦ hstep (ih hb) e ((G.mem_inEdges _ e).mpr rfl)
    intro x; obtain ⟨p⟩ := (G.reachesIn_iff_nonempty_directedWalk Finset.univ x v₀).mp (hSC x v₀)
    exact hwalk p rfl
  · by_cases hV : Nonempty V
    · obtain ⟨u₀⟩ := hV
      rw [show c = c u₀ • (fun _ : V ↦ (1 : ℤ)) from funext fun v ↦ by simp [hconst v u₀],
        smul_vecMul, ones_vecMul_digraphLaplacian_of_eulerian G hEuler, smul_zero]
    · ext v; exact False.elim (hV ⟨v⟩)

/-- Every strongly connected finite directed multigraph has `det Δ^q(G) > 0`. -/
theorem det_digraphReducedLaplacian_pos [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (hSC : IsStronglyConnectedDigraph G) (q : V) :
    0 < (digraphReducedLaplacian G q).det := by
  classical
  have hex : ∀ u : V, ∃ n : ℕ, ∃ p : G.DirectedWalk Finset.univ u q, p.length = n := fun u ↦
    let ⟨p⟩ := (G.reachesIn_iff_nonempty_directedWalk Finset.univ u q).mp (hSC u q)
    ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun u ↦ Nat.find (hex u)
  have hstep : ∀ v : {x : V // x ≠ q}, ∃ e : E, G.src e = v.1 ∧ dist (G.tgt e) < dist v.1 := by
    intro v; obtain ⟨p, hp⟩ := Nat.find_spec (hex v.1)
    suffices haux : ∀ {r : V} (w : G.DirectedWalk Finset.univ v.1 r),
        r = q → w.length = dist v.1 →
        ∃ e : E, G.src e = v.1 ∧ dist (G.tgt e) < dist v.1 from haux p rfl hp
    intro r w hr hw; cases w with
    | nil => exact absurd hr v.2
    | cons e _ hs ht p' =>
      subst ht hr
      have hle : dist (G.tgt e) ≤ p'.length := Nat.find_min' (hex _) ⟨p', rfl⟩
      have hlen := DirectedMultigraph.DirectedWalk.length_cons e ‹_› hs rfl p'
      exact ⟨e, hs, by omega⟩
  let φ : {x : V // x ≠ q} → E := fun v ↦ (hstep v).choose
  have hreach : ∀ n x, dist x = n →
      Relation.ReflTransGen (fun a b ↦ ∃ ha : a ≠ q, G.tgt (φ ⟨a, ha⟩) = b) x q := fun n ↦ by
    induction n using Nat.strongRecOn with | ind n ih =>
    intro x hx; by_cases hxq : x = q
    · subst hxq; exact .refl
    · exact .head ⟨hxq, rfl⟩ (ih _ (hx ▸ (hstep ⟨x, hxq⟩).choose_spec.2) _ rfl)
  let T := (G.inArborescenceEquivAcyclicChoice q).symm ⟨φ, (G.isAcyclicChoice_def q φ).mpr
    ⟨fun v ↦ (hstep v).choose_spec.1, fun v ↦ hreach (dist v.1) v.1 rfl⟩⟩
  dsimp only [digraphReducedLaplacian]
  rw [digraphLaplacian_def, G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum,
    G.arborescenceWeightSum_one]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨T.1, @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr ⟨Finset.mem_univ _, T.2⟩⟩)

/-- Dollar-game chip-firing state on a directed multigraph `G` with distinguished vertex `q`. -/
abbrev DigraphChipState [Fintype V] (_G : DirectedMultigraph V E) (q : V) : Type _ :=
  DollarGameState V q

/-- Configuration obtained by firing vertex `v` in `G`. -/
def fireDigraphVertex [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (s : V → ℤ)
    (v : V) : V → ℤ :=
  fun u ↦ if u = v then s u - (G.outdeg u : ℤ) + digraphAdjMatrix G u u
    else s u + digraphAdjMatrix G v u

/-- Entrywise formula for `fireDigraphVertex`. -/
@[simp, grind =] theorem fireDigraphVertex_apply [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (s : V → ℤ) (v u : V) :
    fireDigraphVertex G s v u =
      if u = v then s u - (G.outdeg u : ℤ) + digraphAdjMatrix G u u
      else s u + digraphAdjMatrix G v u := by rfl

/-- Firing vertex `v` subtracts row `v` of `digraphLaplacian G`. -/
theorem fireDigraphVertex_eq_sub_laplacianRow [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (s : V → ℤ) (v : V) :
    fireDigraphVertex G s v = s - digraphLaplacian G v := by
  ext u; by_cases huv : u = v
  · simp [huv]; ring
  · simp [huv, Ne.symm huv]

end DigraphLaplacian

/-! ### 3. Digraph Firing Sequences, Least Action & Unique Stabilization -/

section DigraphStabilization

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Legal firing condition on `DigraphChipState G q`: `v ≠ q` fires when `outdeg v ≤ s v`, and `q`
fires iff no other vertex can fire. -/
def CanFireDigraphVertex (G : DirectedMultigraph V E) (q : V) (s : DigraphChipState G q) (v : V) :
    Prop :=
  if v = q then ∀ u : V, u ≠ q → s.val u < (G.outdeg u : ℤ) else (G.outdeg v : ℤ) ≤ s.val v

/-- Firing rule for `v ≠ q`. -/
@[simp] theorem canFireDigraphVertex_of_ne (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) {v : V} (hv : v ≠ q) :
    CanFireDigraphVertex G q s v ↔ (G.outdeg v : ℤ) ≤ s.val v := by
  simp [CanFireDigraphVertex, hv]

/-- Firing rule at `q`. -/
@[simp] theorem canFireDigraphVertex_self (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) :
    CanFireDigraphVertex G q s q ↔ ∀ u : V, u ≠ q → s.val u < (G.outdeg u : ℤ) := by
  simp [CanFireDigraphVertex]

/-- The distinguished vertex `q` can fire iff no vertex `u ≠ q` can fire. -/
theorem canFireDigraphVertex_q_iff (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) :
    CanFireDigraphVertex G q s q ↔ ∀ u : V, u ≠ q → ¬ CanFireDigraphVertex G q s u := by
  rw [canFireDigraphVertex_self]
  exact forall₂_congr fun u hu ↦ by simp [canFireDigraphVertex_of_ne G q s hu]

/-- Firing a legally firable vertex preserves the `DigraphChipState` invariants. -/
def fireDigraphState (G : DirectedMultigraph V E) (q : V) (s : DigraphChipState G q) (v : V)
    (h : CanFireDigraphVertex G q s v) : DigraphChipState G q where
  val := fireDigraphVertex G s.val v
  nonneg_of_ne u hu := by
    rw [fireDigraphVertex_apply]; split_ifs with huv
    · subst huv; have hdiag : 0 ≤ digraphAdjMatrix G u u := Nat.cast_nonneg _
      linarith [(canFireDigraphVertex_of_ne G q s hu).mp h]
    · exact add_nonneg (s.nonneg_of_ne u hu) (Nat.cast_nonneg _)
  sum_eq_zero := by
    rw [fireDigraphVertex_eq_sub_laplacianRow]
    change ∑ u : V, (s.val u - digraphLaplacian G v u) = 0
    rw [Finset.sum_sub_distrib, s.sum_eq_zero, sum_row_digraphLaplacian, sub_zero]

/-- Underlying vector of `fireDigraphState`. -/
@[simp, grind =] theorem val_fireDigraphState (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) (v : V) (h : CanFireDigraphVertex G q s v) :
    (fireDigraphState G q s v h).val = fireDigraphVertex G s.val v := by rfl

/-- A chip-firing state is stable if `s(v) < d⁺(v)` for all `v ≠ q`. -/
def IsStableDigraphState (G : DirectedMultigraph V E) (q : V) (s : DigraphChipState G q) : Prop :=
  ∀ v : V, v ≠ q → s.val v < (G.outdeg v : ℤ)

/-- Definitional characterization of `IsStableDigraphState`. -/
@[simp, grind =] theorem isStableDigraphState_iff (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) :
    IsStableDigraphState G q s ↔ ∀ v : V, v ≠ q → s.val v < (G.outdeg v : ℤ) := by rfl

/-- Legal firing sequence of vertices on `G` with distinguished vertex `q`. -/
inductive ValidDigraphFiring (G : DirectedMultigraph V E) (q : V) :
    DigraphChipState G q → List V → DigraphChipState G q → Prop
  | nil (s : DigraphChipState G q) : ValidDigraphFiring G q s [] s
  | cons {s s' : DigraphChipState G q} {v : V} {vs : List V} (hv : CanFireDigraphVertex G q s v)
      (hvs : ValidDigraphFiring G q (fireDigraphState G q s v hv) vs s') :
      ValidDigraphFiring G q s (v :: vs) s'

/-- Legal firing sequence of vertices in `V \ {q}` (used for stabilization). -/
inductive ValidNonQDigraphFiring (G : DirectedMultigraph V E) (q : V) :
    DigraphChipState G q → List V → DigraphChipState G q → Prop
  | nil (s : DigraphChipState G q) : ValidNonQDigraphFiring G q s [] s
  | cons {s s' : DigraphChipState G q} {v : V} {vs : List V} (hne : v ≠ q)
      (hv : CanFireDigraphVertex G q s v)
      (hvs : ValidNonQDigraphFiring G q (fireDigraphState G q s v hv) vs s') :
      ValidNonQDigraphFiring G q s (v :: vs) s'

/-- Every non-`q` firing sequence is a valid firing sequence. -/
theorem ValidNonQDigraphFiring.toValid {G : DirectedMultigraph V E} {q : V}
    {s s' : DigraphChipState G q} {seq : List V} (h : ValidNonQDigraphFiring G q s seq s') :
    ValidDigraphFiring G q s seq s' := by
  induction h with | nil s => exact .nil s | cons _ hv _ ih => exact .cons hv ih

/-- Concatenation of non-`q` firing sequences. -/
theorem ValidNonQDigraphFiring.append {G : DirectedMultigraph V E} {q : V}
    {s₁ s₂ s₃ : DigraphChipState G q} {l₁ l₂ : List V}
    (h₁ : ValidNonQDigraphFiring G q s₁ l₁ s₂) (h₂ : ValidNonQDigraphFiring G q s₂ l₂ s₃) :
    ValidNonQDigraphFiring G q s₁ (l₁ ++ l₂) s₃ := by
  induction h₁ with | nil _ => exact h₂ | cons hne hv _ ih => exact .cons hne hv (ih h₂)

/-- Vertex `q` never occurs in a `ValidNonQDigraphFiring` sequence. -/
theorem ValidNonQDigraphFiring.count_q_eq_zero {G : DirectedMultigraph V E} {q : V}
    {s s' : DigraphChipState G q} {seq : List V} (h : ValidNonQDigraphFiring G q s seq s') :
    seq.count q = 0 := by
  induction h with | nil _ => rfl | cons hne _ _ ih => simp [hne, ih]

/-- Adding any valid state preserves legal non-`q` firing sequences. -/
theorem ValidNonQDigraphFiring.add_right {G : DirectedMultigraph V E} {q : V}
    {s s' : DigraphChipState G q} {seq : List V} (h : ValidNonQDigraphFiring G q s seq s')
    (t : DigraphChipState G q) : ValidNonQDigraphFiring G q (s + t) seq (s' + t) := by
  induction h with
  | nil s => exact .nil (s + t)
  | @cons s _ v vs hne hv _ ih =>
    have hv' : CanFireDigraphVertex G q (s + t) v := (canFireDigraphVertex_of_ne G q _ hne).mpr <|
      le_add_of_le_of_nonneg ((canFireDigraphVertex_of_ne G q s hne).mp hv) (t.nonneg_of_ne v hne)
    have hstep : fireDigraphState G q (s + t) v hv' = fireDigraphState G q s v hv + t := by
      ext u; simp only [val_fireDigraphState, DollarGameState.val_add,
        fireDigraphVertex_eq_sub_laplacianRow, Pi.sub_apply, Pi.add_apply]; ring
    exact .cons hne hv' (hstep ▸ ih)

private theorem single_one_vecMul (M : Matrix V V ℤ) (v : V) :
    (Pi.single v (1 : ℤ) : V → ℤ) ᵥ* M = M v := by
  ext u; change (∑ x : V, (Pi.single v (1 : ℤ) : V → ℤ) x * M x u) = M v u
  rw [Finset.sum_eq_single v] <;> simp +contextual

/-- Any valid firing sequence subtracts `count ᵥ* Δ(G)` from the initial chip vector. -/
theorem validDigraphFiring_sub_eq {G : DirectedMultigraph V E} {q : V}
    {s s' : DigraphChipState G q} {seq : List V} (h : ValidDigraphFiring G q s seq s') :
    s'.val = s.val - (fun v ↦ (seq.count v : ℤ)) ᵥ* digraphLaplacian G := by
  induction h with
  | nil _ => ext u; simp [vecMul]
  | @cons s _ v vs hv _ ih =>
    rw [ih, val_fireDigraphState, fireDigraphVertex_eq_sub_laplacianRow]
    have hcount : (fun x : V ↦ (((v :: vs).count x : ℕ) : ℤ)) =
        (fun x : V ↦ (vs.count x : ℤ)) + (Pi.single v (1 : ℤ) : V → ℤ) := by
      ext x; by_cases hxv : x = v <;> simp [hxv, Ne.symm, List.count_cons_self]
    rw [hcount, add_vecMul, single_one_vecMul]
    ext u; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Least Action Lemma for non-`q` chip firing on directed multigraphs. -/
theorem validNonQDigraphFiring_count_le {G : DirectedMultigraph V E} {q : V}
    {s s₁ : DigraphChipState G q} {seq : List V} (hseq : ValidNonQDigraphFiring G q s seq s₁)
    {g : V → ℕ} (hgq : g q = 0)
    (hw : ∀ v : V, v ≠ q →
      (s.val - (fun u ↦ (g u : ℤ)) ᵥ* digraphLaplacian G) v < (G.outdeg v : ℤ)) :
    ∀ v : V, seq.count v ≤ g v := by
  induction hseq generalizing g with
  | nil _ => intro _; exact Nat.zero_le _
  | @cons s _ v vs hne hv _ ih =>
    have hgv_pos : 1 ≤ g v := by
      by_contra h0; have hwv := hw v hne
      have hfire := (canFireDigraphVertex_of_ne G q s hne).mp hv
      have hnn : 0 ≤ ∑ u : V, (g u : ℤ) * digraphAdjMatrix G u v :=
        Finset.sum_nonneg fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      simp only [Pi.sub_apply, vecMul_digraphLaplacian_apply, Nat.eq_zero_of_not_pos h0,
        Nat.cast_zero, zero_mul, zero_sub] at hwv; linarith
    let g' : V → ℕ := Function.update g v (g v - 1)
    have hvec : (fun u ↦ (g' u : ℤ)) = (fun u ↦ (g u : ℤ)) - (Pi.single v (1 : ℤ) : V → ℤ) := by
      ext u; by_cases huv : u = v <;> simp [g', huv, Nat.cast_sub hgv_pos]
    have heq : (fireDigraphState G q s v hv).val - (fun u ↦ (g' u : ℤ)) ᵥ* digraphLaplacian G =
        s.val - (fun u ↦ (g u : ℤ)) ᵥ* digraphLaplacian G := by
      rw [val_fireDigraphState, fireDigraphVertex_eq_sub_laplacianRow, hvec, sub_vecMul,
        single_one_vecMul]; ext u; simp only [Pi.sub_apply]; ring
    have hbound := ih (g := g') (by simp [g', Ne.symm hne, hgq]) (fun x hx ↦ heq ▸ hw x hx)
    intro u; by_cases huv : u = v
    · subst huv; have hbu := hbound u; simp only [g', Function.update_self] at hbu
      rw [List.count_cons_self]; omega
    · simpa [List.count_cons_of_ne (Ne.symm huv), g', huv] using hbound u

/-- `s₀` is a stabilization of `s` if `s₀` is stable and reachable from `s` by non-`q` firings. -/
def IsStabilizationDigraph (G : DirectedMultigraph V E) (q : V) (s s₀ : DigraphChipState G q) :
    Prop :=
  IsStableDigraphState G q s₀ ∧ ∃ seq : List V, ValidNonQDigraphFiring G q s seq s₀

/-- Definitional characterization of `IsStabilizationDigraph`. -/
@[simp, grind =] theorem isStabilizationDigraph_iff (G : DirectedMultigraph V E) (q : V)
    (s s₀ : DigraphChipState G q) :
    IsStabilizationDigraph G q s s₀ ↔
      IsStableDigraphState G q s₀ ∧ ∃ seq : List V, ValidNonQDigraphFiring G q s seq s₀ := by rfl

/-- Stabilization of a state on a directed multigraph is unique whenever it exists. -/
theorem IsStabilizationDigraph.unique {G : DirectedMultigraph V E} {q : V}
    {s s₁ s₂ : DigraphChipState G q} (h₁ : IsStabilizationDigraph G q s s₁)
    (h₂ : IsStabilizationDigraph G q s s₂) : s₁ = s₂ := by
  obtain ⟨hst₁, seq₁, hseq₁⟩ := h₁; obtain ⟨hst₂, seq₂, hseq₂⟩ := h₂
  have hsub₁ := validDigraphFiring_sub_eq hseq₁.toValid
  have hsub₂ := validDigraphFiring_sub_eq hseq₂.toValid
  have hle₁ := validNonQDigraphFiring_count_le hseq₁ hseq₂.count_q_eq_zero
    fun v hv ↦ hsub₂ ▸ hst₂ v hv
  have hle₂ := validNonQDigraphFiring_count_le hseq₂ hseq₁.count_q_eq_zero
    fun v hv ↦ hsub₁ ▸ hst₁ v hv
  ext v; rw [hsub₁, hsub₂, show (fun v : V ↦ (seq₁.count v : ℤ)) = fun v : V ↦ (seq₂.count v : ℤ)
    from funext fun v ↦ congrArg Nat.cast (le_antisymm (hle₁ v) (hle₂ v))]

private theorem val_le_neg_val_q_of_validNonQ {G : DirectedMultigraph V E} {q : V}
    {s s' : DigraphChipState G q} {seq : List V} (h : ValidNonQDigraphFiring G q s seq s')
    (w : V) : s'.val w ≤ -s.val q := by
  have hq_le : s.val q ≤ s'.val q := by
    induction h with
    | nil _ => exact le_rfl
    | @cons s _ v _ hne _ _ ih =>
      refine le_trans ?_ ih
      rw [val_fireDigraphState, fireDigraphVertex_apply,
        ite_eq_right_iff.mpr fun hq ↦ absurd hq.symm hne]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hs'q : -s'.val q = ∑ u ∈ Finset.univ.erase q, s'.val u := by
    have h0 := s'.sum_eq_zero; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at h0; linarith
  have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase q, s'.val u :=
    Finset.sum_nonneg fun u hu ↦ s'.nonneg_of_ne u (Finset.ne_of_mem_erase hu)
  by_cases hwq : w = q; · subst hwq; linarith
  · linarith [Finset.single_le_sum (fun u hu ↦ s'.nonneg_of_ne u (Finset.ne_of_mem_erase hu))
      (Finset.mem_erase.mpr ⟨hwq, Finset.mem_univ w⟩)]

private def walkCountBound {G : DirectedMultigraph V E} {q : V} (s : DigraphChipState G q) :
    {v u : V} → G.DirectedWalk Finset.univ v u → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons e _ _ _ p =>
      (-s.val q).toNat + (-s.val (G.tgt e)).toNat + walkCountBound s p * G.outdeg (G.tgt e)

private theorem count_le_walkCountBound {G : DirectedMultigraph V E} {q : V}
    {s s' : DigraphChipState G q} {seq : List V} (hseq : ValidNonQDigraphFiring G q s seq s') :
    ∀ {v u : V} (p : G.DirectedWalk Finset.univ v u), u = q →
      seq.count v ≤ walkCountBound s p := by
  intro v u p hu; induction p with
  | nil _ => subst hu; simp [walkCountBound, hseq.count_q_eq_zero]
  | @cons a _ _ e _ hs ht p' ih =>
    by_cases haq : a = q; · subst haq; simp [hseq.count_q_eq_zero]
    · have hb : seq.count (G.tgt e) ≤ walkCountBound s p' := ht ▸ ih hu
      have hsub := congrFun (validDigraphFiring_sub_eq hseq.toValid) (G.tgt e)
      simp only [Pi.sub_apply, vecMul_digraphLaplacian_apply] at hsub
      have hadj : 1 ≤ digraphAdjMatrix G a (G.tgt e) := Nat.cast_le.mpr (Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨(G.mem_outEdges a e).mpr hs, rfl⟩⟩)
      have hadj_nn : ∀ x : V, 0 ≤ digraphAdjMatrix G x (G.tgt e) := fun _ ↦ Nat.cast_nonneg _
      have hterm : (seq.count a : ℤ) ≤
          ∑ x : V, (seq.count x : ℤ) * digraphAdjMatrix G x (G.tgt e) :=
        le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hadj) (Finset.single_le_sum
          (fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (hadj_nn x)) (Finset.mem_univ a))
      have hmul : (seq.count (G.tgt e) : ℤ) * (G.outdeg (G.tgt e) : ℤ) ≤
          (walkCountBound s p' : ℤ) * (G.outdeg (G.tgt e) : ℤ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)
      have htop := val_le_neg_val_q_of_validNonQ hseq (G.tgt e)
      have hcount_int : (seq.count a : ℤ) ≤ (((-s.val q).toNat : ℤ) +
          ((-s.val (G.tgt e)).toNat : ℤ) +
          (walkCountBound s p' : ℤ) * (G.outdeg (G.tgt e) : ℤ)) := by
        linarith [Int.self_le_toNat (-s.val q), Int.self_le_toNat (-s.val (G.tgt e))]
      exact Nat.cast_le (α := ℤ).mp (by simpa [walkCountBound] using hcount_int)

/-- Every state on a strongly connected finite directed multigraph has a unique stabilization. -/
theorem existsUnique_isStabilizationDigraph (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) :
    ∃! s₀ : DigraphChipState G q, IsStabilizationDigraph G q s s₀ := by
  classical
  have hsum_len : ∀ seq : List V, ∑ v : V, seq.count v = seq.length := fun seq ↦ by
    induction seq with
    | nil => simp
    | cons v vs ih =>
      rw [Finset.sum_congr rfl fun u _ ↦ show (v :: vs).count u =
        vs.count u + if u = v then 1 else 0 from by by_cases huv : u = v <;> simp [huv, Ne.symm],
        Finset.sum_add_distrib, ih]; simp
  let wChoice : ∀ v : V, G.DirectedWalk Finset.univ v q := fun v ↦
    Classical.choice ((G.reachesIn_iff_nonempty_directedWalk Finset.univ v q).mp (hSC v q))
  let M : ℕ := ∑ v : V, walkCountBound s (wChoice v)
  have hex_from : ∀ k : ℕ, ∀ {seq : List V} {s' : DigraphChipState G q},
      ValidNonQDigraphFiring G q s seq s' → M - seq.length = k →
      ∃ s₀ : DigraphChipState G q, IsStabilizationDigraph G q s s₀ := fun k ↦ by
    induction k using Nat.strongRecOn with | ind k ih =>
    intro seq s' hseq hk; by_cases hst : IsStableDigraphState G q s'
    · exact ⟨s', hst, seq, hseq⟩
    · simp only [isStableDigraphState_iff, not_forall, not_lt] at hst
      obtain ⟨v, hne, hv⟩ := hst
      have hseq' := hseq.append
        (.cons hne ((canFireDigraphVertex_of_ne G q s' hne).mpr hv) (.nil _))
      have hle' : (seq ++ [v]).length ≤ M := by
        rw [← hsum_len]; exact Finset.sum_le_sum fun u _ ↦ count_le_walkCountBound hseq' _ rfl
      simp only [List.length_append, List.length_singleton] at hle'
      exact ih (M - (seq ++ [v]).length) (by simp; omega) hseq' rfl
  obtain ⟨s₀, hs₀⟩ := hex_from (M - ([] : List V).length) (.nil s) rfl
  exact ⟨s₀, hs₀, fun _ hs₁ ↦ hs₁.unique hs₀⟩

/-- Unique stabilization `s°` of `s` on a strongly connected directed multigraph. -/
noncomputable def stabilizeDigraph (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) :
    DigraphChipState G q :=
  (existsUnique_isStabilizationDigraph G hSC q s).choose

/-- `stabilizeDigraph G hSC q s` is a stabilization of `s`. -/
theorem stabilizeDigraph_isStabilization (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) :
    IsStabilizationDigraph G q s (stabilizeDigraph G hSC q s) :=
  (existsUnique_isStabilizationDigraph G hSC q s).choose_spec.1

/-- `stabilizeDigraph G hSC q s` is stable. -/
theorem stabilizeDigraph_isStable (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) :
    IsStableDigraphState G q (stabilizeDigraph G hSC q s) :=
  (stabilizeDigraph_isStabilization G hSC q s).1

/-- Uniqueness characterization of `stabilizeDigraph`. -/
theorem IsStabilizationDigraph.eq_stabilizeDigraph {G : DirectedMultigraph V E} {q : V}
    {s s₀ : DigraphChipState G q} (hSC : IsStronglyConnectedDigraph G)
    (h : IsStabilizationDigraph G q s s₀) : s₀ = stabilizeDigraph G hSC q s :=
  h.unique (stabilizeDigraph_isStabilization G hSC q s)

/-- Stabilizing an already stable state leaves it unchanged. -/
theorem stabilizeDigraph_of_isStable {G : DirectedMultigraph V E}
    (hSC : IsStronglyConnectedDigraph G) {q : V} {s : DigraphChipState G q}
    (hs : IsStableDigraphState G q s) : stabilizeDigraph G hSC q s = s :=
  (IsStabilizationDigraph.eq_stabilizeDigraph hSC ⟨hs, [], .nil s⟩).symm

/-- Non-`q` firings preserve `stabilizeDigraph`. -/
theorem stabilizeDigraph_eq_of_validNonQ {G : DirectedMultigraph V E}
    (hSC : IsStronglyConnectedDigraph G) {q : V} {s s' : DigraphChipState G q} {seq : List V}
    (h : ValidNonQDigraphFiring G q s seq s') :
    stabilizeDigraph G hSC q s = stabilizeDigraph G hSC q s' := by
  obtain ⟨hst, seq', hseq'⟩ := stabilizeDigraph_isStabilization G hSC q s'
  exact (IsStabilizationDigraph.eq_stabilizeDigraph hSC ⟨hst, seq ++ seq', h.append hseq'⟩).symm

/-- Sub-stabilization identity `(s₁ + s₂)° = (s₁° + s₂)°`. -/
theorem stabilizeDigraph_add_left (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s₁ s₂ : DigraphChipState G q) :
    stabilizeDigraph G hSC q (s₁ + s₂) =
      stabilizeDigraph G hSC q (stabilizeDigraph G hSC q s₁ + s₂) := by
  obtain ⟨_, seq, hseq⟩ := stabilizeDigraph_isStabilization G hSC q s₁
  exact stabilizeDigraph_eq_of_validNonQ hSC (hseq.add_right s₂)

/-- Stabilization stays in the same row-span coset of `digraphLaplacian G`. -/
theorem stabilizeDigraph_sub_mem_rowSpan (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) :
    (stabilizeDigraph G hSC q s).val - s.val ∈ rowSpan (digraphLaplacian G) := by
  obtain ⟨_, seq, hseq⟩ := stabilizeDigraph_isStabilization G hSC q s
  refine mem_rowSpan_iff.mpr ⟨-(fun v ↦ (seq.count v : ℤ)), ?_⟩
  rw [validDigraphFiring_sub_eq hseq.toValid, neg_vecMul]; ext v; simp

end DigraphStabilization


/-! ### 4. Critical States & Group Isomorphisms on Eulerian Digraphs -/

section DigraphCritical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Recurrent critical state on a directed multigraph: `s` is stable and for every state `s₁`
there exists `s₂` with `(s₁ + s₂)° = s`. -/
def IsCriticalDigraphState (G : DirectedMultigraph V E) (q : V) (s : DigraphChipState G q) :
    Prop :=
  IsStableDigraphState G q s ∧
    ∀ s₁ : DigraphChipState G q,
      ∃ s₂ : DigraphChipState G q, IsStabilizationDigraph G q (s₁ + s₂) s

/-- Definitional characterization of `IsCriticalDigraphState`. -/
@[simp, grind =] theorem isCriticalDigraphState_iff (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) :
    IsCriticalDigraphState G q s ↔
      IsStableDigraphState G q s ∧ ∀ s₁ : DigraphChipState G q, ∃ s₂ : DigraphChipState G q,
        IsStabilizationDigraph G q (s₁ + s₂) s := by rfl

/-- Once-per-vertex critical state on a directed multigraph. -/
def IsOnceFiringCriticalDigraphState (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) : Prop :=
  IsStableDigraphState G q s ∧
    ∃ seq : List V, (∀ v : V, seq.count v = 1) ∧ ValidDigraphFiring G q s seq s

/-- Definitional characterization of `IsOnceFiringCriticalDigraphState`. -/
@[simp, grind =] theorem isOnceFiringCriticalDigraphState_iff (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) :
    IsOnceFiringCriticalDigraphState G q s ↔
      IsStableDigraphState G q s ∧
        ∃ seq : List V, (∀ v : V, seq.count v = 1) ∧ ValidDigraphFiring G q s seq s := by rfl

/-- Loop critical state on a directed multigraph: stable and returns via a nonempty legal walk. -/
def IsLoopCriticalDigraphState (G : DirectedMultigraph V E) (q : V) (s : DigraphChipState G q) :
    Prop :=
  IsStableDigraphState G q s ∧ ∃ seq : List V, seq ≠ [] ∧ ValidDigraphFiring G q s seq s

/-- Definitional characterization of `IsLoopCriticalDigraphState`. -/
@[simp, grind =] theorem isLoopCriticalDigraphState_iff (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) :
    IsLoopCriticalDigraphState G q s ↔
      IsStableDigraphState G q s ∧ ∃ seq : List V, seq ≠ [] ∧ ValidDigraphFiring G q s seq s := by
  rfl

private def negLaplacianRowState (G : DirectedMultigraph V E) (q : V) : DigraphChipState G q where
  val := -digraphLaplacian G q
  nonneg_of_ne v hv := by
    change 0 ≤ -digraphLaplacian G q v
    rw [digraphLaplacian_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hv, zero_sub, neg_neg]
    exact Nat.cast_nonneg _
  sum_eq_zero := by
    change ∑ v : V, -digraphLaplacian G q v = 0
    rw [Finset.sum_neg_distrib, sum_row_digraphLaplacian, neg_zero]

private theorem fireDigraphState_q_eq (G : DirectedMultigraph V E) (q : V)
    (s : DigraphChipState G q) (hq : CanFireDigraphVertex G q s q) :
    fireDigraphState G q s q hq = s + negLaplacianRowState G q := by
  ext v; rw [val_fireDigraphState, fireDigraphVertex_eq_sub_laplacianRow]
  simp [negLaplacianRowState, sub_eq_add_neg]

private noncomputable def phiDigraph (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) :
    DigraphChipState G q :=
  stabilizeDigraph G hSC q (s + negLaplacianRowState G q)

private theorem iterate_phiDigraph_isStable {G : DirectedMultigraph V E}
    (hSC : IsStronglyConnectedDigraph G) {q : V} {s : DigraphChipState G q}
    (hs : IsStableDigraphState G q s) :
    ∀ k : ℕ, IsStableDigraphState G q ((phiDigraph G hSC q)^[k] s)
  | 0 => hs
  | k + 1 => by rw [Function.iterate_succ_apply']; exact stabilizeDigraph_isStable G hSC q _

private theorem stabilizeDigraph_add_nsmul_negRow (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (t : DigraphChipState G q) : ∀ k : ℕ,
    stabilizeDigraph G hSC q (t + k • negLaplacianRowState G q) =
      (phiDigraph G hSC q)^[k] (stabilizeDigraph G hSC q t)
  | 0 => by simp
  | k + 1 => by
    rw [succ_nsmul, ← add_assoc, stabilizeDigraph_add_left,
      stabilizeDigraph_add_nsmul_negRow G hSC q t k, Function.iterate_succ_apply']; rfl

private theorem iterate_phiDigraph_sub_mem_rowSpan (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (s : DigraphChipState G q) : ∀ k : ℕ,
    ((phiDigraph G hSC q)^[k] s).val - s.val ∈ rowSpan (digraphLaplacian G)
  | 0 => by simp
  | k + 1 => by
    have h1 := stabilizeDigraph_sub_mem_rowSpan G hSC q
      ((phiDigraph G hSC q)^[k] s + negLaplacianRowState G q)
    have h2 : ((phiDigraph G hSC q)^[k] s + negLaplacianRowState G q).val -
        ((phiDigraph G hSC q)^[k] s).val ∈ rowSpan (digraphLaplacian G) :=
      mem_rowSpan_iff.mpr ⟨-(Pi.single q (1 : ℤ) : V → ℤ), by
        rw [neg_vecMul, single_one_vecMul]; ext v; simp [negLaplacianRowState]⟩
    have hk := iterate_phiDigraph_sub_mem_rowSpan G hSC q s k
    rw [Function.iterate_succ_apply']
    convert (rowSpan (digraphLaplacian G)).add_mem
      ((rowSpan (digraphLaplacian G)).add_mem h1 h2) hk using 1
    ext v; simp [phiDigraph]; ring

private theorem validNonQ_append_singleton_inv {G : DirectedMultigraph V E} {q : V}
    {s t : DigraphChipState G q} {xs : List V} {v : V}
    (h : ValidNonQDigraphFiring G q s (xs ++ [v]) t) :
    ∃ (m : DigraphChipState G q) (hv : CanFireDigraphVertex G q m v),
      ValidNonQDigraphFiring G q s xs m ∧ v ≠ q ∧ t = fireDigraphState G q m v hv := by
  induction xs generalizing s with
  | nil => cases h with
    | cons hne hv hvs => cases hvs with | nil _ => exact ⟨s, hv, .nil s, hne, rfl⟩
  | cons _ _ ih => cases h with
    | cons hne hv hvs =>
      obtain ⟨m, hmv, hmxs, hvq, rfl⟩ := ih hvs; exact ⟨m, hmv, .cons hne hv hmxs, hvq, rfl⟩

private theorem add_q_vecMul_after_q {G : DirectedMultigraph V E} {q : V}
    {s t : DigraphChipState G q} {seq : List V}
    (hseq : ValidNonQDigraphFiring G q (s + negLaplacianRowState G q) seq t) :
    t.val = s.val - (fun u ↦ if u = q then (1 : ℤ) else (seq.count u : ℤ)) ᵥ*
      digraphLaplacian G := by
  have hc : (fun u ↦ if u = q then (1 : ℤ) else (seq.count u : ℤ)) =
      (Pi.single q (1 : ℤ) : V → ℤ) + fun u ↦ (seq.count u : ℤ) := by
    ext u; by_cases huq : u = q <;> simp [huq, hseq.count_q_eq_zero]
  rw [validDigraphFiring_sub_eq hseq.toValid, hc, add_vecMul, single_one_vecMul]
  ext u; simp [negLaplacianRowState, sub_eq_add_neg]; ring

private theorem count_le_one_of_validNonQ_after_q {G : DirectedMultigraph V E}
    (hEuler : IsEulerianDigraph G) {q : V} {s t : DigraphChipState G q}
    (hs : IsStableDigraphState G q s) {seq : List V}
    (hseq : ValidNonQDigraphFiring G q (s + negLaplacianRowState G q) seq t) :
    ∀ w : V, seq.count w ≤ 1 := by
  induction seq using List.reverseRecOn generalizing t with
  | nil => intro _; simp
  | append_singleton xs v ih =>
    obtain ⟨m, hmv, hmxs, hvq, rfl⟩ := validNonQ_append_singleton_inv hseq
    have hprev := ih hmxs; intro w; rw [List.count_append]
    by_cases hwv : w = v
    · subst hwv; simp only [List.count_singleton_self]; by_contra hgt
      have h1 : xs.count w = 1 := by have := hprev w; omega
      let c : V → ℤ := fun u ↦ if u = q then 1 else (xs.count u : ℤ)
      have hmw := congrFun (add_q_vecMul_after_q hmxs) w
      change m.val w = s.val w - (c ᵥ* digraphLaplacian G) w at hmw
      rw [vecMul_digraphLaplacian_apply] at hmw
      have hcw : c w = 1 := by simp [c, hvq, h1]
      have hc_le : ∀ u : V, c u ≤ 1 := fun u ↦ by
        by_cases huq : u = q
        · simp [c, huq]
        · simp only [c, huq, ↓reduceIte]; exact_mod_cast hprev u
      have hsum1 : ∑ u : V, (1 : ℤ) * digraphAdjMatrix G u w = (G.outdeg w : ℤ) := by
        simp only [one_mul]; rw [sum_col_digraphAdjMatrix, hEuler w]
      have hsum_le : ∑ u : V, c u * digraphAdjMatrix G u w ≤ (G.outdeg w : ℤ) :=
        (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hc_le u)
          (Nat.cast_nonneg _)).trans_eq hsum1
      have hfire := (canFireDigraphVertex_of_ne G q m hvq).mp hmv
      have hlt := hs w hvq; rw [hcw, one_mul] at hmw; linarith
    · rw [List.count_cons_of_ne (Ne.symm hwv), List.count_nil, add_zero]; exact hprev w

private theorem phiDigraph_eq_self_of_iterate_eq_self {G : DirectedMultigraph V E}
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) {q : V}
    {s : DigraphChipState G q} (hs : IsStableDigraphState G q s) {p : ℕ} (hp : 1 ≤ p)
    (hiter : (phiDigraph G hSC q)^[p] s = s) : phiDigraph G hSC q s = s := by
  have hex : ∀ i : ℕ, ∃ c : V → ℤ, c q = 1 ∧ (∀ v : V, 0 ≤ c v ∧ c v ≤ 1) ∧
      (phiDigraph G hSC q ((phiDigraph G hSC q)^[i] s)).val =
        ((phiDigraph G hSC q)^[i] s).val - c ᵥ* digraphLaplacian G := fun i ↦ by
    obtain ⟨_, seq, hseq⟩ := stabilizeDigraph_isStabilization G hSC q
      ((phiDigraph G hSC q)^[i] s + negLaplacianRowState G q)
    have hle1 := count_le_one_of_validNonQ_after_q hEuler
      (iterate_phiDigraph_isStable hSC hs i) hseq
    refine ⟨fun v ↦ if v = q then 1 else (seq.count v : ℤ), by simp, fun v ↦ ?_,
      add_q_vecMul_after_q hseq⟩
    by_cases hvq : v = q; · simp [hvq]
    · simp only [hvq, ↓reduceIte]; exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hle1 v)⟩
  let c : ℕ → V → ℤ := fun i ↦ (hex i).choose
  have hsum_iter : ∀ k : ℕ, ((phiDigraph G hSC q)^[k] s).val =
      s.val - (∑ i ∈ Finset.range k, c i) ᵥ* digraphLaplacian G := fun k ↦ by
    induction k with
    | zero => ext v; simp
    | succ k ih =>
      have hk := (hex k).choose_spec.2.2
      change (phiDigraph G hSC q ((phiDigraph G hSC q)^[k] s)).val =
        ((phiDigraph G hSC q)^[k] s).val - c k ᵥ* digraphLaplacian G at hk
      rw [Function.iterate_succ_apply', hk, ih, Finset.sum_range_succ, add_vecMul]
      ext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have htot := hsum_iter p; rw [hiter] at htot
  have hconst := (vecMul_digraphLaplacian_eq_zero_iff G hEuler hSC _).mp
    (sub_eq_self.mp htot.symm)
  have hc0 : c 0 = fun _ : V ↦ (1 : ℤ) := funext fun v ↦ by
    have hvq := hconst v q
    have hcq : ∀ i : ℕ, c i q = 1 := fun i ↦ (hex i).choose_spec.1
    simp only [Finset.sum_apply, hcq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hvq
    have hdiff : ∑ i ∈ Finset.range p, (1 - c i v) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hvq,
        sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr ((hex i).choose_spec.2.1 v).2).mp hdiff 0 (Finset.mem_range.mpr hp)]
  have h0 := (hex 0).choose_spec.2.2
  change (phiDigraph G hSC q s).val = s.val - c 0 ᵥ* digraphLaplacian G at h0
  ext v; simpa [hc0, ones_vecMul_digraphLaplacian_of_eulerian G hEuler] using congrFun h0 v

private theorem phiDigraph_iterate_card_fixed {G : DirectedMultigraph V E}
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) {q : V}
    {s : DigraphChipState G q} (hs : IsStableDigraphState G q s) :
    let N := Nat.card {x : DigraphChipState G q // IsStableDigraphState G q x}
    phiDigraph G hSC q ((phiDigraph G hSC q)^[N] s) = (phiDigraph G hSC q)^[N] s := by
  have hfin : Finite {s : DigraphChipState G q // IsStableDigraphState G q s} := by
    let f : {s : DigraphChipState G q // IsStableDigraphState G q s} →
        (v : {u : V // u ≠ q}) → Fin (G.outdeg v.1) := fun s v ↦
      ⟨(s.1.val v.1).toNat, by have := s.1.nonneg_of_ne v.1 v.2; have := s.2 v.1 v.2; omega⟩
    refine Finite.of_injective f fun s₁ s₂ hf ↦
      Subtype.ext <| DollarGameState.ext <| funext fun v ↦ ?_
    have hne : ∀ x : {u : V // u ≠ q}, s₁.1.val x.1 = s₂.1.val x.1 := fun x ↦ by
      have hfn := congrArg Fin.val (congrFun hf x); dsimp [f] at hfn
      have := s₁.1.nonneg_of_ne x.1 x.2; have := s₂.1.nonneg_of_ne x.1 x.2; omega
    by_cases hvq : v = q
    · subst hvq; have h1 := s₁.1.sum_eq_zero; have h2 := s₂.1.sum_eq_zero
      rw [sum_univ_eq_add_sum_ne v] at h1 h2
      linarith [Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ ↦ hne x]
    · exact hne ⟨v, hvq⟩
  let _ : Fintype {x : DigraphChipState G q // IsStableDigraphState G q x} := Fintype.ofFinite _
  intro N
  let traj : Fin (N + 1) → {x : DigraphChipState G q // IsStableDigraphState G q x} :=
    fun i ↦ ⟨(phiDigraph G hSC q)^[i.1] s, iterate_phiDigraph_isStable hSC hs i.1⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt traj
    (by simp [N, Nat.card_eq_fintype_card])
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  have hiter_p : (phiDigraph G hSC q)^[j.1 - i.1] ((phiDigraph G hSC q)^[i.1] s) =
      (phiDigraph G hSC q)^[i.1] s := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
    exact (congrArg Subtype.val hij_eq).symm
  have hfix_i := phiDigraph_eq_self_of_iterate_eq_self hEuler hSC
    (iterate_phiDigraph_isStable hSC hs i.1) (by omega) hiter_p
  have hstay : ∀ m : ℕ, (phiDigraph G hSC q)^[m] ((phiDigraph G hSC q)^[i.1] s) =
      (phiDigraph G hSC q)^[i.1] s := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hfix_i]
  rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.2), Function.iterate_add_apply, hstay, hfix_i]

private theorem validDigraphFiring_stable_eq_iterate_phi {G : DirectedMultigraph V E}
    (hSC : IsStronglyConnectedDigraph G) {q : V} {u t : DigraphChipState G q} {seq : List V}
    (hseq : ValidDigraphFiring G q u seq t) (ht : IsStableDigraphState G q t) :
    (phiDigraph G hSC q)^[seq.count q] (stabilizeDigraph G hSC q u) = t := by
  induction hseq with
  | nil _ => simp [stabilizeDigraph_of_isStable hSC ht]
  | @cons u _ v vs hv _ ih =>
    by_cases hvq : v = q
    · subst hvq
      have hu'_eq : stabilizeDigraph G hSC v (fireDigraphState G v u v hv) =
          phiDigraph G hSC v u := by rw [fireDigraphState_q_eq]; rfl
      rw [List.count_cons_self, Function.iterate_succ_apply,
        stabilizeDigraph_of_isStable hSC ((canFireDigraphVertex_self G v u).mp hv), ← hu'_eq]
      exact ih ht
    · rw [List.count_cons_of_ne hvq, stabilizeDigraph_eq_of_validNonQ hSC (.cons hvq hv (.nil _))]
      exact ih ht

private theorem onceFiring_of_phiDigraph_eq_self {G : DirectedMultigraph V E}
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) {q : V}
    {s : DigraphChipState G q} (hs : IsStableDigraphState G q s)
    (hfix : phiDigraph G hSC q s = s) :
    ∃ seq₁ : List V, ValidNonQDigraphFiring G q (s + negLaplacianRowState G q) seq₁ s ∧
      ∀ v : V, v ≠ q → seq₁.count v = 1 := by
  obtain ⟨_, seq₁, hseq₁⟩ := stabilizeDigraph_isStabilization G hSC q
    (s + negLaplacianRowState G q)
  change stabilizeDigraph G hSC q (s + negLaplacianRowState G q) = s at hfix; rw [hfix] at hseq₁
  refine ⟨seq₁, hseq₁, fun v hvq ↦ ?_⟩
  have hq := (canFireDigraphVertex_self G q s).mpr hs
  have hconst := (vecMul_digraphLaplacian_eq_zero_iff G hEuler hSC _).mp (sub_eq_self.mp
    (validDigraphFiring_sub_eq (.cons hq ((fireDigraphState_q_eq G q s hq).symm ▸
      hseq₁.toValid))).symm) v q
  rw [List.count_cons_of_ne (Ne.symm hvq), List.count_cons_self, hseq₁.count_q_eq_zero] at hconst
  exact_mod_cast hconst

private theorem eq_of_phiDigraph_eq_self_of_sub_mem_rowSpan {G : DirectedMultigraph V E}
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) {q : V}
    {s s' : DigraphChipState G q} (hs : IsStableDigraphState G q s)
    (hs' : IsStableDigraphState G q s') (hfix : phiDigraph G hSC q s = s)
    (hfix' : phiDigraph G hSC q s' = s')
    (hcoset : s'.val - s.val ∈ rowSpan (digraphLaplacian G)) : s = s' := by
  have hle_coord : ∀ {a b : DigraphChipState G q}, IsStableDigraphState G q a →
      IsStableDigraphState G q b → phiDigraph G hSC q a = a →
      ∀ x : V → ℤ, x ᵥ* digraphLaplacian G = b.val - a.val → ∀ v : V, x v ≤ x q := by
    intro a b ha hb hfix_a x hx v
    obtain ⟨seq₁, hseq₁, hcnt₁⟩ := onceFiring_of_phiDigraph_eq_self hEuler hSC ha hfix_a
    let M : ℕ := Finset.univ.sup fun u : V ↦ (x u - x q).toNat
    have hM : ∀ u : V, x u - x q ≤ (M : ℤ) := fun u ↦ (Int.self_le_toNat _).trans
      (Nat.cast_le.mpr (Finset.le_sup (f := fun w ↦ (x w - x q).toNat) (Finset.mem_univ u)))
    have hiterM : ∀ m : ℕ, ∃ seqM : List V,
        ValidNonQDigraphFiring G q (a + m • negLaplacianRowState G q) seqM a ∧
        ∀ u : V, u ≠ q → seqM.count u = m := fun m ↦ by
      induction m with
      | zero => exact ⟨[], by simpa using .nil a, fun _ _ ↦ rfl⟩
      | succ m ih =>
        obtain ⟨seqM, hseqM, hcntM⟩ := ih
        have hassoc : a + (m + 1) • negLaplacianRowState G q =
            (a + negLaplacianRowState G q) + m • negLaplacianRowState G q := by
          rw [add_comm m 1, add_nsmul, one_nsmul, add_assoc]
        exact ⟨seq₁ ++ seqM, hassoc ▸ (hseq₁.add_right _).append hseqM, fun u hu ↦ by
          rw [List.count_append, hcnt₁ u hu, hcntM u hu, add_comm]⟩
    obtain ⟨seqM, hseqM, hcntM⟩ := hiterM M
    let g : V → ℕ := fun u ↦ if u = q then 0 else ((M : ℤ) - (x u - x q)).toNat
    have hg_cast : ∀ u : V, u ≠ q → (g u : ℤ) = (M : ℤ) - (x u - x q) := fun u hu ↦ by
      simp only [g, hu, ↓reduceIte]; exact Int.toNat_of_nonneg (by have := hM u; linarith)
    have hw_eq : (a + M • negLaplacianRowState G q).val -
        (fun u ↦ (g u : ℤ)) ᵥ* digraphLaplacian G = b.val := by
      have hg_decomp : ((fun u ↦ (g u : ℤ)) + (M : ℤ) • (Pi.single q (1 : ℤ) : V → ℤ)) =
          (M : ℤ) • (fun _ : V ↦ (1 : ℤ)) - (x - x q • (fun _ : V ↦ (1 : ℤ))) := by
        ext u; by_cases huq : u = q
        · subst huq; simp [g]
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, huq, ↓reduceIte,
            smul_eq_mul, mul_zero, add_zero, Pi.sub_apply]
          rw [hg_cast u huq]; ring
      have hvec : ((fun u ↦ (g u : ℤ)) + (M : ℤ) • (Pi.single q (1 : ℤ) : V → ℤ)) ᵥ*
          digraphLaplacian G = -(b.val - a.val) := by
        rw [hg_decomp, sub_vecMul, sub_vecMul, smul_vecMul, smul_vecMul,
          ones_vecMul_digraphLaplacian_of_eulerian G hEuler, smul_zero, smul_zero, sub_zero,
          zero_sub, hx]
      rw [add_vecMul, smul_vecMul, single_one_vecMul] at hvec
      ext u; have hu := congrFun hvec u
      simp only [DollarGameState.val_add, Pi.add_apply, DollarGameState.val_nsmul,
        Pi.smul_apply, Pi.sub_apply] at hu ⊢
      simp only [negLaplacianRowState, Pi.neg_apply, Pi.sub_apply, nsmul_eq_mul,
        smul_eq_mul] at hu ⊢
      linarith
    by_cases hvq : v = q; · subst hvq; exact le_rfl
    · have hle := validNonQDigraphFiring_count_le hseqM (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
        (fun u hu ↦ hw_eq ▸ hb u hu) v
      have hle_int : (M : ℤ) ≤ (g v : ℤ) := Nat.cast_le.mpr (hcntM v hvq ▸ hle)
      rw [hg_cast v hvq] at hle_int; linarith
  obtain ⟨x, hx⟩ := mem_rowSpan_iff.mp hcoset
  have h1 := hle_coord hs hs' hfix x hx
  have h2 := hle_coord hs' hs hfix' (-x) (by rw [neg_vecMul, hx]; ext u; simp)
  have hconst := (vecMul_digraphLaplacian_eq_zero_iff G hEuler hSC x).mpr fun u v ↦ by
    have := h1 u; have := h2 u; have := h1 v; have := h2 v
    simp only [Pi.neg_apply] at *; linarith
  rw [hconst] at hx; ext v; have hv := congrFun hx.symm v
  simp only [Pi.sub_apply, Pi.zero_apply] at hv; linarith

private theorem exists_digraphChipState_in_coset (G : DirectedMultigraph V E)
    (hSC : IsStronglyConnectedDigraph G) (q : V) (z : zeroSumSubmodule V) :
    ∃ t : DigraphChipState G q, t.val - z.1 ∈ rowSpan (digraphLaplacian G) := by
  let Lq := digraphReducedLaplacian G q; let D : ℤ := Lq.det
  have hD : 1 ≤ D := det_digraphReducedLaplacian_pos G hSC q
  let basisDiff : {u : V // u ≠ q} → V → ℤ :=
    fun v ↦ (Pi.single v.1 (1 : ℤ) : V → ℤ) - (Pi.single q (1 : ℤ) : V → ℤ)
  have hunit_mem : ∀ v : {u : V // u ≠ q},
      D • basisDiff v ∈ rowSpan (digraphLaplacian G) := fun v ↦ by
    let c : V → ℤ := fun u ↦ if h : u = q then 0 else Lq.adjugate v ⟨u, h⟩
    refine mem_rowSpan_iff.mpr ⟨c, ?_⟩
    have hc_sum : ∑ u : V, (c ᵥ* digraphLaplacian G) u = 0 := by
      change ∑ u, ∑ w, c w * digraphLaplacian G w u = 0; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun w _ ↦ by
        rw [← Finset.mul_sum, sum_row_digraphLaplacian, mul_zero]
    have hc_ne : ∀ w : {u : V // u ≠ q},
        (c ᵥ* digraphLaplacian G) w.1 = if w = v then D else 0 := fun w ↦ by
      change (∑ u : V, c u * digraphLaplacian G u w.1) = _
      rw [sum_univ_eq_add_sum_ne q (fun u ↦ c u * digraphLaplacian G u w.1),
        show c q = 0 by simp [c], zero_mul, zero_add,
        show (∑ u : {x : V // x ≠ q}, c u.1 * digraphLaplacian G u.1 w.1) =
          (Lq.adjugate * Lq) v w from Finset.sum_congr rfl fun u _ ↦ by simp [c, u.2, Lq],
        Matrix.adjugate_mul]
      by_cases hwv : w = v <;> simp [D, hwv, Ne.symm]
    ext u; by_cases huq : u = q
    · subst huq; rw [sum_univ_eq_add_sum_ne u] at hc_sum
      have hsum_D : (∑ w : {x : V // x ≠ u}, (c ᵥ* digraphLaplacian G) w.1) = D := by
        simp_rw [hc_ne]; simp
      have hrhs : (D • basisDiff v) u = -D := by simp [basisDiff, v.2.symm]
      rw [hrhs]; linarith
    · rw [hc_ne ⟨u, huq⟩]; by_cases huv : u = v.1
      · subst huv; simp [basisDiff, huq]
      · have hne_sub : (⟨u, huq⟩ : {x : V // x ≠ q}) ≠ v := fun h ↦ huv (congrArg Subtype.val h)
        simp [basisDiff, hne_sub, huv, huq]
  let k : {u : V // u ≠ q} → ℕ := fun v ↦ (-z.1 v.1).toNat
  let delta : V → ℤ := ∑ v : {u : V // u ≠ q}, (k v : ℤ) • (D • basisDiff v)
  have hdelta_mem : delta ∈ rowSpan (digraphLaplacian G) :=
    Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hunit_mem v)
  have hdelta_sum : ∑ u : V, delta u = 0 := by
    simp only [delta, Finset.sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ ↦ by
      simp [basisDiff, Pi.smul_apply, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdelta_ne : ∀ u : V, (hu : u ≠ q) → delta u = (k ⟨u, hu⟩ : ℤ) * D := fun u hu ↦ by
    simp only [delta, basisDiff, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp [hu]
    · intro v _ hvu; simp [show u ≠ v.1 from fun h ↦ hvu (Subtype.ext h.symm), hu]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨⟨z.1 + delta, fun u hu ↦ ?_, ?_⟩, ?_⟩
  · change 0 ≤ z.1 u + delta u; rw [hdelta_ne u hu]
    linarith [Int.self_le_toNat (-z.1 u), le_mul_of_one_le_right (Nat.cast_nonneg (k ⟨u, hu⟩)) hD]
  · change ∑ u : V, (z.1 u + delta u) = 0
    rw [Finset.sum_add_distrib, mem_zeroSumSubmodule_iff.mp z.2, hdelta_sum, add_zero]
  · convert hdelta_mem using 1; ext u; simp

private theorem isCriticalDigraphState_iff_phi {G : DirectedMultigraph V E}
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) {q : V}
    (s : DigraphChipState G q) :
    IsCriticalDigraphState G q s ↔ IsStableDigraphState G q s ∧ phiDigraph G hSC q s = s := by
  let N := Nat.card {x : DigraphChipState G q // IsStableDigraphState G q x}
  constructor
  · rintro ⟨hs, hrec⟩; refine ⟨hs, ?_⟩
    obtain ⟨s₂, hs₂⟩ := hrec (N • negLaplacianRowState G q)
    have heq := hs₂.eq_stabilizeDigraph hSC
    rw [add_comm, stabilizeDigraph_add_nsmul_negRow] at heq; rw [heq]
    exact phiDigraph_iterate_card_fixed hEuler hSC (stabilizeDigraph_isStable G hSC q s₂)
  · rintro ⟨hs, hfix⟩; refine ⟨hs, fun s₁ ↦ ?_⟩
    obtain ⟨s₂', hs₂'⟩ := exists_digraphChipState_in_coset G hSC q (s.toZeroSum - s₁.toZeroSum)
    let s₂ := s₂' + N • negLaplacianRowState G q
    suffices hstab : stabilizeDigraph G hSC q (s₁ + s₂) = s from
      ⟨s₂, hstab ▸ stabilizeDigraph_isStabilization G hSC q (s₁ + s₂)⟩
    have hiter : stabilizeDigraph G hSC q (s₁ + s₂) =
        (phiDigraph G hSC q)^[N] (stabilizeDigraph G hSC q (s₁ + s₂')) := by
      change stabilizeDigraph G hSC q (s₁ + (s₂' + N • negLaplacianRowState G q)) = _
      rw [← add_assoc, stabilizeDigraph_add_nsmul_negRow]
    rw [hiter]
    have hw_coset : ((phiDigraph G hSC q)^[N] (stabilizeDigraph G hSC q (s₁ + s₂'))).val - s.val ∈
        rowSpan (digraphLaplacian G) := by
      have h1 :=
        iterate_phiDigraph_sub_mem_rowSpan G hSC q (stabilizeDigraph G hSC q (s₁ + s₂')) N
      have h2 := stabilizeDigraph_sub_mem_rowSpan G hSC q (s₁ + s₂')
      have h3 : (s₁ + s₂').val - s.val ∈ rowSpan (digraphLaplacian G) := by
        convert hs₂' using 1; ext v; simp [DollarGameState.toZeroSum]; ring
      convert (rowSpan (digraphLaplacian G)).add_mem
        ((rowSpan (digraphLaplacian G)).add_mem h1 h2) h3 using 1; ext v; simp
    exact (eq_of_phiDigraph_eq_self_of_sub_mem_rowSpan hEuler hSC hs
      (iterate_phiDigraph_isStable hSC (stabilizeDigraph_isStable G hSC q _) N) hfix
      (phiDigraph_iterate_card_fixed hEuler hSC (stabilizeDigraph_isStable G hSC q _))
      hw_coset).symm

/-- On a strongly connected Eulerian digraph, recurrent criticality is equivalent to stability
together with returning to itself after a legal sequence firing each vertex once. -/
theorem isCriticalDigraphState_iff_onceFiring (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V)
    (s : DigraphChipState G q) :
    IsCriticalDigraphState G q s ↔ IsOnceFiringCriticalDigraphState G q s := by
  rw [isCriticalDigraphState_iff_phi hEuler hSC s]; constructor
  · rintro ⟨hs, hfix⟩
    obtain ⟨seq₁, hseq₁, hcnt₁⟩ := onceFiring_of_phiDigraph_eq_self hEuler hSC hs hfix
    have hq := (canFireDigraphVertex_self G q s).mpr hs
    refine ⟨hs, q :: seq₁, fun v ↦ ?_,
      .cons hq ((fireDigraphState_q_eq G q s hq).symm ▸ hseq₁.toValid)⟩
    by_cases hvq : v = q; · subst hvq; simp [hseq₁.count_q_eq_zero]
    · simp [List.count_cons_of_ne (Ne.symm hvq), hcnt₁ v hvq]
  · rintro ⟨hs, seq, hcnt, hvalid⟩; refine ⟨hs, ?_⟩
    have hiter := validDigraphFiring_stable_eq_iterate_phi hSC hvalid hs
    rwa [hcnt q, Function.iterate_one, stabilizeDigraph_of_isStable hSC hs] at hiter

/-- On a strongly connected Eulerian digraph, recurrent criticality is equivalent to stability
together with returning to itself after a nonempty legal firing sequence. -/
theorem isCriticalDigraphState_iff_loop (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V)
    (s : DigraphChipState G q) :
    IsCriticalDigraphState G q s ↔ IsLoopCriticalDigraphState G q s := by
  constructor
  · intro hcrit
    obtain ⟨hs, seq, hcnt, hvalid⟩ :=
      (isCriticalDigraphState_iff_onceFiring G hEuler hSC q s).mp hcrit
    exact ⟨hs, seq, fun hnil ↦ by have hq := hcnt q; simp [hnil] at hq, hvalid⟩
  · rintro ⟨hs, seq, hne, hvalid⟩
    rw [isCriticalDigraphState_iff_phi hEuler hSC s]; refine ⟨hs, ?_⟩
    cases hvalid with
    | nil _ => exact absurd rfl hne
    | @cons _ _ v vs hv hvs =>
      have hvq : v = q := by
        by_contra hneq; linarith [(canFireDigraphVertex_of_ne G q s hneq).mp hv, hs v hneq]
      subst hvq
      have hiter := validDigraphFiring_stable_eq_iterate_phi hSC (.cons hv hvs) hs
      rw [stabilizeDigraph_of_isStable hSC hs] at hiter
      exact phiDigraph_eq_self_of_iterate_eq_self hEuler hSC hs
        (by simp [List.count_cons_self]) hiter

/-- Every coset of `rowSpan (digraphLaplacian G)` in `zeroSumSubmodule V` contains a
unique critical state. -/
theorem existsUnique_criticalDigraphState_mod_rowSpan (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V)
    (z : zeroSumSubmodule V) :
    ∃! s : DigraphChipState G q,
      IsCriticalDigraphState G q s ∧ s.val - z.1 ∈ rowSpan (digraphLaplacian G) := by
  let N := Nat.card {x : DigraphChipState G q // IsStableDigraphState G q x}
  obtain ⟨t, ht⟩ := exists_digraphChipState_in_coset G hSC q z
  let s := (phiDigraph G hSC q)^[N] (stabilizeDigraph G hSC q t)
  have hs_st := iterate_phiDigraph_isStable hSC (stabilizeDigraph_isStable G hSC q t) N
  have hs_fix := phiDigraph_iterate_card_fixed hEuler hSC (stabilizeDigraph_isStable G hSC q t)
  have hs_coset : s.val - z.1 ∈ rowSpan (digraphLaplacian G) := by
    have h1 := iterate_phiDigraph_sub_mem_rowSpan G hSC q (stabilizeDigraph G hSC q t) N
    have h2 := stabilizeDigraph_sub_mem_rowSpan G hSC q t
    convert (rowSpan (digraphLaplacian G)).add_mem
      ((rowSpan (digraphLaplacian G)).add_mem h1 h2) ht using 1; ext v; simp [s]
  refine ⟨s, ⟨(isCriticalDigraphState_iff_phi hEuler hSC s).mpr ⟨hs_st, hs_fix⟩, hs_coset⟩,
    fun s' ⟨hs'_crit, hs'_coset⟩ ↦ ?_⟩
  obtain ⟨hs'_st, hs'_fix⟩ := (isCriticalDigraphState_iff_phi hEuler hSC s').mp hs'_crit
  have hdiff : s'.val - s.val ∈ rowSpan (digraphLaplacian G) := by
    convert (rowSpan (digraphLaplacian G)).sub_mem hs'_coset hs_coset using 1
    ext v; simp only [Pi.sub_apply]; ring
  exact (eq_of_phiDigraph_eq_self_of_sub_mem_rowSpan hEuler hSC hs_st hs'_st hs_fix hs'_fix
    hdiff).symm

/-- Every coset in `DigraphZeroSumCokernel G` contains a unique critical state. -/
theorem existsUnique_criticalDigraphState_in_coset (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V)
    (c : DigraphZeroSumCokernel G) :
    ∃! s : DigraphChipState G q,
      IsCriticalDigraphState G q s ∧ Submodule.Quotient.mk s.toZeroSum = c :=
  existsUnique_coset_of_mod_rowSpan
    (existsUnique_criticalDigraphState_mod_rowSpan G hEuler hSC q) c

/-- Group of critical states of a strongly connected Eulerian directed multigraph `G` with
distinguished vertex `q`, with coset-representative addition. -/
abbrev CriticalDigraphGroup (G : DirectedMultigraph V E) (_hEuler : IsEulerianDigraph G)
    (_hSC : IsStronglyConnectedDigraph G) (q : V) : Type _ :=
  CriticalCosetGroup (digraphLaplacian G) q (IsCriticalDigraphState G q)

noncomputable instance instAddCommGroupCriticalDigraphGroup (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V) :
    AddCommGroup (CriticalDigraphGroup G hEuler hSC q) :=
  CriticalCosetGroup.addCommGroup (existsUnique_criticalDigraphState_in_coset G hEuler hSC q)

/-- Zero element in `CriticalDigraphGroup G hEuler hSC q` represents the zero coset. -/
@[simp] theorem coset_zero_criticalDigraphGroup {G : DirectedMultigraph V E}
    {hEuler : IsEulerianDigraph G} {hSC : IsStronglyConnectedDigraph G} {q : V} :
    (Submodule.Quotient.mk (0 : CriticalDigraphGroup G hEuler hSC q).state.toZeroSum :
      DigraphZeroSumCokernel G) = 0 :=
  CriticalCosetGroup.mk_rep (existsUnique_criticalDigraphState_in_coset G hEuler hSC q) 0

/-- Addition in `CriticalDigraphGroup G hEuler hSC q` takes the coset of `s₁.state + s₂.state`. -/
@[simp] theorem coset_add_criticalDigraphGroup {G : DirectedMultigraph V E}
    {hEuler : IsEulerianDigraph G} {hSC : IsStronglyConnectedDigraph G} {q : V}
    (s₁ s₂ : CriticalDigraphGroup G hEuler hSC q) :
    (Submodule.Quotient.mk (s₁ + s₂).state.toZeroSum : DigraphZeroSumCokernel G) =
      Submodule.Quotient.mk s₁.state.toZeroSum + Submodule.Quotient.mk s₂.state.toZeroSum :=
  (CriticalCosetGroup.mk_rep (existsUnique_criticalDigraphState_in_coset G hEuler hSC q) _).trans
    (by rw [DollarGameState.toZeroSum_add, Submodule.Quotient.mk_add])

/-- Negation in `CriticalDigraphGroup G hEuler hSC q` negates the coset. -/
@[simp] theorem coset_neg_criticalDigraphGroup {G : DirectedMultigraph V E}
    {hEuler : IsEulerianDigraph G} {hSC : IsStronglyConnectedDigraph G} {q : V}
    (s : CriticalDigraphGroup G hEuler hSC q) :
    (Submodule.Quotient.mk (-s).state.toZeroSum : DigraphZeroSumCokernel G) =
      -Submodule.Quotient.mk s.state.toZeroSum :=
  CriticalCosetGroup.mk_rep (existsUnique_criticalDigraphState_in_coset G hEuler hSC q) _

/-- Two elements of `CriticalDigraphGroup` with the same coset are equal. -/
theorem CriticalDigraphGroup.ext_coset {G : DirectedMultigraph V E} {hEuler : IsEulerianDigraph G}
    {hSC : IsStronglyConnectedDigraph G} {q : V} {s₁ s₂ : CriticalDigraphGroup G hEuler hSC q}
    (h : (Submodule.Quotient.mk s₁.state.toZeroSum : DigraphZeroSumCokernel G) =
      Submodule.Quotient.mk s₂.state.toZeroSum) : s₁ = s₂ :=
  CriticalCosetGroup.ext_coset_of (existsUnique_criticalDigraphState_in_coset G hEuler hSC q) h

/-- Canonical additive isomorphism between `CriticalDigraphGroup G hEuler hSC q` and
`DigraphZeroSumCokernel G`. -/
noncomputable def criticalDigraphGroupEquivZeroSumCokernel (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V) :
    CriticalDigraphGroup G hEuler hSC q ≃+ DigraphZeroSumCokernel G :=
  CriticalCosetGroup.equivZeroSumCokernel
    (existsUnique_criticalDigraphState_in_coset G hEuler hSC q)

/-- Evaluation of `criticalDigraphGroupEquivZeroSumCokernel`. -/
@[simp] theorem criticalDigraphGroupEquivZeroSumCokernel_apply (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V)
    (s : CriticalDigraphGroup G hEuler hSC q) :
    criticalDigraphGroupEquivZeroSumCokernel G hEuler hSC q s =
      Submodule.Quotient.mk s.state.toZeroSum := by rfl

/-- Canonical additive isomorphism between `CriticalDigraphGroup G hEuler hSC q` and the reduced
Laplacian critical group `DigraphCriticalGroup G q`. -/
noncomputable def criticalDigraphGroupEquivReducedCokernel (G : DirectedMultigraph V E)
    (hEuler : IsEulerianDigraph G) (hSC : IsStronglyConnectedDigraph G) (q : V) :
    CriticalDigraphGroup G hEuler hSC q ≃+ DigraphCriticalGroup G q :=
  (criticalDigraphGroupEquivZeroSumCokernel G hEuler hSC q).trans
    (zeroSumCokernelEquivReduced (sum_row_digraphLaplacian G)
      (sum_col_digraphLaplacian_of_eulerian G hEuler) q q)

end DigraphCritical
end Papers.arxiv_2308_13342
