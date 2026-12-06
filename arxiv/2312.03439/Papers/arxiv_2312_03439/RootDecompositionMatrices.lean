module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import Papers.arxiv_2312_03439.RootDecompositions
import TauCeti.Algebra.Lie.Weights.InvariantForm
import TauCeti.Algebra.Lie.Weights.Root.String
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.System
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Vector
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# Root Digraphs, Path-Weight Matrices, and Root-Length Duality (Theorems 3, 4, and 5)

This module formalizes the positive and negative root digraphs $G(\Phi^\pm, \Delta)$ together
with their adjacency matrices $T_\pm(\Delta)$ and weight matrices $N_\pm(\Delta)$, proves the
matrix-power formulas for path counts and $K_{r,s}^\Delta$ (Theorems 3 and 4), and establishes the
root-length duality relating $K_{r,s}^\Delta$ on positive roots to $K_{-s,-r}^\Delta$ on negative
roots (Theorem 5), in full generality for any valid reduced indecomposable crystallographic Dynkin
type and any Chevalley-system sign choice under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_03439.posRootsSubtype`, `negRootsSubtype`, `posToNegSubtype`,
  `posRootDigraph`, `negRootDigraph`, `posAdjMatrix`, `negAdjMatrix`, `posWeightMatrix`, and
  `negWeightMatrix`: the directed graphs $G(\Phi^\pm, \Delta)$ and matrices $T_\pm(\Delta)$ and
  $N_\pm(\Delta)$.
* `Papers.arxiv_2312_03439.card_properRootDecompositions_pos_eq_pow_posAdjMatrix`,
  `card_properRootDecompositions_neg_eq_pow_negAdjMatrix`,
  `card_rootDecompositions_pos_eq_pow_posAdjMatrix`, and
  `card_rootDecompositions_neg_eq_pow_negAdjMatrix`: Theorem 3 matrix-power formulas for the number
  of $s$-decompositions via $(T_\pm(\Delta))^k$.
* `Papers.arxiv_2312_03439.numberK_pos_eq_pow_posWeightMatrix` and
  `numberK_neg_eq_pow_negWeightMatrix`: Theorem 4 matrix-power formulas for $K_{r,s}^\Delta$ via
  $(N_\pm(\Delta))^k$.
* `Papers.arxiv_2312_03439.numberK_mul_length_eq`, `numberK_pos_eq_neg_swap_of_length`,
  `numberK_pos_eq_neg_swap_invariantForm`, and `numberK_pos_eq_neg_swap`: Theorem 5 root-length
  duality
  $K_{r,s}^\Delta = (-1)^{\mathrm{ht}(r) - \mathrm{ht}(s)} \frac{(r,r)}{(s,s)} K_{-s,-r}^\Delta$.

## Source correspondence

* §3.1 (lines 5611–5627): directed graphs $G(\Phi^\pm, \Delta)$, matrices $T_\pm(\Delta)$ and
  $N_\pm(\Delta)$, and Theorems 3 and 4.
* §3.2 (lines 5845–5851): Theorem 5 relating $K_{r,s}^\Delta$ for $r, s \in \Phi^+$ to
  $K_{-s,-r}^\Delta$.

## Formalization Notes

* In §3.1 Theorems 3 and 4 (lines 5619–5626), the natural-number matrix-power formulations
  (`^ ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat`) make the implicitly required
  ordering `(scBase t ht).height s.1 ≤ (scBase t ht).height r.1` explicit; the sum-of-powers
  versions (`card_properRootDecompositions_neg_eq_sum_pow`, `numberK_pos_eq_sum_pow`,
  `numberK_neg_eq_sum_pow`) require no height-ordering hypothesis.
-/

public section

namespace Papers.arxiv_2312_03439

open TauCeti TauCeti.DynkinType

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scBase" => DynkinType.simplyConnectedBase

private theorem root_reflectionPerm_self_eq_neg {t : DynkinType} {ht : t.Valid}
    (α : Fin t.numRoots) :
    (scDatum t ht).root ((scDatum t ht).reflectionPerm α α) = -(scDatum t ht).root α := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

/-! ### 4. Directed Graphs $G(\Phi^\pm, \Delta)$, Matrices $T_\pm(\Delta)$ and $N_\pm(\Delta)$, and
Matrix-Power Theorems -/

/-- Subtype of positive root indices $\Phi^+$ of `t.simplyConnectedRootDatum ht` with respect to
`t.simplyConnectedBase ht`. -/
abbrev posRootsSubtype (t : DynkinType) (ht : t.Valid) : Type :=
  {α : Fin t.numRoots // α ∈ posRoots (scDatum t ht) (scBase t ht)}

/-- Subtype of negative root indices $\Phi^-$ of `t.simplyConnectedRootDatum ht` with respect to
`t.simplyConnectedBase ht`. -/
abbrev negRootsSubtype (t : DynkinType) (ht : t.Valid) : Type :=
  {α : Fin t.numRoots // α ∈ negRoots (scDatum t ht) (scBase t ht)}

/-- Finite enumeration of `posRootsSubtype t ht` via `posRootsFinset`. -/
noncomputable scoped instance instFintypePosRootsSubtype (t : DynkinType) (ht : t.Valid) :
    Fintype (posRootsSubtype t ht) :=
  Fintype.ofFinset (posRootsFinset (scDatum t ht) (scBase t ht))
    (mem_posRootsFinset (scDatum t ht) (scBase t ht))

/-- Finite enumeration of `negRootsSubtype t ht` via `negRootsFinset`. -/
noncomputable scoped instance instFintypeNegRootsSubtype (t : DynkinType) (ht : t.Valid) :
    Fintype (negRootsSubtype t ht) :=
  Fintype.ofFinset (negRootsFinset (scDatum t ht) (scBase t ht))
    (mem_negRootsFinset (scDatum t ht) (scBase t ht))

open scoped Papers.arxiv_2312_03439

/-- Negation bijection $\alpha \mapsto -\alpha$ between `posRootsSubtype t ht` and
`negRootsSubtype t ht`. -/
noncomputable def posToNegSubtype (t : DynkinType) (ht : t.Valid) :
    posRootsSubtype t ht ≃ negRootsSubtype t ht where
  toFun r := ⟨(scDatum t ht).reflectionPerm r.1 r.1,
    (reflectionPerm_self_mem_negRoots_iff_mem_posRoots (scDatum t ht) (scBase t ht) r.1).mpr r.2⟩
  invFun r := ⟨(scDatum t ht).reflectionPerm r.1 r.1,
    (reflectionPerm_self_mem_posRoots_iff_mem_negRoots (scDatum t ht) (scBase t ht) r.1).mpr r.2⟩
  left_inv r := Subtype.ext (reflectionPerm_self_involutive (scDatum t ht) r.1)
  right_inv r := Subtype.ext (reflectionPerm_self_involutive (scDatum t ht) r.1)

/-- Underlying root index of `posToNegSubtype t ht r`. -/
@[simp, grind =]
theorem posToNegSubtype_coe (t : DynkinType) (ht : t.Valid) (r : posRootsSubtype t ht) :
    (posToNegSubtype t ht r).1 = (scDatum t ht).reflectionPerm r.1 r.1 := by rfl

/-- Directed edge relation on positive roots: `s → r` in $G(\Phi^+, \Delta)$ iff there exists
`q ∈ Δ` with `root r = root s + root q`. -/
def PosRootEdge (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots))
    (s r : posRootsSubtype t ht) : Prop :=
  ∃ q ∈ Δ, (scDatum t ht).root r.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q

/-- Directed edge relation on negative roots: `s → r` in $G(\Phi^-, \Delta)$ iff there exists
`q ∈ Δ` with `root r = root s + root q`. -/
def NegRootEdge (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots))
    (s r : negRootsSubtype t ht) : Prop :=
  ∃ q ∈ Δ, (scDatum t ht).root r.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q

/-- The directed graph $G(\Phi^+, \Delta)$ on positive roots. -/
def posRootDigraph (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots)) :
    Digraph (posRootsSubtype t ht) where
  Adj := PosRootEdge t ht Δ

/-- Adjacency in `posRootDigraph` is `PosRootEdge`. -/
@[simp, grind =]
theorem posRootDigraph_adj (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots))
    (s r : posRootsSubtype t ht) :
    (posRootDigraph t ht Δ).Adj s r ↔ PosRootEdge t ht Δ s r := by rfl

/-- The directed graph $G(\Phi^-, \Delta)$ on negative roots. -/
def negRootDigraph (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots)) :
    Digraph (negRootsSubtype t ht) where
  Adj := NegRootEdge t ht Δ

/-- Adjacency in `negRootDigraph` is `NegRootEdge`. -/
@[simp, grind =]
theorem negRootDigraph_adj (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots))
    (s r : negRootsSubtype t ht) :
    (negRootDigraph t ht Δ).Adj s r ↔ NegRootEdge t ht Δ s r := by rfl

private noncomputable def rootStepMatrix (t : DynkinType) (ht : t.Valid)
    (S : Set (Fin t.numRoots)) (Δ : Finset (Fin t.numRoots))
    (w : Fin t.numRoots → Fin t.numRoots → ℤ) :
    Matrix {α : Fin t.numRoots // α ∈ S} {α : Fin t.numRoots // α ∈ S} ℤ :=
  fun s r ↦
    match rootAdd? t ht r.1 ((scDatum t ht).reflectionPerm s.1 s.1) with
    | some q => if q ∈ Δ then w s.1 q else 0
    | none => 0

private theorem rootStepMatrix_apply_of_root_eq_add {t : DynkinType} {ht : t.Valid}
    {S : Set (Fin t.numRoots)} {Δ : Finset (Fin t.numRoots)}
    (w : Fin t.numRoots → Fin t.numRoots → ℤ)
    {s r : {α : Fin t.numRoots // α ∈ S}} {q : Fin t.numRoots} (hq : q ∈ Δ)
    (hr : (scDatum t ht).root r.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q) :
    rootStepMatrix t ht S Δ w s r = w s.1 q := by
  simp [rootStepMatrix, rootAdd?_sub_eq_some_iff.mpr hr, hq]

private theorem rootStepMatrix_apply_eq_zero {t : DynkinType} {ht : t.Valid}
    {S : Set (Fin t.numRoots)} {Δ : Finset (Fin t.numRoots)}
    (w : Fin t.numRoots → Fin t.numRoots → ℤ) {s r : {α : Fin t.numRoots // α ∈ S}}
    (h : ¬ ∃ q ∈ Δ, (scDatum t ht).root r.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q) :
    rootStepMatrix t ht S Δ w s r = 0 := by
  simp only [rootStepMatrix]
  cases hsub : rootAdd? t ht r.1 ((scDatum t ht).reflectionPerm s.1 s.1) with
  | none => rfl
  | some q =>
    dsimp only
    split_ifs with hq
    · exact absurd ⟨q, hq, rootAdd?_sub_eq_some_iff.mp hsub⟩ h
    · rfl

/-- The $|\Phi^+| \times |\Phi^+|$ adjacency matrix $T_+(\Delta)$ of $G(\Phi^+, \Delta)$, whose
`(s, r)` entry is `1` when `(s, r)` is a directed edge (`PosRootEdge t ht Δ s r`) and `0`
otherwise. -/
noncomputable def posAdjMatrix (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots)) :
    Matrix (posRootsSubtype t ht) (posRootsSubtype t ht) ℤ :=
  rootStepMatrix t ht (posRoots (scDatum t ht) (scBase t ht)) Δ (fun _ _ ↦ 1)

/-- Entry characterization of $T_+(\Delta)$: `(posAdjMatrix t ht Δ) s r` is `1` if `PosRootEdge`
holds and `0` otherwise. -/
@[simp, grind =]
theorem posAdjMatrix_apply (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots))
    (s r : posRootsSubtype t ht) [Decidable (PosRootEdge t ht Δ s r)] :
    posAdjMatrix t ht Δ s r = if PosRootEdge t ht Δ s r then 1 else 0 := by
  split_ifs with h
  · obtain ⟨q, hq, hr⟩ := h; exact rootStepMatrix_apply_of_root_eq_add _ hq hr
  · exact rootStepMatrix_apply_eq_zero _ h

/-- The $|\Phi^-| \times |\Phi^-|$ adjacency matrix $T_-(\Delta)$ of $G(\Phi^-, \Delta)$. -/
noncomputable def negAdjMatrix (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots)) :
    Matrix (negRootsSubtype t ht) (negRootsSubtype t ht) ℤ :=
  rootStepMatrix t ht (negRoots (scDatum t ht) (scBase t ht)) Δ (fun _ _ ↦ 1)

/-- Entry characterization of $T_-(\Delta)$: `(negAdjMatrix t ht Δ) s r` is `1` if `NegRootEdge`
holds and `0` otherwise. -/
@[simp, grind =]
theorem negAdjMatrix_apply (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots))
    (s r : negRootsSubtype t ht) [Decidable (NegRootEdge t ht Δ s r)] :
    negAdjMatrix t ht Δ s r = if NegRootEdge t ht Δ s r then 1 else 0 := by
  split_ifs with h
  · obtain ⟨q, hq, hr⟩ := h; exact rootStepMatrix_apply_of_root_eq_add _ hq hr
  · exact rootStepMatrix_apply_eq_zero _ h

/-- The $|\Phi^+| \times |\Phi^+|$ structure-constant weight matrix $N_+(\Delta)$ of
$G(\Phi^+, \Delta)$, whose `(s, r)` entry is $N_{s,q}$ when $q \in \Delta$ satisfies $r = s + q$,
and `0` otherwise. -/
noncomputable def posWeightMatrix (t : DynkinType) (ht : t.Valid)
    (η : ChevalleySignChoice t ht) (Δ : Finset (Fin t.numRoots)) :
    Matrix (posRootsSubtype t ht) (posRootsSubtype t ht) ℤ :=
  rootStepMatrix t ht (posRoots (scDatum t ht) (scBase t ht)) Δ (signedStructureConstant η)

/-- Entry value of $N_+(\Delta)$ on an edge `root r = root s + root q` (`q ∈ Δ`). -/
theorem posWeightMatrix_apply_of_root_eq_add {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    {s r : posRootsSubtype t ht} {q : Fin t.numRoots} (hq : q ∈ Δ)
    (hr : (scDatum t ht).root r.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q) :
    posWeightMatrix t ht η Δ s r = signedStructureConstant η s.1 q :=
  rootStepMatrix_apply_of_root_eq_add _ hq hr

/-- Entry value of $N_+(\Delta)$ is `0` when `(s, r)` is not an edge of $G(\Phi^+, \Delta)$. -/
theorem posWeightMatrix_apply_eq_zero {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    {s r : posRootsSubtype t ht} (h : ¬ PosRootEdge t ht Δ s r) :
    posWeightMatrix t ht η Δ s r = 0 :=
  rootStepMatrix_apply_eq_zero _ h

/-- The $|\Phi^-| \times |\Phi^-|$ structure-constant weight matrix $N_-(\Delta)$ of
$G(\Phi^-, \Delta)$, whose `(s, r)` entry is $N_{s,q}$ when $q \in \Delta$ satisfies $r = s + q$,
and `0` otherwise. -/
noncomputable def negWeightMatrix (t : DynkinType) (ht : t.Valid)
    (η : ChevalleySignChoice t ht) (Δ : Finset (Fin t.numRoots)) :
    Matrix (negRootsSubtype t ht) (negRootsSubtype t ht) ℤ :=
  rootStepMatrix t ht (negRoots (scDatum t ht) (scBase t ht)) Δ (signedStructureConstant η)

/-- Entry value of $N_-(\Delta)$ on an edge `root r = root s + root q` (`q ∈ Δ`). -/
theorem negWeightMatrix_apply_of_root_eq_add {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    {s r : negRootsSubtype t ht} {q : Fin t.numRoots} (hq : q ∈ Δ)
    (hr : (scDatum t ht).root r.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q) :
    negWeightMatrix t ht η Δ s r = signedStructureConstant η s.1 q :=
  rootStepMatrix_apply_of_root_eq_add _ hq hr

/-- Entry value of $N_-(\Delta)$ is `0` when `(s, r)` is not an edge of $G(\Phi^-, \Delta)$. -/
theorem negWeightMatrix_apply_eq_zero {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    {s r : negRootsSubtype t ht} (h : ¬ NegRootEdge t ht Δ s r) :
    negWeightMatrix t ht η Δ s r = 0 :=
  rootStepMatrix_apply_eq_zero _ h

private noncomputable def tupleStepWeight (t : DynkinType) (ht : t.Valid)
    (w : Fin t.numRoots → Fin t.numRoots → ℤ) (s : Fin t.numRoots) :
    List (Fin t.numRoots) → ℤ
  | [] => 1
  | q :: qs =>
    match rootAdd? t ht s q with
    | some s₁ => w s q * tupleStepWeight t ht w s₁ qs
    | none => 0

private theorem sum_rootDecompositionsOfLength_eq_pow_rootStepMatrix
    {t : DynkinType} {ht : t.Valid} {S : Set (Fin t.numRoots)} [Fintype {α // α ∈ S}]
    {Δ : Finset (Fin t.numRoots)}
    (hclosed : ∀ s ∈ S, ∀ q ∈ Δ, ∀ s₁,
      (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q → s₁ ∈ S)
    (w : Fin t.numRoots → Fin t.numRoots → ℤ) (k : ℕ) (s r : {α : Fin t.numRoots // α ∈ S}) :
    (∑ qs ∈ rootDecompositionsOfLength t ht Δ k r.1 s.1, tupleStepWeight t ht w s.1 qs) =
      (rootStepMatrix t ht S Δ w ^ k) s r := by
  induction k generalizing s with
  | zero =>
    simp only [rootDecompositionsOfLength_zero, pow_zero, Matrix.one_apply, Subtype.ext_iff]
    by_cases hrs : r.1 = s.1 <;> simp [hrs, eq_comm, tupleStepWeight]
  | succ k ih =>
    let F (x : Fin t.numRoots) : ℤ :=
      ∑ qs ∈ rootDecompositionsOfLength t ht Δ k r.1 x, tupleStepWeight t ht w x qs
    rw [pow_succ', Matrix.mul_apply, rootDecompositionsOfLength_succ]
    refine (Finset.sum_biUnion (by convert pairwiseDisjoint_cons_rootAdd t ht Δ k r.1 s.1)).trans ?_
    simp_rw [← ih]
    let H (q : Fin t.numRoots) (u : {α // α ∈ S}) : ℤ :=
      if (scDatum t ht).root u.1 = (scDatum t ht).root s.1 + (scDatum t ht).root q then
        w s.1 q * F u.1
      else 0
    have hlhs : ∀ q ∈ Δ,
        (∑ x ∈ (match rootAdd? t ht s.1 q with
          | some s₁ =>
            (rootDecompositionsOfLength t ht Δ k r.1 s₁).map ⟨List.cons q, List.cons_injective⟩
          | none => ∅), tupleStepWeight t ht w s.1 x) =
        ∑ u : {α // α ∈ S}, H q u := by
      intro q hq
      cases hadd : rootAdd? t ht s.1 q with
      | none =>
        have hnone := rootAdd?_eq_none_iff.mp hadd
        simp only [Finset.sum_empty]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        simp only [H, ite_eq_right_iff]
        exact fun hu ↦ absurd ⟨u.1, hu⟩ hnone
      | some s₁ =>
        have hs₁ := rootAdd?_eq_some_iff.mp hadd
        let u₀ : {α // α ∈ S} := ⟨s₁, hclosed s.1 s.2 q hq s₁ hs₁⟩
        simp only [Finset.sum_map, Function.Embedding.coeFn_mk, tupleStepWeight, hadd,
          ← Finset.mul_sum]
        symm
        rw [Finset.sum_eq_single u₀]
        · dsimp only [H, u₀, F]; rw [ite_eq_left_iff]; exact fun hnot ↦ absurd hs₁ hnot
        · intro u _ hne
          simp only [H, ite_eq_right_iff]
          exact fun hu ↦ absurd (Subtype.ext ((scDatum t ht).root.injective (hu.trans hs₁.symm)))
            hne
        · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
    have hrhs : ∀ u : {α // α ∈ S},
        rootStepMatrix t ht S Δ w s u * F u.1 = ∑ q ∈ Δ, H q u := by
      intro u
      simp only [rootStepMatrix]
      cases hsub : rootAdd? t ht u.1 ((scDatum t ht).reflectionPerm s.1 s.1) with
      | none =>
        simp only [zero_mul]
        symm
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp only [H, ite_eq_right_iff]
        intro hu
        have hsome := rootAdd?_sub_eq_some_iff.mpr hu
        simp [hsome] at hsub
      | some q₀ =>
        dsimp only
        have hr₀ := rootAdd?_sub_eq_some_iff.mp hsub
        split_ifs with hq₀
        · symm
          rw [Finset.sum_eq_single q₀]
          · dsimp only [H]; rw [ite_eq_left_iff]; exact fun hnot ↦ absurd hr₀ hnot
          · intro q _ hne
            simp only [H, ite_eq_right_iff]
            intro hu
            exact absurd ((scDatum t ht).root.injective (add_left_cancel (hu.symm.trans hr₀))) hne
          · intro hnot; exact absurd hq₀ hnot
        · simp only [zero_mul]
          symm
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          simp only [H, ite_eq_right_iff]
          intro hu
          have hq_eq : q = q₀ :=
            (scDatum t ht).root.injective (add_left_cancel (hu.symm.trans hr₀))
          exact absurd (hq_eq ▸ hq) hq₀
    exact (Finset.sum_congr rfl hlhs).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ ↦ (hrhs u).symm))

private theorem isClosed_posRoots {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support) :
    ∀ s ∈ posRoots (scDatum t ht) (scBase t ht), ∀ q ∈ Δ, ∀ s₁,
      (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q →
      s₁ ∈ posRoots (scDatum t ht) (scBase t ht) :=
  fun _ hs _ hq _ hs₁ ↦ mem_posRoots_step hs (hΔ hq) hs₁

private theorem isClosed_negRoots {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support) :
    ∀ s ∈ negRoots (scDatum t ht) (scBase t ht), ∀ q ∈ Δ, ∀ s₁,
      (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q →
      s₁ ∈ negRoots (scDatum t ht) (scBase t ht) :=
  fun _ hs _ hq _ hs₁ ↦ mem_negRoots_step hs (hΔ hq) hs₁

private theorem tupleStepWeight_one_of_isRootDecomposition {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) :
    tupleStepWeight t ht (fun _ _ ↦ 1) s qs = 1 := by
  induction h with
  | nil => rfl
  | cons _ hs₁ _ ih => simp [tupleStepWeight, rootAdd?_eq_some_iff.mpr hs₁, ih]

/-- For positive roots `r, s` with `Δ ⊆ b.support` and `height s ≤ height r`, the cardinality of
$Q_{r,s}^\Delta$ equals the `(s, r)` entry of $(T_+(\Delta))^k$, where
$k = \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem card_rootDecompositions_pos_eq_pow_posAdjMatrix {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : posRootsSubtype t ht) (hht : (scBase t ht).height s.1 ≤ (scBase t ht).height r.1) :
    ((rootDecompositions t ht Δ r.1 s.1).card : ℤ) =
      (posAdjMatrix t ht Δ ^ ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat) s r := by
  have hite : rootDecompositions t ht Δ r.1 s.1 =
      rootDecompositionsOfLength t ht Δ
        ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat r.1 s.1 := by
    rw [rootDecompositions_def, ite_eq_left_iff]; exact fun hnot ↦ absurd hht hnot
  rw [hite, posAdjMatrix,
    ← sum_rootDecompositionsOfLength_eq_pow_rootStepMatrix (isClosed_posRoots hΔ),
    Finset.sum_congr rfl fun qs hqs ↦
      tupleStepWeight_one_of_isRootDecomposition (mem_rootDecompositionsOfLength_iff.mp hqs).1]
  simp

/-- For negative roots `r, s` with `Δ ⊆ b.support` and `height s ≤ height r`, the cardinality of
$Q_{r,s}^\Delta$ equals the `(s, r)` entry of $(T_-(\Delta))^k$, where
$k = \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem card_rootDecompositions_neg_eq_pow_negAdjMatrix {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : negRootsSubtype t ht) (hht : (scBase t ht).height s.1 ≤ (scBase t ht).height r.1) :
    ((rootDecompositions t ht Δ r.1 s.1).card : ℤ) =
      (negAdjMatrix t ht Δ ^ ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat) s r := by
  have hite : rootDecompositions t ht Δ r.1 s.1 =
      rootDecompositionsOfLength t ht Δ
        ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat r.1 s.1 := by
    rw [rootDecompositions_def, ite_eq_left_iff]; exact fun hnot ↦ absurd hht hnot
  rw [hite, negAdjMatrix,
    ← sum_rootDecompositionsOfLength_eq_pow_rootStepMatrix (isClosed_negRoots hΔ),
    Finset.sum_congr rfl fun qs hqs ↦
      tupleStepWeight_one_of_isRootDecomposition (mem_rootDecompositionsOfLength_iff.mp hqs).1]
  simp

/-- For distinct positive roots `r ≠ s` with `Δ ⊆ b.support` and `height s ≤ height r`, the number
of $s$-decompositions of `r` with respect to `Δ` equals the `(s, r)` entry of $(T_+(\Delta))^k$,
where $k = \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem card_properRootDecompositions_pos_eq_pow_posAdjMatrix {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    {r s : posRootsSubtype t ht} (hne : r ≠ s)
    (hht : (scBase t ht).height s.1 ≤ (scBase t ht).height r.1) :
    ((properRootDecompositions t ht Δ r.1 s.1).card : ℤ) =
      (posAdjMatrix t ht Δ ^ ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat) s r := by
  rw [properRootDecompositions_eq_rootDecompositions_of_ne Δ (fun h ↦ hne (Subtype.ext h)),
    card_rootDecompositions_pos_eq_pow_posAdjMatrix hΔ r s hht]

/-- For distinct negative roots `r ≠ s` with `Δ ⊆ b.support` and `height s ≤ height r`, the number
of $s$-decompositions of `r` with respect to `Δ` equals the `(s, r)` entry of $(T_-(\Delta))^k$,
where $k = \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem card_properRootDecompositions_neg_eq_pow_negAdjMatrix {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    {r s : negRootsSubtype t ht} (hne : r ≠ s)
    (hht : (scBase t ht).height s.1 ≤ (scBase t ht).height r.1) :
    ((properRootDecompositions t ht Δ r.1 s.1).card : ℤ) =
      (negAdjMatrix t ht Δ ^ ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat) s r := by
  rw [properRootDecompositions_eq_rootDecompositions_of_ne Δ (fun h ↦ hne (Subtype.ext h)),
    card_rootDecompositions_neg_eq_pow_negAdjMatrix hΔ r s hht]

private theorem tupleStepWeight_signedStructureConstant {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (s : Fin t.numRoots) (qs : List (Fin t.numRoots)) :
    tupleStepWeight t ht (signedStructureConstant η) s qs = decompositionWeight η s qs := by
  induction qs generalizing s with
  | nil => simp [tupleStepWeight]
  | cons q qs ih =>
    simp only [tupleStepWeight, decompositionWeight_cons]
    cases rootAdd? t ht s q with
    | none => rfl
    | some s₁ => dsimp only; rw [ih]

/-- For positive roots `r, s` with `Δ ⊆ b.support` and `height s ≤ height r`, the number
$K_{r,s}^\Delta$ equals the `(s, r)` entry of $(N_+(\Delta))^k$, where
$k = \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem numberK_pos_eq_pow_posWeightMatrix {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : posRootsSubtype t ht) (hht : (scBase t ht).height s.1 ≤ (scBase t ht).height r.1) :
    numberK t ht η Δ r.1 s.1 =
      (posWeightMatrix t ht η Δ ^
        ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat) s r := by
  have hite : rootDecompositions t ht Δ r.1 s.1 =
      rootDecompositionsOfLength t ht Δ
        ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat r.1 s.1 := by
    rw [rootDecompositions_def, ite_eq_left_iff]; exact fun hnot ↦ absurd hht hnot
  rw [numberK_def, hite, posWeightMatrix,
    ← sum_rootDecompositionsOfLength_eq_pow_rootStepMatrix (isClosed_posRoots hΔ)]
  exact Finset.sum_congr rfl fun qs _ ↦ (tupleStepWeight_signedStructureConstant η s.1 qs).symm

/-- For negative roots `r, s` with `Δ ⊆ b.support` and `height s ≤ height r`, the number
$K_{r,s}^\Delta$ equals the `(s, r)` entry of $(N_-(\Delta))^k$, where
$k = \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem numberK_neg_eq_pow_negWeightMatrix {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : negRootsSubtype t ht) (hht : (scBase t ht).height s.1 ≤ (scBase t ht).height r.1) :
    numberK t ht η Δ r.1 s.1 =
      (negWeightMatrix t ht η Δ ^
        ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat) s r := by
  have hite : rootDecompositions t ht Δ r.1 s.1 =
      rootDecompositionsOfLength t ht Δ
        ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat r.1 s.1 := by
    rw [rootDecompositions_def, ite_eq_left_iff]; exact fun hnot ↦ absurd hht hnot
  rw [numberK_def, hite, negWeightMatrix,
    ← sum_rootDecompositionsOfLength_eq_pow_rootStepMatrix (isClosed_negRoots hΔ)]
  exact Finset.sum_congr rfl fun qs _ ↦ (tupleStepWeight_signedStructureConstant η s.1 qs).symm

private theorem rootStepMatrix_pow_apply_eq_zero_of_height_ne
    {t : DynkinType} {ht : t.Valid} {S : Set (Fin t.numRoots)} [Fintype {α // α ∈ S}]
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (hclosed : ∀ s ∈ S, ∀ q ∈ Δ, ∀ s₁,
      (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q → s₁ ∈ S)
    (w : Fin t.numRoots → Fin t.numRoots → ℤ) (k : ℕ) (s r : {α : Fin t.numRoots // α ∈ S})
    (hk : (k : ℤ) ≠ (scBase t ht).height r.1 - (scBase t ht).height s.1) :
    (rootStepMatrix t ht S Δ w ^ k) s r = 0 := by
  rw [← sum_rootDecompositionsOfLength_eq_pow_rootStepMatrix hclosed w k s r]
  refine Finset.sum_eq_zero fun qs hqs ↦ ?_
  obtain ⟨hdecomp, hlen⟩ := mem_rootDecompositionsOfLength_iff.mp hqs
  have hht := hdecomp.height_eq hΔ; omega

/-- Total path-count sum formula on negative roots: if $\mathrm{ht}(r) - \mathrm{ht}(s) \le N$, the
number of $s$-decompositions of `r` equals $\sum_{k=1}^N (T_-(\Delta)^k)_{s,r}$ for every pair
`(s, r)` simultaneously. -/
theorem card_properRootDecompositions_neg_eq_sum_pow {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (N : ℕ) (s r : negRootsSubtype t ht)
    (hN : (scBase t ht).height r.1 - (scBase t ht).height s.1 ≤ N) :
    ((properRootDecompositions t ht Δ r.1 s.1).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 N, (negAdjMatrix t ht Δ ^ k) s r := by
  rcases le_or_gt ((scBase t ht).height r.1 - (scBase t ht).height s.1) 0 with hd | hd
  · have hemp : properRootDecompositions t ht Δ r.1 s.1 = ∅ := by
      by_cases hrs : r = s
      · subst hrs; simp
      · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
        rw [properRootDecompositions_eq_rootDecompositions_of_ne Δ hrs']
        exact rootDecompositions_eq_empty_of_height_le_of_ne Δ (by omega) hrs'
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact rootStepMatrix_pow_apply_eq_zero_of_height_ne hΔ (isClosed_negRoots hΔ) _ k s r
      (by omega)
  · have hne : r ≠ s := by rintro rfl; omega
    rw [card_properRootDecompositions_neg_eq_pow_negAdjMatrix hΔ hne (by omega)]
    symm
    refine Finset.sum_eq_single ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat ?_ ?_
    · intro k _ hk
      exact rootStepMatrix_pow_apply_eq_zero_of_height_ne hΔ (isClosed_negRoots hΔ) _ k s r
        (by omega)
    · intro hnot; rw [Finset.mem_Icc] at hnot; omega

/-- Unipotent sum formula for $K_{r,s}^\Delta$ on positive roots: if
$\mathrm{ht}(r) - \mathrm{ht}(s) \le N$, then $K_{r,s}^\Delta = \sum_{k=0}^N (N_+(\Delta)^k)_{s,r}$
for every pair `(s, r)` simultaneously. -/
theorem numberK_pos_eq_sum_pow {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (N : ℕ) (s r : posRootsSubtype t ht)
    (hN : (scBase t ht).height r.1 - (scBase t ht).height s.1 ≤ N) :
    numberK t ht η Δ r.1 s.1 =
      ∑ k ∈ Finset.range (N + 1), (posWeightMatrix t ht η Δ ^ k) s r := by
  rcases lt_or_ge ((scBase t ht).height r.1 - (scBase t ht).height s.1) 0 with hd | hd
  · rw [numberK_eq_zero_of_height_lt η Δ (by omega)]
    symm
    exact Finset.sum_eq_zero fun k _ ↦
      rootStepMatrix_pow_apply_eq_zero_of_height_ne hΔ (isClosed_posRoots hΔ) _ k s r (by omega)
  · rw [numberK_pos_eq_pow_posWeightMatrix η hΔ r s (by omega)]
    symm
    refine Finset.sum_eq_single ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat ?_ ?_
    · intro k _ hk
      exact rootStepMatrix_pow_apply_eq_zero_of_height_ne hΔ (isClosed_posRoots hΔ) _ k s r
        (by omega)
    · intro hnot; rw [Finset.mem_range] at hnot; omega

/-- Unipotent sum formula for $K_{r,s}^\Delta$ on negative roots: if
$\mathrm{ht}(r) - \mathrm{ht}(s) \le N$, then $K_{r,s}^\Delta = \sum_{k=0}^N (N_-(\Delta)^k)_{s,r}$
for every pair `(s, r)` simultaneously. -/
theorem numberK_neg_eq_sum_pow {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (N : ℕ) (s r : negRootsSubtype t ht)
    (hN : (scBase t ht).height r.1 - (scBase t ht).height s.1 ≤ N) :
    numberK t ht η Δ r.1 s.1 =
      ∑ k ∈ Finset.range (N + 1), (negWeightMatrix t ht η Δ ^ k) s r := by
  rcases lt_or_ge ((scBase t ht).height r.1 - (scBase t ht).height s.1) 0 with hd | hd
  · rw [numberK_eq_zero_of_height_lt η Δ (by omega)]
    symm
    exact Finset.sum_eq_zero fun k _ ↦
      rootStepMatrix_pow_apply_eq_zero_of_height_ne hΔ (isClosed_negRoots hΔ) _ k s r (by omega)
  · rw [numberK_neg_eq_pow_negWeightMatrix η hΔ r s (by omega)]
    symm
    refine Finset.sum_eq_single ((scBase t ht).height r.1 - (scBase t ht).height s.1).toNat ?_ ?_
    · intro k _ hk
      exact rootStepMatrix_pow_apply_eq_zero_of_height_ne hΔ (isClosed_negRoots hΔ) _ k s r
        (by omega)
    · intro hnot; rw [Finset.mem_range] at hnot; omega

/-- Reindexing transfer for square matrix powers along any index equivalence `e : κ ≃ ι`, allowing
direct specialization of the matrix-power formulas to enumerated `Fin n` root tables. -/
theorem matrix_reindex_pow_apply {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Semiring R]
    (e : κ ≃ ι) (M : Matrix κ κ R) (k : ℕ) (i j : ι) :
    ((Matrix.reindex e e M) ^ k) i j = (M ^ k) (e.symm i) (e.symm j) := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [ih, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun x ↦ M (e.symm i) x * (M ^ k) x (e.symm j))

/-! ### 5. Root-Length Duality Between Positive and Negative $K_{r,s}^\Delta$ -/

private theorem pairingIn_int_eq_pairing {t : DynkinType} {ht : t.Valid}
    (i j : Fin t.numRoots) :
    (scDatum t ht).pairingIn ℤ i j = (scDatum t ht).pairing i j := by
  simpa using (scDatum t ht).algebraMap_pairingIn ℤ i j

private theorem length_add_of_symm {t : DynkinType} {ht : t.Valid}
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K))
    {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    len γ = len α + ((scDatum t ht).pairing β α : K) * len α + len β := by
  have hpair : ∀ j, (scDatum t ht).pairing γ j =
      (scDatum t ht).pairing α j + (scDatum t ht).pairing β j := fun j ↦ by
    rw [← (scDatum t ht).root_coroot'_eq_pairing, hγ, map_add,
      (scDatum t ht).root_coroot'_eq_pairing, (scDatum t ht).root_coroot'_eq_pairing]
  have htwo : (2 : K) * len γ =
      2 * (len α + ((scDatum t ht).pairing β α : K) * len α + len β) := by
    have hpγγ : ((scDatum t ht).pairing γ γ : K) = 2 := by simp
    have hpαα : ((scDatum t ht).pairing α α : K) = 2 := by simp
    have hpββ : ((scDatum t ht).pairing β β : K) = 2 := by simp
    calc
      (2 : K) * len γ = len γ * ((scDatum t ht).pairing γ γ : K) := by rw [hpγγ]; ring
      _ = len γ * (((scDatum t ht).pairing α γ : K) + ((scDatum t ht).pairing β γ : K)) := by
        rw [hpair γ, Int.cast_add]
      _ = len α * ((scDatum t ht).pairing γ α : K) + len β * ((scDatum t ht).pairing γ β : K) := by
        rw [mul_add, hsym γ α, hsym γ β]
      _ = len α * (((scDatum t ht).pairing α α : K) + ((scDatum t ht).pairing β α : K)) +
            len β * (((scDatum t ht).pairing α β : K) + ((scDatum t ht).pairing β β : K)) := by
        rw [hpair α, hpair β, Int.cast_add, Int.cast_add]
      _ = 2 * (len α + ((scDatum t ht).pairing β α : K) * len α + len β) := by
        rw [hpαα, hpββ, mul_add, mul_add, ← hsym α β]; ring
  exact mul_left_cancel₀ two_ne_zero htwo

private theorem length_eq_of_pairing_eq_zero {t : DynkinType} {ht : t.Valid}
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K))
    {i j k : Fin t.numRoots}
    (hk : (scDatum t ht).root k = (scDatum t ht).root i + (scDatum t ht).root j)
    (hij₀ : (scDatum t ht).pairing i j = 0) :
    len i = len j := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have hji₀ : (scDatum t ht).pairing j i = 0 :=
    ((scDatum t ht).pairing_eq_zero_iff' (i := i) (j := j)).mp hij₀
  have hki : (scDatum t ht).pairing k i = 2 := by
    rw [← (scDatum t ht).root_coroot'_eq_pairing, hk, map_add,
      (scDatum t ht).root_coroot'_eq_pairing, (scDatum t ht).root_coroot'_eq_pairing,
      hji₀, (scDatum t ht).pairing_same, add_zero]
  have hkj : (scDatum t ht).pairing k j = 2 := by
    rw [← (scDatum t ht).root_coroot'_eq_pairing, hk, map_add,
      (scDatum t ht).root_coroot'_eq_pairing, (scDatum t ht).root_coroot'_eq_pairing,
      hij₀, (scDatum t ht).pairing_same, zero_add]
  obtain ⟨hik, hik'⟩ := (scDatum t ht).root_ne_and_root_ne_neg_of_root_eq_add hk
  obtain ⟨hjk, hjk'⟩ := (scDatum t ht).root_ne_and_root_ne_neg_of_root_eq_add
    (i := j) (j := i) (k := k) (hk.trans (add_comm _ _))
  have hpik := (scDatum t ht).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i k hik hik'
  have hpjk := (scDatum t ht).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' j k hjk hjk'
  rw [pairingIn_int_eq_pairing, pairingIn_int_eq_pairing, hki] at hpik
  rw [pairingIn_int_eq_pairing, pairingIn_int_eq_pairing, hkj] at hpjk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpik hpjk
  have hik₁ : (scDatum t ht).pairing i k = 1 := by omega
  have hjk₁ : (scDatum t ht).pairing j k = 1 := by omega
  have hi := hsym i k; have hj := hsym j k
  rw [hki, hik₁] at hi; rw [hkj, hjk₁] at hj
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  calc
    (2 : K) * len i = len i * ((2 : ℤ) : K) := by push_cast; ring
    _ = len k * ((1 : ℤ) : K) := hi
    _ = len j * ((2 : ℤ) : K) := hj.symm
    _ = (2 : K) * len j := by push_cast; ring

private theorem chainTopCoeff_mul_length_eq {t : DynkinType} {ht : t.Valid}
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K))
    {i j k : Fin t.numRoots}
    (hk : (scDatum t ht).root k = (scDatum t ht).root i + (scDatum t ht).root j) :
    ((scDatum t ht).chainTopCoeff i j : K) * len k =
      ((scDatum t ht).chainBotCoeff i j + 1 : ℕ) * len j := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have hadd : (scDatum t ht).root i + (scDatum t ht).root j ∈ Set.range (scDatum t ht).root :=
    ⟨k, hk⟩
  have hij := (scDatum t ht).linearIndependent_of_add_mem_range_root' hadd
  have hji := (scDatum t ht).linearIndependent_of_add_mem_range_root'
    (i := j) (j := i) ⟨k, hk.trans (add_comm _ _)⟩
  have hbot : (scDatum t ht).chainBotCoeff i j = (scDatum t ht).chainBotCoeff j i :=
    (scDatum t ht).chainBotCoeff_comm_of_root_add_mem hadd
  have hpq : (scDatum t ht).pairing j i =
      ((scDatum t ht).chainBotCoeff i j : ℤ) - (scDatum t ht).chainTopCoeff i j := by
    rw [← pairingIn_int_eq_pairing, (scDatum t ht).chainBotCoeff_sub_chainTopCoeff hij]
  have hpq' : (scDatum t ht).pairing i j =
      ((scDatum t ht).chainBotCoeff j i : ℤ) - (scDatum t ht).chainTopCoeff j i := by
    rw [← pairingIn_int_eq_pairing, (scDatum t ht).chainBotCoeff_sub_chainTopCoeff hji]
  have hlength := hsym i j
  rw [hpq, hpq', ← hbot] at hlength
  rw [length_add_of_symm len hsym hk, hpq]
  rcases (scDatum t ht).chainCoeff_cases_of_root_add_mem hadd with h | ⟨hp, hq, hq'⟩ |
      ⟨hp, hq, hq'⟩ | ⟨hp, hq, hq'⟩ | ⟨hp, hq, hq'⟩
  · rw [h]; push_cast; ring
  · norm_num [hp, hq, hq', hbot] at hlength ⊢; rw [← hlength]; ring
  · norm_num [hp, hq, hq', hbot] at hlength ⊢; rw [← hlength]; ring
  · have hij₀ : (scDatum t ht).pairing i j = 0 := by rw [hpq', ← hbot, hp, hq']; norm_num
    have heq := length_eq_of_pairing_eq_zero len hsym hk hij₀
    norm_num [hp, hq]; rw [heq]; ring
  · norm_num [hp, hq, hq', hbot] at hlength ⊢; rw [hlength]; ring

private theorem structureConstant_mul_structureConstant_reflectionPerm_self
    {t : DynkinType} {ht : t.Valid} {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    t.structureConstant ht α β *
        t.structureConstant ht ((scDatum t ht).reflectionPerm α α) γ =
      ((scDatum t ht).chainTopCoeff α β * ((scDatum t ht).chainBotCoeff α β + 1) : ℕ) := by
  let H := t.cartanSubalgebra ht
  let L := t.lieAlgebra ht
  let wα : LieModule.Weight ℚ H L := t.rootEquiv ht α
  let wβ : LieModule.Weight ℚ H L := t.rootEquiv ht β
  have hβ_sum : (scDatum t ht).root β =
      (scDatum t ht).root ((scDatum t ht).reflectionPerm α α) + (scDatum t ht).root γ := by
    rw [root_reflectionPerm_self_eq_neg, hγ]; abel
  have hlie₁ : ⁅t.chevalleySystem ht α, t.chevalleySystem ht β⁆ =
      (t.structureConstant ht α β : ℚ) • t.chevalleySystem ht γ := by
    rw [Int.cast_smul_eq_zsmul]; exact t.lie_chevalleySystem_eq_structureConstant_zsmul hγ
  have hlie₂ :
      ⁅t.chevalleySystem ht ((scDatum t ht).reflectionPerm α α), t.chevalleySystem ht γ⁆ =
        (t.structureConstant ht ((scDatum t ht).reflectionPerm α α) γ : ℚ) •
          t.chevalleySystem ht β := by
    rw [Int.cast_smul_eq_zsmul]; exact t.lie_chevalleySystem_eq_structureConstant_zsmul hβ_sum
  have hf_mem : t.chevalleySystem ht ((scDatum t ht).reflectionPerm α α) ∈
      LieAlgebra.rootSpace H (-wα) := by
    have hmem := t.chevalleySystem_mem_rootSpace ht ((scDatum t ht).reflectionPerm α α)
    rwa [rootEquiv_reflectionPerm_self] at hmem
  have hmul_rat :
      (t.structureConstant ht α β : ℚ) *
          (t.structureConstant ht ((scDatum t ht).reflectionPerm α α) γ : ℚ) =
        (LieModule.chainTopCoeff (wα : H → ℚ) wβ *
          (LieModule.chainBotCoeff (wα : H → ℚ) wβ + 1) : ℕ) :=
    mul_eq_of_lie_eq_smul
      (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht α))
      (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht β))
      (t.isSl2Triple_chevalleySystem ht α) (t.chevalleySystem_mem_rootSpace ht α) hf_mem
      (t.chevalleySystem_mem_rootSpace ht β) (t.isSl2Triple_chevalleySystem ht β).e_ne_zero
      hlie₁ hlie₂
  have hadd_rat :
      (LieAlgebra.IsKilling.rootSystem H).root (t.rootEquiv ht α) +
        (LieAlgebra.IsKilling.rootSystem H).root (t.rootEquiv ht β) ∈
        Set.range (LieAlgebra.IsKilling.rootSystem H).root := by
    refine ⟨t.rootEquiv ht γ, ?_⟩
    ext x
    simpa only [LieAlgebra.IsKilling.rootSystem_root_apply, LinearMap.add_apply,
      LieModule.Weight.toLinear_apply, Pi.add_apply] using
      congrFun (coe_rootEquiv_eq_add_iff.2 hγ) x
  have hlin : LinearIndependent ℚ
      ![(wα : Module.Dual ℚ H), (wβ : Module.Dual ℚ H)] := by
    simpa only [LieAlgebra.IsKilling.rootSystem_root_apply] using
      (LieAlgebra.IsKilling.rootSystem H).linearIndependent_of_add_mem_range_root' hadd_rat
  have htop_lie :
      LieModule.chainTopCoeff (wα : H → ℚ) wβ =
        (LieAlgebra.IsKilling.rootSystem H).chainTopCoeff (t.rootEquiv ht α) (t.rootEquiv ht β) :=
    (rootSystem_chainCoeffs_eq (a := wα) (b := wβ) hlin).1.symm
  have htop_rat :
      (LieAlgebra.IsKilling.rootSystem H).chainTopCoeff (t.rootEquiv ht α) (t.rootEquiv ht β) =
        (scDatum t ht).chainTopCoeff α β := by
    rw [rootEquiv_eq_indexEquiv,
      (t.rationalRootSystemEquiv ht).toHom.chainTopCoeff_indexEquiv α β,
      chainTopCoeff_rationalRootSystem]
  have hbot_lie : LieModule.chainBotCoeff (wα : H → ℚ) wβ =
      (scDatum t ht).chainBotCoeff α β := t.chainBotCoeff_rootEquiv ⟨γ, hγ⟩
  rw [htop_lie, htop_rat, hbot_lie] at hmul_rat
  exact_mod_cast hmul_rat

private theorem signedStructureConstant_step_length_eq {t : DynkinType} {ht : t.Valid}
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (η : ChevalleySignChoice t ht) (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K))
    {s q s₁ : Fin t.numRoots}
    (hs₁ : (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q) :
    (signedStructureConstant η s q : K) * len s =
      -(signedStructureConstant η ((scDatum t ht).reflectionPerm s₁ s₁) q : K) * len s₁ := by
  have hs₁' : (scDatum t ht).root s₁ = (scDatum t ht).root q + (scDatum t ht).root s :=
    hs₁.trans (add_comm _ _)
  have hopp_sum : (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) =
      (scDatum t ht).root ((scDatum t ht).reflectionPerm s₁ s₁) + (scDatum t ht).root q := by
    rw [root_reflectionPerm_self_eq_neg, root_reflectionPerm_self_eq_neg, hs₁]; abel
  let N₁ : ℤ := t.structureConstant ht q s
  let N₂ : ℤ := t.structureConstant ht ((scDatum t ht).reflectionPerm q q) s₁
  have hN₁_ne : (N₁ : K) ≠ 0 := Int.cast_ne_zero.mpr (structureConstant_ne_zero ⟨s₁, hs₁'⟩)
  have hN₁_sq : (N₁ : K) * (N₁ : K) =
      (((scDatum t ht).chainBotCoeff q s + 1 : ℕ) : K) *
        (((scDatum t ht).chainBotCoeff q s + 1 : ℕ) : K) := by
    rcases structureConstant_eq_natCast_or_eq_neg_natCast ⟨s₁, hs₁'⟩ with h | h <;>
      · dsimp only [N₁]; rw [h]; push_cast; ring
  have hN₁N₂ : (N₁ : K) * (N₂ : K) =
      ((scDatum t ht).chainTopCoeff q s : K) *
        (((scDatum t ht).chainBotCoeff q s + 1 : ℕ) : K) := by
    have hz := structureConstant_mul_structureConstant_reflectionPerm_self hs₁'
    simpa [N₁, N₂] using congr_arg (Int.cast : ℤ → K) hz
  have hchain_len := chainTopCoeff_mul_length_eq len hsym hs₁'
  have hN₂_len : (N₂ : K) * len s₁ = (N₁ : K) * len s := by
    apply mul_left_cancel₀ hN₁_ne
    calc
      (N₁ : K) * ((N₂ : K) * len s₁) = ((N₁ : K) * (N₂ : K)) * len s₁ := (mul_assoc ..).symm
      _ = (((scDatum t ht).chainBotCoeff q s + 1 : ℕ) : K) *
            (((scDatum t ht).chainTopCoeff q s : K) * len s₁) := by rw [hN₁N₂]; ring
      _ = ((((scDatum t ht).chainBotCoeff q s + 1 : ℕ) : K) *
            (((scDatum t ht).chainBotCoeff q s + 1 : ℕ) : K)) * len s := by
        rw [hchain_len, mul_assoc]
      _ = (N₁ : K) * ((N₁ : K) * len s) := by rw [← hN₁_sq, mul_assoc]
  have hopp_sc : t.structureConstant ht ((scDatum t ht).reflectionPerm s₁ s₁) q = N₂ := by
    have hinvol :
        (scDatum t ht).reflectionPerm ((scDatum t ht).reflectionPerm q q)
          ((scDatum t ht).reflectionPerm q q) = q :=
      reflectionPerm_self_involutive (scDatum t ht) q
    calc
      t.structureConstant ht ((scDatum t ht).reflectionPerm s₁ s₁) q =
          -t.structureConstant ht q ((scDatum t ht).reflectionPerm s₁ s₁) :=
        structureConstant_skew ..
      _ = -t.structureConstant ht
            ((scDatum t ht).reflectionPerm ((scDatum t ht).reflectionPerm q q)
              ((scDatum t ht).reflectionPerm q q))
            ((scDatum t ht).reflectionPerm s₁ s₁) := by rw [hinvol]
      _ = N₂ := by rw [structureConstant_reflectionPerm_self_reflectionPerm_self, neg_neg]
  have hsq_sc : t.structureConstant ht s q = -N₁ := structureConstant_skew q s
  rw [signedStructureConstant_of_root_eq_add η hs₁,
    signedStructureConstant_of_root_eq_add η hopp_sum,
    η.sign_opposite s₁, η.sign_opposite s, hopp_sc, hsq_sc]
  push_cast
  calc
    (η.sign s : K) * (η.sign q : K) * (η.sign s₁ : K) * -(N₁ : K) * len s =
        -(η.sign s : K) * (η.sign q : K) * (η.sign s₁ : K) * ((N₁ : K) * len s) := by ring
    _ = -(η.sign s : K) * (η.sign q : K) * (η.sign s₁ : K) * ((N₂ : K) * len s₁) := by
      rw [hN₂_len]
    _ = -((η.sign s₁ : K) * (η.sign q : K) * (η.sign s : K) * (N₂ : K)) * len s₁ := by ring

private theorem IsRootDecomposition.reverse_reflectionPerm_self {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) :
    IsRootDecomposition t ht Δ ((scDatum t ht).reflectionPerm r r) qs.reverse
      ((scDatum t ht).reflectionPerm s s) := by
  induction h with
  | nil s => exact .nil _
  | @cons s q s₁ r qs hq hs₁ _ ih =>
    rw [List.reverse_cons]
    refine ih.snoc hq ?_
    rw [root_reflectionPerm_self_eq_neg, root_reflectionPerm_self_eq_neg, hs₁]; abel

private theorem IsRootDecomposition.decompositionWeight_mul_length_eq
    {t : DynkinType} {ht : t.Valid} {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r)
    (η : ChevalleySignChoice t ht) (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K)) :
    (decompositionWeight η s qs : K) * len s =
      (-1 : K) ^ qs.length *
        (decompositionWeight η ((scDatum t ht).reflectionPerm r r) qs.reverse : K) * len r := by
  induction h with
  | nil s => simp
  | @cons s q s₁ r qs _ hs₁ hrest ih =>
    have hrev := hrest.reverse_reflectionPerm_self
    rw [decompositionWeight_cons_of_root_eq_add η hs₁, List.reverse_cons,
      hrev.decompositionWeight_snoc η q, List.length_cons, pow_succ]
    push_cast
    calc
      ((signedStructureConstant η s q : K) * (decompositionWeight η s₁ qs : K)) * len s =
          ((signedStructureConstant η s q : K) * len s) * (decompositionWeight η s₁ qs : K) := by
        ring
      _ = (-(signedStructureConstant η ((scDatum t ht).reflectionPerm s₁ s₁) q : K)) *
            ((decompositionWeight η s₁ qs : K) * len s₁) := by
        rw [signedStructureConstant_step_length_eq η len hsym hs₁]; ring
      _ = (-1 : K) ^ qs.length * (-1) *
            ((decompositionWeight η ((scDatum t ht).reflectionPerm r r) qs.reverse : K) *
              (signedStructureConstant η ((scDatum t ht).reflectionPerm s₁ s₁) q : K)) * len r := by
        rw [ih]; ring

/-- Cross-multiplied root-length duality for $K_{r,s}^\Delta$ over any characteristic-zero integral
domain `K` (including `ℤ`, `ℚ`, `ℝ`, and `ℂ`) and any Cartan-symmetrizing length function `len`:
when `Δ ⊆ b.support`,
$K_{r,s}^\Delta \cdot \mathrm{len}(s) = (-1)^{|\mathrm{ht}(r) - \mathrm{ht}(s)|} \mathrm{len}(r)
K_{-s,-r}^\Delta$. -/
theorem numberK_mul_length_eq {t : DynkinType} {ht : t.Valid}
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (η : ChevalleySignChoice t ht) (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K))
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : Fin t.numRoots) :
    (numberK t ht η Δ r s : K) * len s =
      (-1 : K) ^ ((scBase t ht).height r - (scBase t ht).height s).natAbs * len r *
        (numberK t ht η Δ ((scDatum t ht).reflectionPerm s s)
          ((scDatum t ht).reflectionPerm r r) : K) := by
  have hinvol (x : Fin t.numRoots) :
      (scDatum t ht).reflectionPerm ((scDatum t ht).reflectionPerm x x)
        ((scDatum t ht).reflectionPerm x x) = x :=
    reflectionPerm_self_involutive (scDatum t ht) x
  rw [numberK_def, numberK_def, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_bij (fun qs _ ↦ qs.reverse) ?_ ?_ ?_ ?_
  · intro qs hqs
    exact (mem_rootDecompositions_iff hΔ).mpr
      ((mem_rootDecompositions_iff hΔ).mp hqs).reverse_reflectionPerm_self
  · intro qs₁ _ qs₂ _ heq; exact List.reverse_injective heq
  · intro qs hqs
    refine ⟨qs.reverse, ?_, List.reverse_reverse qs⟩
    have hrev := ((mem_rootDecompositions_iff hΔ).mp hqs).reverse_reflectionPerm_self
    rw [hinvol s, hinvol r] at hrev
    exact (mem_rootDecompositions_iff hΔ).mpr hrev
  · intro qs hqs
    have hdecomp := (mem_rootDecompositions_iff hΔ).mp hqs
    have hlen : qs.length = ((scBase t ht).height r - (scBase t ht).height s).natAbs := by
      have h1 := hdecomp.height_eq hΔ; omega
    rw [hdecomp.decompositionWeight_mul_length_eq η len hsym, hlen]; ring

/-- Division form of root-length duality over any characteristic-zero field `K` (such as `ℚ`, `ℝ`,
or `ℂ`) for any Cartan-symmetrizing length function `len` with `len s ≠ 0`:
$K_{r,s}^\Delta = (-1)^{\mathrm{ht}(r) - \mathrm{ht}(s)} \frac{\mathrm{len}(r)}{\mathrm{len}(s)}
K_{-s,-r}^\Delta$ for all `r, s` (without height restriction). -/
theorem numberK_pos_eq_neg_swap_of_length {t : DynkinType} {ht : t.Valid}
    {K : Type*} [Field K] [CharZero K]
    (η : ChevalleySignChoice t ht) (len : Fin t.numRoots → K)
    (hsym : ∀ α β,
      len α * ((scDatum t ht).pairing β α : K) = len β * ((scDatum t ht).pairing α β : K))
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : Fin t.numRoots) (hlen_ne : len s ≠ 0) :
    (numberK t ht η Δ r s : K) =
      (-1 : K) ^ ((scBase t ht).height r - (scBase t ht).height s) * (len r / len s) *
        (numberK t ht η Δ ((scDatum t ht).reflectionPerm s s)
          ((scDatum t ht).reflectionPerm r r) : K) := by
  rcases lt_or_ge ((scBase t ht).height r) ((scBase t ht).height s) with hlt | hge
  · have hopp_lt : (scBase t ht).height ((scDatum t ht).reflectionPerm s s) <
        (scBase t ht).height ((scDatum t ht).reflectionPerm r r) := by
      rw [height_reflectionPerm_self_eq_neg, height_reflectionPerm_self_eq_neg]; omega
    rw [numberK_eq_zero_of_height_lt η Δ hlt, numberK_eq_zero_of_height_lt η Δ hopp_lt]; simp
  · have hmul := numberK_mul_length_eq η len hsym hΔ r s
    have hcast : (((scBase t ht).height r - (scBase t ht).height s).natAbs : ℤ) =
        (scBase t ht).height r - (scBase t ht).height s := Int.natAbs_of_nonneg (by omega)
    rw [← hcast, zpow_natCast]
    apply mul_right_cancel₀ hlen_ne
    rw [hmul]; field_simp [hlen_ne]

/-- Root-length duality for $K_{r,s}^\Delta$ with respect to any Weyl-invariant symmetric bilinear
form `B : (t.rationalRootSystem ht).InvariantForm` on the rational root system. -/
theorem numberK_pos_eq_neg_swap_invariantForm {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (B : (t.rationalRootSystem ht).InvariantForm)
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support) (r s : Fin t.numRoots) :
    (numberK t ht η Δ r s : ℚ) =
      (-1 : ℚ) ^ ((scBase t ht).height r - (scBase t ht).height s) *
        (B.form ((t.rationalRootSystem ht).root r) ((t.rationalRootSystem ht).root r) /
          B.form ((t.rationalRootSystem ht).root s) ((t.rationalRootSystem ht).root s)) *
        (numberK t ht η Δ ((scDatum t ht).reflectionPerm s s)
          ((scDatum t ht).reflectionPerm r r) : ℚ) := by
  refine numberK_pos_eq_neg_swap_of_length η
    (fun α ↦ B.form ((t.rationalRootSystem ht).root α) ((t.rationalRootSystem ht).root α))
    (fun α β ↦ ?_) hΔ r s (B.ne_zero s)
  have hswap := B.pairing_mul_eq_pairing_mul_swap α β
  rw [pairing_rationalRootSystem, pairing_rationalRootSystem] at hswap
  linear_combination hswap

/-- Root-length duality for $K_{r,s}^\Delta$ on positive roots $r, s \in \Phi^+$ with respect to
the canonical invariant form `(t.rationalRootSystem ht).toInvariantForm`:
$K_{r,s}^\Delta = (-1)^{\mathrm{ht}(r) - \mathrm{ht}(s)} \frac{(r,r)}{(s,s)} K_{-s,-r}^\Delta$. -/
theorem numberK_pos_eq_neg_swap {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    (r s : posRootsSubtype t ht) :
    let B := (t.rationalRootSystem ht).toInvariantForm
    (numberK t ht η Δ r.1 s.1 : ℚ) =
      (-1 : ℚ) ^ ((scBase t ht).height r.1 - (scBase t ht).height s.1) *
        (B.form ((t.rationalRootSystem ht).root r.1) ((t.rationalRootSystem ht).root r.1) /
          B.form ((t.rationalRootSystem ht).root s.1) ((t.rationalRootSystem ht).root s.1)) *
        (numberK t ht η Δ (posToNegSubtype t ht s).1 (posToNegSubtype t ht r).1 : ℚ) :=
  numberK_pos_eq_neg_swap_invariantForm η (t.rationalRootSystem ht).toInvariantForm hΔ r.1 s.1

end Papers.arxiv_2312_03439
