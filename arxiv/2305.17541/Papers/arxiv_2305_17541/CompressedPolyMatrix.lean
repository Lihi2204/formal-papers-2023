module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2305_17541.CompressedDigraph

/-!
# Compressed Step Digraph, Polynomial Adjacency Matrix, Walk Weights, and Nilpotency

This module formalizes the compressed polynomial weighted adjacency matrix and nilpotency bounds
from Section 7 (Validation) of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain
Cardinalities"* (`arXiv:2305.17541v1`):

1. **Compressed vertices and consecutive-spine step digraph**:
   the canonical vertex subtype `CompressedVertex M` matching `compressedDigraph M`, and the
   repaired compressed step digraph `compressedStepDigraph M` restricting non-covering
   `compressedSpine M` arcs `(u, v)` to consecutive elements of `compressedSpine M`. It embeds
   into `compressedDigraph M` (`compressedDigraph_adj_of_step_adj`), inheriting acyclicity
   (`isAcyclic_compressedStepDigraph`) and edge-weight bounds
   (`compressedEdgeWeight_bounds_of_step_adj`, `compressedEdgeWeight_le_sup_of_step_adj`).
2. **Polynomial weighted adjacency matrix, walk weights, and nilpotency**:
   `compressedPolyAdjMatrix M` (on `compressedStepDigraph M`), the literal un-repaired matrix
   `rawCompressedPolyAdjMatrix M` (on `compressedDigraph M`), `walkWeight M`, exact matrix-power
   monomial sums (`compressedPolyAdjMatrix_pow_apply_eq_sum`) and coefficient counts
   (`compressedPolyAdjMatrix_pow_apply_coeff_eq_card`), and nilpotency bounds by vertex count,
   `3 * n - 1`, and `3 * multisetBitSize S - 1`
   (`compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_bitSize_sub_one_le`).

## Main declarations

- `Papers.«arxiv-2305.17541».CompressedVertex`,
  `Papers.«arxiv-2305.17541».compressedStepDigraph`,
  `Papers.«arxiv-2305.17541».compressedDigraph_adj_of_step_adj`,
  `Papers.«arxiv-2305.17541».lt_of_compressedStepDigraph_adj`,
  `Papers.«arxiv-2305.17541».isAcyclic_compressedStepDigraph`
- `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix`,
  `Papers.«arxiv-2305.17541».rawCompressedPolyAdjMatrix`,
  `Papers.«arxiv-2305.17541».walkWeight`,
  `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix_pow_apply_eq_sum`,
  `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix_pow_apply_coeff_eq_card`,
  `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix_pow_eq_zero_of_card_le`,
  `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_card_sub_one_le`,
  `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_bitSize_sub_one_le`

## Source correspondence

- `arXiv:2305.17541v1`, Section 7 (Validation), paragraphs 4–5:
  - Polynomial weighted adjacency matrix `A`, `walkWeight`, and matrix powers `A ^ k`:
    `compressedPolyAdjMatrix`, `walkWeight`, `compressedPolyAdjMatrix_pow_apply_eq_sum`,
    `compressedPolyAdjMatrix_pow_apply_coeff_eq_card`.
  - Nilpotency of `A` at `3 * n - 1` and `3 * size(S) - 1`:
    `compressedPolyAdjMatrix_pow_eq_zero_of_card_le`,
    `compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_card_sub_one_le`,
    `compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_bitSize_sub_one_le`.

## Formalization notes

- In Section 7 (paragraph 4), the compressed digraph `G` adds a weighted arc `(x, y)` "for any
  `x, y ∈ M'` where `x ⋖̸ y`", omitting both `x < y` (already enforced in `compressedDigraph` for
  acyclicity) and the condition that `x` and `y` be consecutive in `M'` (no `z ∈ M'` with
  `x < z ∧ z < y`). Without consecutivity in `M'`, `compressedDigraph M` includes shortcut arcs
  over intermediate `z ∈ M'`, causing multiple walks to represent the same maximal chain; see the
  counterexample on `TrivialUpperPoset {3, 3}` in `ValidationErrata.lean`. Here
  `compressedStepDigraph` and `compressedPolyAdjMatrix` enforce consecutivity in
  `compressedSpine M` on non-covering `M'`-arcs, while `rawCompressedPolyAdjMatrix` records the
  matrix of `compressedDigraph`.
-/

public section

open Finset Relation
open scoped Matrix Polynomial

namespace Papers.arxiv_2305_17541

/-! ### Compressed Vertices and Consecutive-Spine Step Digraph -/

section CompressedStepDigraph

/-- The reduced vertex subtype `P' = compressedSpine M ∪ (Finset.univ \ M)`, matching the vertex
type of `compressedDigraph M`. -/
@[nolint defsWithUnderscore]
abbrev CompressedVertex {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) : Type _ :=
  {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}

/-- The repaired compressed weighted DAG on `CompressedVertex M`: arcs are either covering pairs
`u.1 ⋖ v.1` or consecutive strictly increasing pairs `u.1 < v.1` in `compressedSpine M` with no
intermediate element `z ∈ compressedSpine M` strictly between `u.1` and `v.1`. -/
@[nolint defsWithUnderscore]
noncomputable def compressedStepDigraph {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    Digraph (CompressedVertex M) where
  Adj u v :=
    u.1 ⋖ v.1 ∨
      (u.1 ∈ compressedSpine M ∧ v.1 ∈ compressedSpine M ∧ u.1 < v.1 ∧
        ∀ z ∈ compressedSpine M, ¬ (u.1 < z ∧ z < v.1))

/-- Definitional unfolding of `compressedStepDigraph`. -/
lemma compressedStepDigraph_def {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    compressedStepDigraph M =
      ⟨fun u v ↦
        u.1 ⋖ v.1 ∨
          (u.1 ∈ compressedSpine M ∧ v.1 ∈ compressedSpine M ∧ u.1 < v.1 ∧
            ∀ z ∈ compressedSpine M, ¬ (u.1 < z ∧ z < v.1))⟩ := by
  rfl

/-- Adjacency characterization for `compressedStepDigraph M`. -/
@[simp, grind =]
theorem compressedStepDigraph_adj {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    (u v : CompressedVertex M) :
    (compressedStepDigraph M).Adj u v ↔
      u.1 ⋖ v.1 ∨
        (u.1 ∈ compressedSpine M ∧ v.1 ∈ compressedSpine M ∧ u.1 < v.1 ∧
          ∀ z ∈ compressedSpine M, ¬ (u.1 < z ∧ z < v.1)) := by
  rfl

/-- Every directed arc of `compressedStepDigraph M` is also a directed arc of
`compressedDigraph M`. -/
theorem compressedDigraph_adj_of_step_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u v : CompressedVertex M} (hadj : (compressedStepDigraph M).Adj u v) :
    (compressedDigraph M).Adj u v := by
  rw [compressedDigraph_adj]
  rcases (compressedStepDigraph_adj M u v).mp hadj with hcov | ⟨hu, hv, hlt, _⟩
  · rw [compressedEdgeWeight_of_covBy M hcov]
    exact Nat.one_pos
  · by_cases hcov : u.1 ⋖ v.1
    · rw [compressedEdgeWeight_of_covBy M hcov]
      exact Nat.one_pos
    · rw [compressedEdgeWeight_of_not_covBy M hu hv hlt hcov]
      exact Nat.add_pos_left Nat.one_pos _

/-- Every directed arc of `compressedStepDigraph M` strictly increases the underlying element in
`P`. -/
theorem lt_of_compressedStepDigraph_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u v : CompressedVertex M} (hadj : (compressedStepDigraph M).Adj u v) :
    u.1 < v.1 :=
  lt_of_compressedDigraph_adj (compressedDigraph_adj_of_step_adj hadj)

/-- The compressed step digraph `compressedStepDigraph M` is acyclic. -/
theorem isAcyclic_compressedStepDigraph {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    (compressedStepDigraph M).IsAcyclic := by
  have hlt : ∀ {u v : CompressedVertex M},
      TransGen (compressedStepDigraph M).Adj u v → u.1 < v.1 := by
    intro u v h
    induction h with
    | single hadj => exact lt_of_compressedStepDigraph_adj hadj
    | tail _ hadj ih => exact ih.trans (lt_of_compressedStepDigraph_adj hadj)
  exact fun v hv ↦ lt_irrefl v.1 (hlt hv)

/-- For any nonempty spine `M : Finset P`, every arc `(u, v)` of `compressedStepDigraph M` has
weight satisfying `1 ≤ compressedEdgeWeight M u.1 v.1 ≤ M.card`. -/
theorem compressedEdgeWeight_bounds_of_step_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M.Nonempty) {u v : CompressedVertex M}
    (hadj : (compressedStepDigraph M).Adj u v) :
    1 ≤ compressedEdgeWeight M u.1 v.1 ∧ compressedEdgeWeight M u.1 v.1 ≤ M.card :=
  compressedEdgeWeight_bounds_of_adj hM (compressedDigraph_adj_of_step_adj hadj)

/-- For a nonempty multiset `S` of positive integers and a spine `M : Finset P` of cardinality
`S.sup`, every arc `(u, v)` of `compressedStepDigraph M` has weight at most `S.sup`. -/
theorem compressedEdgeWeight_le_sup_of_step_adj {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x) {M : Finset P}
    (hMcard : M.card = S.sup) {u v : CompressedVertex M}
    (hadj : (compressedStepDigraph M).Adj u v) :
    compressedEdgeWeight M u.1 v.1 ≤ S.sup :=
  compressedEdgeWeight_le_sup_of_adj hS hpos hMcard (compressedDigraph_adj_of_step_adj hadj)

end CompressedStepDigraph

/-! ### Polynomial Weighted Adjacency Matrix, Walk Weights, and Nilpotency -/

section CompressedPolyAdjMatrix

/-- The polynomial weighted adjacency matrix `A` of `compressedStepDigraph M`, whose `(u, v)` entry
is `X ^ (compressedEdgeWeight M u.1 v.1)` when `(compressedStepDigraph M).Adj u v` and `0`
otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def compressedPolyAdjMatrix {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) :
    Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ) :=
  let _ := Classical.propDecidable
  fun u v ↦
    if (compressedStepDigraph M).Adj u v then
      Polynomial.monomial (compressedEdgeWeight M u.1 v.1) 1
    else 0

/-- Definitional unfolding of `compressedPolyAdjMatrix`. -/
lemma compressedPolyAdjMatrix_def {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    compressedPolyAdjMatrix M =
      (let _ := Classical.propDecidable
       fun u v ↦
         if (compressedStepDigraph M).Adj u v then
           Polynomial.monomial (compressedEdgeWeight M u.1 v.1) 1
         else 0) := by
  rfl

/-- Entry `(u, v)` of `compressedPolyAdjMatrix M` when `(compressedStepDigraph M).Adj u v`. -/
theorem compressedPolyAdjMatrix_apply_of_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u v : CompressedVertex M} (hadj : (compressedStepDigraph M).Adj u v) :
    compressedPolyAdjMatrix M u v = Polynomial.monomial (compressedEdgeWeight M u.1 v.1) 1 := by
  let _ := Classical.propDecidable
  rw [compressedPolyAdjMatrix_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hadj).elim

/-- Entry `(u, v)` of `compressedPolyAdjMatrix M` when `¬ (compressedStepDigraph M).Adj u v`. -/
theorem compressedPolyAdjMatrix_apply_of_not_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u v : CompressedVertex M} (hnadj : ¬ (compressedStepDigraph M).Adj u v) :
    compressedPolyAdjMatrix M u v = 0 := by
  let _ := Classical.propDecidable
  rw [compressedPolyAdjMatrix_def]
  exact ite_eq_right_iff.mpr fun hadj ↦ (hnadj hadj).elim

/-- The literal polynomial weighted adjacency matrix of `compressedDigraph M` (including
non-consecutive `compressedSpine M` shortcut arcs). -/
@[nolint defsWithUnderscore]
noncomputable def rawCompressedPolyAdjMatrix {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) :
    Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ) :=
  let _ := Classical.propDecidable
  fun u v ↦
    if (compressedDigraph M).Adj u v then
      Polynomial.monomial (compressedEdgeWeight M u.1 v.1) 1
    else 0

/-- Definitional unfolding of `rawCompressedPolyAdjMatrix`. -/
lemma rawCompressedPolyAdjMatrix_def {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    rawCompressedPolyAdjMatrix M =
      (let _ := Classical.propDecidable
       fun u v ↦
         if (compressedDigraph M).Adj u v then
           Polynomial.monomial (compressedEdgeWeight M u.1 v.1) 1
         else 0) := by
  rfl

/-- Entry `(u, v)` of `rawCompressedPolyAdjMatrix M` when `(compressedDigraph M).Adj u v`. -/
theorem rawCompressedPolyAdjMatrix_apply_of_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u v : CompressedVertex M} (hadj : (compressedDigraph M).Adj u v) :
    rawCompressedPolyAdjMatrix M u v =
      Polynomial.monomial (compressedEdgeWeight M u.1 v.1) 1 := by
  let _ := Classical.propDecidable
  rw [rawCompressedPolyAdjMatrix_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hadj).elim

/-- Entry `(u, v)` of `rawCompressedPolyAdjMatrix M` when `¬ (compressedDigraph M).Adj u v`. -/
theorem rawCompressedPolyAdjMatrix_apply_of_not_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u v : CompressedVertex M} (hnadj : ¬ (compressedDigraph M).Adj u v) :
    rawCompressedPolyAdjMatrix M u v = 0 := by
  let _ := Classical.propDecidable
  rw [rawCompressedPolyAdjMatrix_def]
  exact ite_eq_right_iff.mpr fun hadj ↦ (hnadj hadj).elim

/-- Total edge weight of a directed walk `p` in `compressedStepDigraph M`. -/
@[nolint defsWithUnderscore]
noncomputable def walkWeight {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    {u v : CompressedVertex M} →
      TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (t := w) (x := z) p _ => walkWeight M p + compressedEdgeWeight M w.1 z.1

@[simp]
theorem walkWeight_nil {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    (u : CompressedVertex M) :
    walkWeight M (TauCeti.ArrowWalk.nil u) = 0 := by
  simp [walkWeight]

@[simp]
theorem walkWeight_cons {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    {u w z : CompressedVertex M}
    (p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u w)
    (e : (compressedStepDigraph M).AdjHom w z) :
    walkWeight M (TauCeti.ArrowWalk.cons p e) =
      walkWeight M p + compressedEdgeWeight M w.1 z.1 := by
  simp [walkWeight]

/-- Every directed walk in `compressedStepDigraph M` has length at most its total weight. -/
theorem walk_length_le_walkWeight {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    {u v : CompressedVertex M} (p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v) :
    p.length ≤ walkWeight M p := by
  induction p with
  | nil => simp
  | @cons w z q e ih =>
    have hw1 : 1 ≤ compressedEdgeWeight M w.1 z.1 :=
      compressedDigraph_adj_of_step_adj e.down
    rw [walkWeight_cons]
    exact (Nat.add_le_add_right ih 1).trans (Nat.add_le_add_left hw1 _)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma sum_finsetWalkLength_succ {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) (k : ℕ) (u v : CompressedVertex M) :
    (∑ p ∈ (compressedStepDigraph M).finsetWalkLength (k + 1) u v,
      Polynomial.monomial (walkWeight M p) 1) =
      ∑ w : CompressedVertex M,
        (∑ p ∈ (compressedStepDigraph M).finsetWalkLength k u w,
          Polynomial.monomial (walkWeight M p) 1) * compressedPolyAdjMatrix M w v := by
  classical
  rw [Digraph.finsetWalkLength_succ]
  rw [@Finset.sum_biUnion _ _ _ _ _
    (fun a b ↦ @Quiver.Path.instDecidableEq (CompressedVertex M)
      { Hom := (compressedStepDigraph M).AdjHom }
      (fun x y ↦ Classical.propDecidable (x = y))
      (fun _ _ x y ↦ Classical.propDecidable (x = y)) u v a b)]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwv : (compressedStepDigraph M).Adj w v
    · rw [compressedPolyAdjMatrix_apply_of_adj hwv]
      split_ifs
      rw [Finset.sum_mul, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change Polynomial.monomial (walkWeight M (TauCeti.ArrowWalk.cons p ⟨hwv⟩)) 1 =
        Polynomial.monomial (walkWeight M p) 1 *
          Polynomial.monomial (compressedEdgeWeight M w.1 v.1) 1
      rw [walkWeight_cons, Polynomial.monomial_mul_monomial, mul_one]
    · rw [compressedPolyAdjMatrix_apply_of_not_adj hwv]
      split_ifs
      rw [Finset.sum_empty, mul_zero]
  · intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    split_ifs at hp₁ with hw₁
    · split_ifs at hp₂ with hw₂
      · simp only [Finset.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨q₁, _, hq₁⟩
        rcases hp₂ with ⟨q₂, _, hq₂⟩
        have htl :=
          congrArg (@Quiver.Path.toList _ ⟨(compressedStepDigraph M).AdjHom⟩ u v)
            (hq₁.trans hq₂.symm)
        change w₁ :: @Quiver.Path.toList _ ⟨(compressedStepDigraph M).AdjHom⟩ u w₁ q₁ =
          w₂ :: @Quiver.Path.toList _ ⟨(compressedStepDigraph M).AdjHom⟩ u w₂ q₂ at htl
        exact hne (List.cons_eq_cons.mp htl).1
      · exact (Finset.notMem_empty p hp₂).elim
    · exact (Finset.notMem_empty p hp₁).elim

/-- Entry `(u, v)` of `(compressedPolyAdjMatrix M) ^ k` equals the sum of monomials
`X ^ (walkWeight M p)` over all length-`k` directed walks `p` from `u` to `v` in
`compressedStepDigraph M`. -/
theorem compressedPolyAdjMatrix_pow_apply_eq_sum {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] (M : Finset P) (k : ℕ) (u v : CompressedVertex M) :
    ((compressedPolyAdjMatrix M ^ k) u v) =
      ∑ p ∈ (compressedStepDigraph M).finsetWalkLength k u v,
        Polynomial.monomial (walkWeight M p) 1 := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      rw [Matrix.one_apply_eq, (compressedStepDigraph M).finsetWalkLength_zero_self]
      simp
    · rw [Matrix.one_apply_ne huv, Digraph.finsetWalkLength_zero_of_ne _ huv]
      simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, sum_finsetWalkLength_succ]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih u w]

/-- The coefficient of `X ^ l` in entry `(u, v)` of `(compressedPolyAdjMatrix M) ^ k` equals the
number of length-`k` directed walks `p` from `u` to `v` in `compressedStepDigraph M` with
`walkWeight M p = l`. -/
theorem compressedPolyAdjMatrix_pow_apply_coeff_eq_card {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] (M : Finset P) (k l : ℕ) (u v : CompressedVertex M) :
    (((compressedPolyAdjMatrix M ^ k) u v).coeff l) =
      Fintype.card
        {p : {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // p.length = k} //
          walkWeight M p.1 = l} := by
  classical
  rw [compressedPolyAdjMatrix_pow_apply_eq_sum, coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [← Finset.card_filter, ← Fintype.card_coe]
  let e :
      {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v //
        p ∈ (compressedStepDigraph M).finsetWalkLength k u v} ≃
      {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // p.length = k} :=
    Equiv.subtypeEquivRight fun _ ↦ Digraph.mem_finsetWalkLength_iff
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p ↦ ⟨e ⟨p.1, (Finset.mem_filter.mp p.2).1⟩, (Finset.mem_filter.mp p.2).2⟩
      invFun := fun p ↦ ⟨(e.symm p.1).1, Finset.mem_filter.mpr ⟨(e.symm p.1).2, p.2⟩⟩
      left_inv := fun p ↦ by ext; rfl
      right_inv := fun p ↦ by ext; rfl }

/-- Whenever `l < k`, the `X ^ l` coefficient of every entry of `(compressedPolyAdjMatrix M) ^ k`
is zero. -/
theorem compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_lt {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] (M : Finset P) {k l : ℕ} (hlk : l < k)
    (u v : CompressedVertex M) :
    (((compressedPolyAdjMatrix M ^ k) u v).coeff l) = 0 := by
  rw [compressedPolyAdjMatrix_pow_apply_coeff_eq_card]
  simp only [Fintype.card_eq_zero_iff, isEmpty_subtype]
  rintro ⟨p, hp⟩ hwp
  have hle := walk_length_le_walkWeight M p
  dsimp only at hwp
  omega

/-- General nilpotency: `(compressedPolyAdjMatrix M) ^ k = 0` whenever
`Fintype.card (CompressedVertex M) ≤ k`. -/
theorem compressedPolyAdjMatrix_pow_eq_zero_of_card_le {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] (M : Finset P) {k : ℕ}
    (hk : Fintype.card (CompressedVertex M) ≤ k) :
    compressedPolyAdjMatrix M ^ k = 0 := by
  ext u v
  rw [Matrix.zero_apply, compressedPolyAdjMatrix_pow_apply_eq_sum]
  suffices (compressedStepDigraph M).finsetWalkLength k u v = ∅ by simp [this]
  ext p
  simp only [Digraph.mem_finsetWalkLength_iff, Finset.notMem_empty, iff_false]
  intro hp
  have hnodup : p.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p).mp ((isAcyclic_compressedStepDigraph M).isPath_arrowWalk p)
  have hlen : p.vertices.length = k + 1 :=
    (@Quiver.Path.vertices_length _ ⟨(compressedStepDigraph M).AdjHom⟩ u v p).trans
      (congrArg (· + 1) hp)
  have hle : p.vertices.length ≤ Fintype.card (CompressedVertex M) := hnodup.length_le_card
  omega

/-- Nilpotency bound in terms of `n = (maxChainCardMultiset P).card`: under the vertex bound
`Fintype.card P ≤ S.sup + S.card - 1`, `(compressedPolyAdjMatrix M) ^ k = 0` whenever
`3 * (maxChainCardMultiset P).card - 1 ≤ k`. -/
theorem compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_card_sub_one_le {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) (hPS : maxChainCardMultiset P = S)
    (hPcard : Fintype.card P ≤ S.sup + S.card - 1) {M : Finset P} (hM : M ∈ maximalChains P)
    (hMcard : M.card = S.sup) {k : ℕ} (hk : 3 * (maxChainCardMultiset P).card - 1 ≤ k) :
    compressedPolyAdjMatrix M ^ k = 0 := by
  refine compressedPolyAdjMatrix_pow_eq_zero_of_card_le M ?_
  rw [Fintype.card_coe]
  exact (card_compressedSpine_union_compl_le hS hpos hPS hPcard hM hMcard).trans hk

/-- Polynomial-time bit-size nilpotency bound: under the vertex bound
`Fintype.card P ≤ S.sup + S.card - 1`, `(compressedPolyAdjMatrix M) ^ k = 0` whenever
`3 * multisetBitSize S - 1 ≤ k`. -/
theorem compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_bitSize_sub_one_le {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] {S : Multiset ℕ} (hS : S ≠ 0)
    (hpos : ∀ x ∈ S, 0 < x) (hPS : maxChainCardMultiset P = S)
    (hPcard : Fintype.card P ≤ S.sup + S.card - 1) {M : Finset P} (hM : M ∈ maximalChains P)
    (hMcard : M.card = S.sup) {k : ℕ} (hk : 3 * multisetBitSize S - 1 ≤ k) :
    compressedPolyAdjMatrix M ^ k = 0 := by
  refine compressedPolyAdjMatrix_pow_eq_zero_of_card_le M ?_
  rw [Fintype.card_coe]
  exact
    (card_compressedSpine_union_compl_le_three_mul_bitSize hS hpos hPS hPcard hM hMcard).trans hk

end CompressedPolyAdjMatrix

end Papers.arxiv_2305_17541
