module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.CutReduction
public import Papers.arxiv_2302_01227.ReducedFormulation
public import Papers.arxiv_2302_01227.DirectedCounterexample
public import TauCeti.Combinatorics.Network.VertexSplitting

import Mathlib.Tactic.FinCases

/-!
# Vertex-Splitting Preprocessing Network $\hat{G}$ and Set $Q$ (Section 6.1)

Formalizes the vertex-splitting construction $\hat{G}$ and preprocessing vertex set $Q$ of
`arXiv:2302.01227v1` (Section 6.1, `Networks.tex`, line 574), using
`TauCeti.SplitHom` on the simple underlying undirected quiver `SimpleUndirHom Q`:

1. **Vertex-splitting characterization of $Q$ (`splitUndirCap`, `splitNonCycleVerts`)**:
   Assigning unit capacity `1` to both each split arrow `(v, false) → (v, true)` and each simple
   undirected original arrow `(x, true) → (y, false)` in `SplitHom (SimpleUndirHom Q)` ensures
   that for every `u ≠ k`:
   `maxFlowVal (splitUndirCap Q) (u, true) (k, false) ≤ 1 ↔ ¬ HasTwoVertexDisjointUndirPaths Q u k`,
   and on connected undirected graphs (`Nonempty (ArrowWalk (SimpleUndirHom Q) u k)`),
   `maxFlowVal (splitUndirCap Q) (u, true) (k, false) = 1 ↔ ¬ HasTwoVertexDisjointUndirPaths Q u k`
   (`maxFlowVal_splitUndirCap_eq_one_iff_of_connected`). Thus adjacent leaves and bridge endpoints
   have split max-flow `1` and belong to `splitNonCycleVerts Q k = nonCycleVerts Q k`, while
   2-connected cycle neighbors have split max-flow `≥ 2` and lie outside $Q$.
   Combining this equivalence with Theorem 2 (`CutReduction.lean`) and `ReducedFormulation.lean`
   yields `allPairsVitality_deleteVertsCap_insert_le_of_mem_splitNonCycleVerts`,
   `splitNonCycleVerts_eq_nonCycleVerts`, and
   `exists_vimaxMILP_splitNonCycleVerts_eq_vimaxCardValue`.
2. **Literal discrepancies and boundary witnesses in `Networks.tex:574` (`README.md` §2)**:
   - *Directed vs. undirected splitting (`exists_directedSplit_mem_strict_vitality_increase`)*:
     on `DirCounterHom`, both `splitDirCap` (original capacity `2`) and `splitDirUnitCap`
     (original capacity `1`) give `(3, true)`–`(2, false)` max-flow `1`, falsely placing `3` into
     the directed set $Q$, whereas deleting `3` strictly increases `allPairsVitality` of `2` from
     `1` to `3`.
   - *Asymmetry of $\hat{G}$ (`exists_splitNetwork_asymmetric_flow`)*: even on a connected
     symmetric 3-vertex undirected triangle (`Fin 3`), `SplitHom (SimpleUndirHom Q)` has
     asymmetric `(0, true)`–`(1, false)` vs. `(1, false)`–`(0, true)` max-flow values (`2 ≠ 1`),
     so $\hat{G}$ is directed and cannot directly serve as an undirected input to Gomory–Hu tree
     algorithms.
   - *Disconnected-graph boundary (`exists_disconnected_splitFlow_zero`)*: under the paper's
     standing connectedness assumption (§1/§3.1), `= 1` and `≤ 1` coincide; if connectedness is
     relaxed, an isolated vertex `u ≠ k` has split max-flow `0 ≠ 1`, so `≤ 1` is required.
3. **Concrete non-vacuity checks**: `leaf_zero_mem_splitNonCycleVerts`,
   `barbell_two_mem_splitNonCycleVerts`, and `triangle_zero_notMem_splitNonCycleVerts` verify that
   adjacent leaves and bridge endpoints lie in `splitNonCycleVerts` (`nonCycleVerts`) while
   3-cycle neighbors do not.

## Main declarations

- **Undirected vertex-splitting network**: `splitUndirCap`, `splitUndirCap_def`,
  `splitUndirCap_apply`, `splitUndirCap_original`, `splitUndirCap_split`, `splitUndirCap_nonneg`,
  `splitNonCycleVerts`, `splitNonCycleVerts_def`, `mem_splitNonCycleVerts`,
  `maxFlowVal_splitUndirCap_le_one_iff`, `one_le_maxFlowVal_splitUndirCap_of_reachable`,
  `maxFlowVal_splitUndirCap_eq_one_iff_of_connected`, `splitNonCycleVerts_eq_filter`,
  `splitNonCycleVerts_eq_nonCycleVerts`,
  `allPairsVitality_deleteVertsCap_insert_le_of_mem_splitNonCycleVerts`,
  `exists_vimaxMILP_splitNonCycleVerts_eq_vimaxCardValue`.
- **Directed split capacities & line-574 witnesses**: `splitDirCap`, `splitDirUnitCap`,
  `maxFlowVal_splitDirCap_dirCounterHom`, `maxFlowVal_splitDirUnitCap_dirCounterHom`,
  `exists_directedSplit_mem_strict_vitality_increase`, `exists_splitNetwork_asymmetric_flow`,
  `exists_disconnected_splitFlow_zero`.
- **Non-vacuity checks**: `leaf_zero_mem_splitNonCycleVerts`,
  `barbell_two_mem_splitNonCycleVerts`, `triangle_zero_notMem_splitNonCycleVerts`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 6.1,
  lines 574–590): `splitUndirCap`, `splitNonCycleVerts`, `maxFlowVal_splitUndirCap_le_one_iff`,
  `maxFlowVal_splitUndirCap_eq_one_iff_of_connected`, `splitNonCycleVerts_eq_filter`,
  `splitNonCycleVerts_eq_nonCycleVerts`,
  `allPairsVitality_deleteVertsCap_insert_le_of_mem_splitNonCycleVerts`,
  `exists_vimaxMILP_splitNonCycleVerts_eq_vimaxCardValue`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset
open scoped Papers.arxiv_2302_01227

universe u v w

/-! ### 1. Vertex-Splitting Network $\hat{G}$ on `SimpleUndirHom Q` and Set $Q$ -/

section UndirSplitNetwork

/-- Unit-capacity split-network assignment on `SplitHom (SimpleUndirHom Q)`: each split arrow
`(v, false) → (v, true)` has capacity `1`, and each simple undirected original arrow
`(x, true) → (y, false)` has capacity `1`. -/
def splitUndirCap {V : Type u} (Q : V → V → Type v) :
    Assignment (SplitHom (SimpleUndirHom Q)) ℤ :=
  SplitHom.assignment (fun _ _ _ ↦ 1) (fun _ ↦ 1)

theorem splitUndirCap_def {V : Type u} (Q : V → V → Type v) :
    splitUndirCap Q = SplitHom.assignment (fun _ _ _ ↦ 1) (fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem splitUndirCap_apply {V : Type u} {Q : V → V → Type v} {x y : V × Bool}
    (e : SplitHom (SimpleUndirHom Q) x y) :
    splitUndirCap Q e = 1 := by
  rcases x with ⟨u, _ | _⟩ <;> rcases y with ⟨w, _ | _⟩
  · exact e.elim
  · obtain rfl : u = w := e.2
    rw [SplitHom.eq_split e, splitUndirCap_def, SplitHom.assignment_split]
  · obtain ⟨e', rfl⟩ := SplitHom.exists_original e
    rw [splitUndirCap_def, SplitHom.assignment_original]
  · exact e.elim

@[grind =]
theorem splitUndirCap_original {V : Type u} {Q : V → V → Type v} {x y : V}
    (e : SimpleUndirHom Q x y) :
    splitUndirCap Q (SplitHom.original e) = 1 := by
  rw [splitUndirCap_def, SplitHom.assignment_original]

@[grind =]
theorem splitUndirCap_split {V : Type u} {Q : V → V → Type v} (v : V) :
    splitUndirCap Q (SplitHom.split v) = 1 := by
  rw [splitUndirCap_def, SplitHom.assignment_split]

theorem splitUndirCap_nonneg {V : Type u} (Q : V → V → Type v) :
    0 ≤ splitUndirCap Q := by
  intro x y e
  rw [splitUndirCap_apply]
  exact zero_le_one

/-- Preprocessing vertex set $Q \subseteq V \setminus \{k\}$ defined via the vertex-splitting
network `SplitHom (SimpleUndirHom Q)` (`arXiv:2302.01227v1`, Section 6.1, `Networks.tex:574`):
vertices `u ≠ k` whose `(u, true)`–`(k, false)` max-flow under `splitUndirCap Q` is at most `1`. -/
noncomputable def splitNonCycleVerts {V : Type u} (Q : V → V → Type v)
    [Fintype V] [DecidableEq V] (k : V) : Finset V :=
  (univ.erase k).filter fun u ↦ maxFlowVal (splitUndirCap Q) (u, true) (k, false) ≤ 1

theorem splitNonCycleVerts_def {V : Type u} (Q : V → V → Type v)
    [Fintype V] [DecidableEq V] (k : V) :
    splitNonCycleVerts Q k =
      (univ.erase k).filter fun u ↦ maxFlowVal (splitUndirCap Q) (u, true) (k, false) ≤ 1 := by
  rfl

@[simp, grind =]
theorem mem_splitNonCycleVerts {V : Type u} {Q : V → V → Type v}
    [Fintype V] [DecidableEq V] {k u : V} :
    u ∈ splitNonCycleVerts Q k ↔
      u ≠ k ∧ maxFlowVal (splitUndirCap Q) (u, true) (k, false) ≤ 1 := by
  simp [splitNonCycleVerts_def]

private lemma exists_splitLiftExit_of_isPath {V : Type u} {Q : V → V → Type v} {u k : V}
    (huk : u ≠ k) (p : ArrowWalk (SimpleUndirHom Q) u k) (hp : p.IsPath) :
    ∃ w : ArrowWalk (SplitHom (SimpleUndirHom Q)) (u, true) (k, false),
      w.IsPath ∧
      (∀ {x y : V} (e : SimpleUndirHom Q x y),
        ⟨(x, true), (y, false), SplitHom.original e⟩ ∈ w.arrows ↔ ⟨x, y, e⟩ ∈ p.arrows) ∧
      (∀ v : V, ⟨(v, false), (v, true), SplitHom.split v⟩ ∈ w.arrows →
        v ∈ p.vertices ∧ v ≠ u ∧ v ≠ k) := by
  cases p with
  | nil => exact False.elim (huk rfl)
  | @cons y _ q e =>
    refine ⟨ArrowWalk.splitLiftExit false q e, ArrowWalk.IsPath.splitLiftExit false hp, ?_, ?_⟩
    · intro x y' e'
      rw [ArrowWalk.original_mem_arrows_of_exit, ArrowWalk.splitProj_splitLiftExit]
    · intro v hv
      rw [ArrowWalk.split_mem_arrows_of_exit_false, ArrowWalk.splitProj_splitLiftExit] at hv
      have hHead : ArrowWalk.vertices (Q := SimpleUndirHom Q) q =
          u :: (ArrowWalk.vertices (Q := SimpleUndirHom Q) q).tail :=
        List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨SimpleUndirHom Q⟩ _ _ q)
      have hTailDrop :
          (ArrowWalk.vertices (Q := SimpleUndirHom Q) (ArrowWalk.cons q e)).tail.dropLast =
            (ArrowWalk.vertices (Q := SimpleUndirHom Q) q).tail := by
        have hCons : ArrowWalk.vertices (Q := SimpleUndirHom Q) (ArrowWalk.cons q e) =
            ArrowWalk.vertices (Q := SimpleUndirHom Q) q ++ [k] := by
          rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        rw [hCons]
        conv_lhs => rw [hHead]
        rw [List.cons_append, List.tail_cons, List.dropLast_concat]
      change v ∈ (ArrowWalk.vertices (Q := SimpleUndirHom Q) (ArrowWalk.cons q e)).tail.dropLast
        at hv
      rw [hTailDrop] at hv
      have hvq : v ∈ ArrowWalk.vertices (Q := SimpleUndirHom Q) q := List.mem_of_mem_tail hv
      have hvp : v ∈ ArrowWalk.vertices (Q := SimpleUndirHom Q) (ArrowWalk.cons q e) := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ hvq
      have hvu : v ≠ u := by
        have hNodup := hp.of_cons
        rw [ArrowWalk.isPath_def, hHead, List.nodup_cons] at hNodup
        intro hEq
        exact hNodup.1 (hEq ▸ hv)
      have hvk : v ≠ k := by
        intro hEq
        exact hp.target_notMem_vertices_of_cons (hEq ▸ hvq)
      exact ⟨hvp, hvu, hvk⟩

/-- If `u ≠ k` have two distinct internally vertex-disjoint paths in `SimpleUndirHom Q`, their
exited lifts into `SplitHom (SimpleUndirHom Q)` are arc-disjoint and support a flow of value `2`.
-/
theorem two_le_maxFlowVal_splitUndirCap_of_hasTwo {V : Type u} {Q : V → V → Type v}
    [Fintype V] [DecidableEq V] {u k : V} (hTwo : HasTwoVertexDisjointUndirPaths Q u k) :
    (2 : ℤ) ≤ maxFlowVal (splitUndirCap Q) (u, true) (k, false) := by
  rw [hasTwoVertexDisjointUndirPaths_iff] at hTwo
  obtain ⟨P, hPath, hDisj, hNe⟩ := hTwo
  have huk : u ≠ k := by
    rintro rfl
    have hEqZero : ∀ p : ArrowWalk (SimpleUndirHom Q) u u, p.IsPath → p = ArrowWalk.nil u := by
      intro p hp
      cases p with
      | nil => rfl
      | cons q _ => exact False.elim (hp.target_notMem_vertices_of_cons
          (@Quiver.Path.start_mem_vertices V ⟨SimpleUndirHom Q⟩ _ _ q))
    exact hNe ((hEqZero (P 0) (hPath 0)).trans (hEqZero (P 1) (hPath 1)).symm)
  obtain ⟨w₀, hw₀Path, hw₀Orig, hw₀Split⟩ := exists_splitLiftExit_of_isPath huk (P 0) (hPath 0)
  obtain ⟨w₁, hw₁Path, hw₁Orig, hw₁Split⟩ := exists_splitLiftExit_of_isPath huk (P 1) (hPath 1)
  have hwDisj : w₀.arrows.Disjoint w₁.arrows := by
    rintro ⟨⟨x, bx⟩, ⟨y, by_⟩, e⟩ ha₀ ha₁
    rcases bx with _ | _ <;> rcases by_ with _ | _
    · exact e.elim
    · obtain rfl : x = y := e.2
      rw [SplitHom.eq_split e] at ha₀ ha₁
      obtain ⟨hx0, hxu, hxk⟩ := hw₀Split x ha₀
      obtain ⟨hx1, _, _⟩ := hw₁Split x ha₁
      exact (ArrowWalk.internallyDisjoint_def.mp hDisj x hx0 hx1).elim hxu hxk
    · obtain ⟨e', rfl⟩ := SplitHom.exists_original e
      have hp₀ := (hw₀Orig e').mp ha₀
      have hp₁ := (hw₁Orig e').mp ha₁
      have hxNotK : x ≠ k := (hPath 0).fst_ne_of_mem_arrows hp₀
      have hxEqU : x = u := by
        by_contra hxu
        exact (ArrowWalk.internallyDisjoint_def.mp hDisj x
          (ArrowWalk.source_mem_vertices_of_mem_arrows (P 0) hp₀)
          (ArrowWalk.source_mem_vertices_of_mem_arrows (P 1) hp₁)).elim hxu hxNotK
      have hyNotU : y ≠ u := hxEqU ▸ e'.ne.symm
      have hyEqK : y = k := by
        by_contra hyk
        have hyMem (r : Fin 2) (h : ⟨x, y, e'⟩ ∈ (P r).arrows) : y ∈ (P r).vertices := by
          rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
        exact (ArrowWalk.internallyDisjoint_def.mp hDisj y (hyMem 0 hp₀) (hyMem 1 hp₁)).elim
          hyNotU hyk
      subst hxEqU hyEqK
      exact hNe (((hPath 0).eq_cons_of_mem_arrows hp₀).trans
        ((hPath 1).eq_cons_of_mem_arrows hp₁).symm)
    · exact e.elim
  let g : Assignment (SplitHom (SimpleUndirHom Q)) ℤ :=
    walkAssignment w₀ 1 + walkAssignment w₁ 1
  have hne : ((u, true) : V × Bool) ≠ (k, false) := fun h ↦ huk (congrArg Prod.fst h)
  let f : Flow (splitUndirCap Q) (u, true) (k, false) :=
    { toFun := g
      mem_Icc := ⟨add_nonneg (walkAssignment_nonneg w₀ zero_le_one)
          (walkAssignment_nonneg w₁ zero_le_one), by
        intro x y e
        dsimp only [g, Pi.add_apply]
        rw [splitUndirCap_apply]
        by_cases h0 : (⟨x, y, e⟩ : Σ a b, SplitHom (SimpleUndirHom Q) a b) ∈ w₀.arrows
        · have h1 : (⟨x, y, e⟩ : Σ a b, SplitHom (SimpleUndirHom Q) a b) ∉ w₁.arrows :=
            fun hMem ↦ hwDisj h0 hMem
          rw [walkAssignment_eq_zero_of_notMem w₁ 1 h1, add_zero]
          exact walkAssignment_le hw₀Path.nodup_arrows zero_le_one e
        · rw [walkAssignment_eq_zero_of_notMem w₀ 1 h0, zero_add]
          exact walkAssignment_le hw₁Path.nodup_arrows zero_le_one e⟩
      conserve := fun v hvu hvk ↦ by
        dsimp only [g]
        rw [excessAt_add, excessAt_walkAssignment, excessAt_walkAssignment]
        simp [hvu, hvk]
      excessAt_sink_nonneg := by
        dsimp only [g]
        rw [excessAt_add, excessAt_walkAssignment, excessAt_walkAssignment]
        have hkNeU : (k, false) ≠ (u, true) := hne.symm
        simp [hkNeU] }
  have hfVal : f.val = 2 := by
    rw [BoundedFlow.val_def]
    dsimp only [f, g]
    rw [excessAt_add, excessAt_walkAssignment, excessAt_walkAssignment]
    have hkNeU : (k, false) ≠ (u, true) := hne.symm
    simp [hkNeU]
  exact hfVal ▸ le_maxFlowVal_of_flow (splitUndirCap_nonneg Q) f

/-- **Vertex-splitting characterization of 2-vertex-connectivity (`Networks.tex:574`)**: for any
`u ≠ k`, the `(u, true)`–`(k, false)` max-flow in `SplitHom (SimpleUndirHom Q)` under
`splitUndirCap Q` is at most `1` if and only if there do not exist two distinct internally
vertex-disjoint undirected `u`–`k` paths. -/
theorem maxFlowVal_splitUndirCap_le_one_iff {V : Type u} {Q : V → V → Type v}
    [Fintype V] [DecidableEq V] {u k : V} (huk : u ≠ k) :
    maxFlowVal (splitUndirCap Q) (u, true) (k, false) ≤ 1 ↔
      ¬ HasTwoVertexDisjointUndirPaths Q u k := by
  constructor
  · intro hFlow hTwo
    have hGe := two_le_maxFlowVal_splitUndirCap_of_hasTwo hTwo
    omega
  · intro hNoPaths
    rcases isEmpty_or_nonempty (SimpleUndirHom Q u k) with hEmpty | hNonempty
    · rw [hasTwoVertexDisjointUndirPaths_iff_pairwise_of_isEmpty huk hEmpty,
        ← TauCeti.forall_reachableAvoiding_iff_exists_paths
          (Q := SimpleUndirHom Q) (s := u) (t := k) 2] at hNoPaths
      push Not at hNoPaths
      obtain ⟨X, huX, hkX, hCard, hNotReach⟩ := hNoPaths
      have hMix : IsMixedSeparator X (∅ : Finset (Σ v w, SimpleUndirHom Q v w)) u k :=
        isMixedSeparator_empty_iff.mpr ⟨huX, hkX, hNotReach⟩
      obtain ⟨S, huS, hkS, hArrowLe⟩ :=
        hMix.exists_arrowSum_le (cap := fun _ _ _ ↦ (1 : ℤ)) (c := fun _ ↦ (1 : ℤ))
          (fun a ha ↦ absurd ha (notMem_empty a)) (fun _ _ ↦ zero_le_one)
      simp only [sum_empty, add_zero] at hArrowLe
      simp only [sum_const, nsmul_eq_mul, mul_one] at hArrowLe
      rw [← splitUndirCap_def] at hArrowLe
      exact (maxFlowVal_le_arrowSum (splitUndirCap_nonneg Q) huS hkS).trans
        (hArrowLe.trans (by omega))
    · obtain ⟨e₀⟩ := hNonempty
      rw [hasTwoVertexDisjointUndirPaths_iff_reachableWithout e₀] at hNoPaths
      have hMix : IsMixedSeparator (∅ : Finset V) {⟨u, k, e₀⟩} u k := by
        refine isMixedSeparator_iff.mpr ⟨notMem_empty u, notMem_empty k, fun p ↦ Or.inr ?_⟩
        by_contra hNotMem
        simp only [mem_singleton, not_exists, not_and] at hNotMem
        obtain ⟨p', hp', hSub⟩ := p.exists_isPath_arrows_subset
        apply hNoPaths
        refine reachableWithout_def.mpr ⟨p', fun a ha hBr ↦ ?_⟩
        rw [mem_bridgeArrows] at hBr
        rcases hBr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain rfl : a.2.2 = e₀ := Subsingleton.elim _ _
          exact hNotMem a (hSub ha) rfl
        · exact hp'.fst_ne_of_mem_arrows ha rfl
      obtain ⟨S, huS, hkS, hArrowLe⟩ :=
        hMix.exists_arrowSum_le (cap := fun _ _ _ ↦ (1 : ℤ)) (c := fun _ ↦ (1 : ℤ))
          (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      simp only [sum_empty, sum_singleton, zero_add] at hArrowLe
      rw [← splitUndirCap_def] at hArrowLe
      exact (maxFlowVal_le_arrowSum (splitUndirCap_nonneg Q) huS hkS).trans hArrowLe

/-- On any graph where `k` is undirected-reachable from `u ≠ k`, the split `(u, true)`–`(k, false)`
max-flow is at least `1`. -/
theorem one_le_maxFlowVal_splitUndirCap_of_reachable {V : Type u} {Q : V → V → Type v}
    [Fintype V] [DecidableEq V] {u k : V} (huk : u ≠ k)
    (hReach : Nonempty (ArrowWalk (SimpleUndirHom Q) u k)) :
    (1 : ℤ) ≤ maxFlowVal (splitUndirCap Q) (u, true) (k, false) := by
  obtain ⟨p⟩ := hReach
  cases p with
  | nil => exact False.elim (huk rfl)
  | cons q e =>
    have hne : ((u, true) : V × Bool) ≠ (k, false) := fun h ↦ huk (congrArg Prod.fst h)
    refine le_maxFlowVal_of_arrowWalk (splitUndirCap_nonneg Q) hne
      (ArrowWalk.splitLiftExit false q e) fun a _ ↦ ?_
    rw [splitUndirCap_apply]

/-- **Connected undirected equivalence (`Networks.tex:574`)**: whenever `k` is reachable from
`u ≠ k` in `SimpleUndirHom Q` (in particular, under the paper's §1/§3.1 standing connectedness
assumption), literal equality `maxFlowVal (splitUndirCap Q) (u, true) (k, false) = 1` holds if
and only if `¬ HasTwoVertexDisjointUndirPaths Q u k`. -/
theorem maxFlowVal_splitUndirCap_eq_one_iff_of_connected {V : Type u} {Q : V → V → Type v}
    [Fintype V] [DecidableEq V] {u k : V} (huk : u ≠ k)
    (hReach : Nonempty (ArrowWalk (SimpleUndirHom Q) u k)) :
    maxFlowVal (splitUndirCap Q) (u, true) (k, false) = 1 ↔
      ¬ HasTwoVertexDisjointUndirPaths Q u k := by
  have hGe := one_le_maxFlowVal_splitUndirCap_of_reachable huk hReach
  have hIff := maxFlowVal_splitUndirCap_le_one_iff (Q := Q) huk
  exact ⟨fun h ↦ hIff.mp h.le, fun h ↦ le_antisymm (hIff.mpr h) hGe⟩

/-- The vertex-splitting preprocessing set `splitNonCycleVerts Q k` coincides with the set of
vertices `i ≠ k` lacking two distinct internally vertex-disjoint paths to `k` in
`SimpleUndirHom Q`. -/
theorem splitNonCycleVerts_eq_filter {V : Type u} (Q : V → V → Type v)
    [Fintype V] [DecidableEq V] (k : V)
    [DecidablePred fun i ↦ ¬ HasTwoVertexDisjointUndirPaths Q i k] :
    splitNonCycleVerts Q k =
      (univ.erase k).filter fun i ↦ ¬ HasTwoVertexDisjointUndirPaths Q i k := by
  ext i
  simp only [mem_splitNonCycleVerts, mem_filter, mem_erase, mem_univ, and_true]
  exact and_congr_right fun hik ↦ maxFlowVal_splitUndirCap_le_one_iff hik

/-- Combining `maxFlowVal_splitUndirCap_le_one_iff` with Theorem 2
(`allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths`): inserting any vertex
`i ∈ splitNonCycleVerts Q k` into a removal set `S` never increases `allPairsVitality` on `k`. -/
theorem allPairsVitality_deleteVertsCap_insert_le_of_mem_splitNonCycleVerts
    {V : Type u} {Q : V → V → Type v} {K : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {i k : V}
    (hi : i ∈ splitNonCycleVerts Q k) (S : Set V) :
    allPairsVitality (deleteVertsCap cap (insert i S)) k ≤
      allPairsVitality (deleteVertsCap cap S) k := by
  obtain ⟨hik, hFlow⟩ := mem_splitNonCycleVerts.mp hi
  exact allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths hcap
    ((maxFlowVal_splitUndirCap_le_one_iff hik).mp hFlow) S

/-- The vertex-splitting preprocessing set `splitNonCycleVerts Q k` coincides with
`nonCycleVerts Q k` from `ReducedFormulation.lean`. -/
theorem splitNonCycleVerts_eq_nonCycleVerts {V : Type u} (Q : V → V → Type v)
    [Fintype V] [DecidableEq V] (k : V) :
    splitNonCycleVerts Q k = nonCycleVerts Q k := by
  ext i
  simp only [mem_splitNonCycleVerts, mem_nonCycleVerts]
  exact and_congr_right fun hik ↦ maxFlowVal_splitUndirCap_le_one_iff hik

/-- **Reduced MILP Optimality for Split Set $Q$ (`arXiv:2302.01227v1`, Section 6.1,
lines 574–590, Eq. 6)**: whenever `0 ≤ cap` and `2 ≤ |N(k)|`, there exists a VIMAX MILP feasible
solution satisfying `VimaxReducedConstraints (splitNonCycleVerts Q k) (undirNeighbors k) sol.z`
whose objective attains `vimaxCardValue cap k m`. -/
theorem exists_vimaxMILP_splitNonCycleVerts_eq_vimaxCardValue
    {V : Type u} {Q : V → V → Type v} {K : Type w}
    [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    (hDeg : 2 ≤ (undirNeighbors (Q := Q) k).card) (m : ℕ) :
    ∃ sol : VimaxMILPFeasible cap k m,
      VimaxReducedConstraints (splitNonCycleVerts Q k) (undirNeighbors (Q := Q) k) sol.z ∧
      vimaxMILPObj cap k sol = vimaxCardValue cap k m := by
  rw [splitNonCycleVerts_eq_nonCycleVerts]
  exact exists_vimaxMILP_nonCycleVerts_eq_vimaxCardValue hcap hDeg m

end UndirSplitNetwork

/-! ### 2. Literal Discrepancies and Boundary Witnesses in `Networks.tex:574` (`README.md` §2) -/

section DirectedSplitAndErrata

/-- Directed split-network capacity assignment on `SplitHom Q` with capacity `2` on original
directed arrows `(x, true) → (y, false)` and unit capacity `1` on split arrows
`(v, false) → (v, true)`. -/
def splitDirCap {V : Type u} (Q : V → V → Type v) : Assignment (SplitHom Q) ℤ :=
  SplitHom.assignment (fun _ _ _ ↦ 2) (fun _ ↦ 1)

theorem splitDirCap_def {V : Type u} (Q : V → V → Type v) :
    splitDirCap Q = SplitHom.assignment (fun _ _ _ ↦ 2) (fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem splitDirCap_original {V : Type u} {Q : V → V → Type v} {x y : V} (e : Q x y) :
    splitDirCap Q (SplitHom.original e) = 2 := by
  rw [splitDirCap_def, SplitHom.assignment_original]

@[simp, grind =]
theorem splitDirCap_split {V : Type u} {Q : V → V → Type v} (v : V) :
    splitDirCap Q (SplitHom.split v) = 1 := by
  rw [splitDirCap_def, SplitHom.assignment_split]

theorem splitDirCap_nonneg {V : Type u} (Q : V → V → Type v) :
    0 ≤ splitDirCap Q := by
  rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ e
  · exact e.elim
  · obtain rfl : x = y := e.2
    rw [SplitHom.eq_split e, splitDirCap_split]
    exact zero_le_one
  · obtain ⟨e', rfl⟩ := SplitHom.exists_original e
    rw [splitDirCap_original]
    norm_num
  · exact e.elim

/-- Directed split-network unit capacity assignment on `SplitHom Q` with capacity `1` on both
original directed arrows and split arrows. -/
def splitDirUnitCap {V : Type u} (Q : V → V → Type v) : Assignment (SplitHom Q) ℤ :=
  SplitHom.assignment (fun _ _ _ ↦ 1) (fun _ ↦ 1)

theorem splitDirUnitCap_def {V : Type u} (Q : V → V → Type v) :
    splitDirUnitCap Q = SplitHom.assignment (fun _ _ _ ↦ 1) (fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem splitDirUnitCap_original {V : Type u} {Q : V → V → Type v} {x y : V} (e : Q x y) :
    splitDirUnitCap Q (SplitHom.original e) = 1 := by
  rw [splitDirUnitCap_def, SplitHom.assignment_original]

@[simp, grind =]
theorem splitDirUnitCap_split {V : Type u} {Q : V → V → Type v} (v : V) :
    splitDirUnitCap Q (SplitHom.split v) = 1 := by
  rw [splitDirUnitCap_def, SplitHom.assignment_split]

theorem splitDirUnitCap_nonneg {V : Type u} (Q : V → V → Type v) :
    0 ≤ splitDirUnitCap Q := by
  rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ e
  · exact e.elim
  · obtain rfl : x = y := e.2
    rw [SplitHom.eq_split e, splitDirUnitCap_split]
    exact zero_le_one
  · obtain ⟨e', rfl⟩ := SplitHom.exists_original e
    rw [splitDirUnitCap_original]
    exact zero_le_one
  · exact e.elim

private def dirCounterSplitCut : Finset (Fin 5 × Bool) :=
  {(3, true), (4, false), (4, true), (0, false), (0, true), (1, false)}

private lemma cutVertices_dirCounterSplitCut :
    SplitHom.cutVertices dirCounterSplitCut = {1} := by
  ext v
  fin_cases v <;> simp [SplitHom.mem_cutVertices, dirCounterSplitCut]

private lemma cutArrows_dirCounterSplitCut :
    SplitHom.cutArrows DirCounterHom dirCounterSplitCut = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨x, y, e⟩ ha
  rw [SplitHom.mem_cutArrows] at ha
  cases e <;> simp [dirCounterSplitCut] at ha

private def dirCounterSplitWalk :
    ArrowWalk (SplitHom DirCounterHom) (3, true) (2, false) :=
  ((((((ArrowWalk.nil (3, true)).cons (SplitHom.original .e34)).cons
    (SplitHom.split 4)).cons (SplitHom.original .e40)).cons (SplitHom.split 0)).cons
      (SplitHom.original .e01)).cons (SplitHom.split 1) |>.cons (SplitHom.original .e12)

/-- Under `splitDirCap`, the directed split network on `DirCounterHom` has
`(3, true)`–`(2, false)` max-flow `1`. -/
theorem maxFlowVal_splitDirCap_dirCounterHom :
    maxFlowVal (splitDirCap DirCounterHom) (3, true) (2, false) = 1 := by
  refine le_antisymm ?_ ?_
  · calc
      maxFlowVal (splitDirCap DirCounterHom) (3, true) (2, false)
          ≤ arrowSum (splitDirCap DirCounterHom) dirCounterSplitCut dirCounterSplitCutᶜ :=
            maxFlowVal_le_arrowSum (splitDirCap_nonneg DirCounterHom)
              (by simp [dirCounterSplitCut]) (by simp [dirCounterSplitCut])
      _ = 1 := by
            rw [splitDirCap_def, SplitHom.arrowSum_assignment_compl,
              cutVertices_dirCounterSplitCut, cutArrows_dirCounterSplitCut]
            simp
  · refine le_maxFlowVal_of_arrowWalk (splitDirCap_nonneg DirCounterHom) (by decide)
      dirCounterSplitWalk fun a ha ↦ ?_
    simp only [dirCounterSplitWalk, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Under `splitDirUnitCap`, the directed split network on `DirCounterHom` also has
`(3, true)`–`(2, false)` max-flow `1`. -/
theorem maxFlowVal_splitDirUnitCap_dirCounterHom :
    maxFlowVal (splitDirUnitCap DirCounterHom) (3, true) (2, false) = 1 := by
  refine le_antisymm ?_ ?_
  · calc
      maxFlowVal (splitDirUnitCap DirCounterHom) (3, true) (2, false)
          ≤ arrowSum (splitDirUnitCap DirCounterHom) dirCounterSplitCut dirCounterSplitCutᶜ :=
            maxFlowVal_le_arrowSum (splitDirUnitCap_nonneg DirCounterHom)
              (by simp [dirCounterSplitCut]) (by simp [dirCounterSplitCut])
      _ = 1 := by
            rw [splitDirUnitCap_def, SplitHom.arrowSum_assignment_compl,
              cutVertices_dirCounterSplitCut, cutArrows_dirCounterSplitCut]
            simp
  · refine le_maxFlowVal_of_arrowWalk (splitDirUnitCap_nonneg DirCounterHom) (by decide)
      dirCounterSplitWalk fun a ha ↦ ?_
    simp only [dirCounterSplitWalk, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Directed vertex-splitting erratum (`arXiv:2302.01227v1`, Section 6.1, `Networks.tex:574`)**:
on the strongly connected, loop-free directed network `DirCounterHom`, both `splitDirCap` and
`splitDirUnitCap` yield `(3, true)`–`(2, false)` max-flow `1` (placing `3` in the directed set
$Q$), yet removing `3` strictly increases `allPairsVitality` of `2` from `1` to `3`. -/
theorem exists_directedSplit_mem_strict_vitality_increase :
    ∃ (Q : Fin 5 → Fin 5 → Type) (_ : ∀ u v, Fintype (Q u v)) (cap : Assignment Q ℤ)
      (i k : Fin 5),
      i ≠ k ∧ 0 ≤ cap ∧ (∀ u, IsEmpty (Q u u)) ∧ @Quiver.IsStronglyConnected (Fin 5) ⟨Q⟩ ∧
      maxFlowVal (splitDirCap Q) (i, true) (k, false) = 1 ∧
      maxFlowVal (splitDirUnitCap Q) (i, true) (k, false) = 1 ∧
      allPairsVitality cap k < allPairsVitality (deleteVertsCap cap ({i} : Set (Fin 5))) k := by
  refine ⟨DirCounterHom, inferInstance, dirCounterCap, 3, 2, by decide,
    dirCounterCap_nonneg, dirCounterHom_loopless, dirCounterHom_isStronglyConnected,
    maxFlowVal_splitDirCap_dirCounterHom, maxFlowVal_splitDirUnitCap_dirCounterHom, ?_⟩
  rw [allPairsVitality_dirCounterCap, allPairsVitality_deleteVertsCap_dirCounterCap]
  omega

/-- **Connectedness boundary for literal `= 1` vs. `≤ 1` (`Networks.tex:574`)**: under the
paper's standing connectedness assumption (§1/§3.1), `= 1` and `≤ 1` coincide
(`maxFlowVal_splitUndirCap_eq_one_iff_of_connected`); if connectedness is relaxed (here on an
empty quiver on `Fin 2`), an isolated vertex `u ≠ k` lacks two vertex-disjoint undirected paths
to `k` yet has split max-flow `0 ≠ 1`. -/
theorem exists_disconnected_splitFlow_zero :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ x y, Fintype (Q x y)) (cap : Assignment Q ℤ)
      (u k : Fin 2),
      u ≠ k ∧ 0 ≤ cap ∧ (∀ x, IsEmpty (Q x x)) ∧
      ¬ HasTwoVertexDisjointUndirPaths Q u k ∧
      (∀ S : Set (Fin 2),
        allPairsVitality (deleteVertsCap cap (insert u S)) k ≤
          allPairsVitality (deleteVertsCap cap S) k) ∧
      maxFlowVal (splitUndirCap Q) (u, true) (k, false) = 0 := by
  let Q₀ : Fin 2 → Fin 2 → Type := fun _ _ ↦ Empty
  let cap₀ : Assignment Q₀ ℤ := fun _ _ e ↦ e.elim
  have hNonneg : 0 ≤ cap₀ := fun _ _ e ↦ e.elim
  have hNoPaths : ¬ HasTwoVertexDisjointUndirPaths Q₀ 0 1 := by
    rw [hasTwoVertexDisjointUndirPaths_iff]
    rintro ⟨P, _, _, _⟩
    cases P 0 with
    | cons _ e => exact (e.edge.elim (fun ⟨a⟩ ↦ a.elim) (fun ⟨a⟩ ↦ a.elim))
  have hZeroFlow : maxFlowVal (splitUndirCap Q₀) (0, true) (1, false) = 0 := by
    refine le_antisymm ?_ (maxFlowVal_nonneg _ _ _)
    calc
      maxFlowVal (splitUndirCap Q₀) (0, true) (1, false)
          ≤ arrowSum (splitUndirCap Q₀) ({(0, true)} : Finset (Fin 2 × Bool))
              ({(0, true)} : Finset (Fin 2 × Bool))ᶜ :=
            maxFlowVal_le_arrowSum (splitUndirCap_nonneg Q₀) (by decide) (by decide)
      _ = 0 := by
            rw [splitUndirCap_def, SplitHom.arrowSum_assignment_compl]
            have hV : SplitHom.cutVertices ({(0, true)} : Finset (Fin 2 × Bool)) = ∅ := by
              ext v
              fin_cases v <;> simp [SplitHom.mem_cutVertices]
            have hA : SplitHom.cutArrows (SimpleUndirHom Q₀)
                ({(0, true)} : Finset (Fin 2 × Bool)) = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              rintro ⟨_, _, e⟩ _
              exact e.edge.elim (fun ⟨a⟩ ↦ a.elim) (fun ⟨a⟩ ↦ a.elim)
            simp [hV, hA]
  refine ⟨Q₀, inferInstance, cap₀, 0, 1, by decide, hNonneg, fun _ ↦ ⟨fun e ↦ e.elim⟩,
    hNoPaths,
    fun S ↦ allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths hNonneg hNoPaths S,
    hZeroFlow⟩

/-- **Asymmetric cuts/flows in $\hat{G}$** (`arXiv:2302.01227v1`, Section 6.1,
`Networks.tex:574`): even on a symmetric, strongly connected, loopless 3-vertex undirected
triangle (`Fin 3` with symmetric edges `x ≠ y`), the split network `SplitHom (SimpleUndirHom Q)`
has distinct max-flow values in opposite directions between `(0, true)` and `(1, false)` (`2 ≠ 1`),
so $\hat{G}$ is directed and cannot be passed directly to a Gomory–Hu tree algorithm. -/
theorem exists_splitNetwork_asymmetric_flow :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ x y, Fintype (Q x y)) (cap : Assignment Q ℤ),
      0 ≤ cap ∧ (∀ x, IsEmpty (Q x x)) ∧
      (∀ x y : Fin 3, Nonempty (Q x y) ↔ Nonempty (Q y x)) ∧
      @Quiver.IsStronglyConnected (Fin 3) ⟨Q⟩ ∧
      maxFlowVal (splitUndirCap Q) (0, true) (1, false) = 2 ∧
      maxFlowVal (splitUndirCap Q) (1, false) (0, true) = 1 ∧
      maxFlowVal (splitUndirCap Q) (0, true) (1, false) ≠
        maxFlowVal (splitUndirCap Q) (1, false) (0, true) := by
  let Q₀ : Fin 3 → Fin 3 → Type := fun x y ↦ {_u : PUnit.{1} // x ≠ y}
  let cap₀ : Assignment Q₀ ℤ := fun _ _ _ ↦ 1
  have hNonneg : 0 ≤ cap₀ := fun _ _ _ ↦ zero_le_one
  have hSymm : ∀ x y : Fin 3, Nonempty (Q₀ x y) ↔ Nonempty (Q₀ y x) :=
    fun _ _ ↦ ⟨fun ⟨e⟩ ↦ ⟨⟨PUnit.unit, e.2.symm⟩⟩, fun ⟨e⟩ ↦ ⟨⟨PUnit.unit, e.2.symm⟩⟩⟩
  have hConn : @Quiver.IsStronglyConnected (Fin 3) ⟨Q₀⟩ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨ArrowWalk.nil x⟩
    · exact ⟨(ArrowWalk.nil x).cons ⟨PUnit.unit, hxy⟩⟩
  let s01 : SimpleUndirHom Q₀ 0 1 := ⟨by decide, Or.inl ⟨⟨PUnit.unit, by decide⟩⟩⟩
  let s02 : SimpleUndirHom Q₀ 0 2 := ⟨by decide, Or.inl ⟨⟨PUnit.unit, by decide⟩⟩⟩
  let s21 : SimpleUndirHom Q₀ 2 1 := ⟨by decide, Or.inl ⟨⟨PUnit.unit, by decide⟩⟩⟩
  let s10 : SimpleUndirHom Q₀ 1 0 := s01.symm
  have hTwo : HasTwoVertexDisjointUndirPaths Q₀ 0 1 := by
    let p₀ : ArrowWalk (SimpleUndirHom Q₀) 0 1 := (ArrowWalk.nil 0).cons s01
    let p₁ : ArrowWalk (SimpleUndirHom Q₀) 0 1 := ((ArrowWalk.nil 0).cons s02).cons s21
    rw [hasTwoVertexDisjointUndirPaths_iff]
    refine ⟨fun r ↦ if r = 0 then p₀ else p₁, fun r ↦ ?_, ?_, ?_⟩
    · fin_cases r
      · simp [p₀, ArrowWalk.isPath_def]
      · simp [p₁, ArrowWalk.isPath_def]
    · simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
      rw [ArrowWalk.internallyDisjoint_def]
      intro v hv _
      simp only [p₀, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      exact hv
    · intro hEq
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h01] at hEq
      have hLen := congrArg ArrowWalk.length hEq
      simp [p₀, p₁] at hLen
  have hFwd : maxFlowVal (splitUndirCap Q₀) (0, true) (1, false) = 2 := by
    refine le_antisymm ?_ (two_le_maxFlowVal_splitUndirCap_of_hasTwo hTwo)
    calc
      maxFlowVal (splitUndirCap Q₀) (0, true) (1, false)
          ≤ arrowSum (splitUndirCap Q₀) ({(0, true)} : Finset (Fin 3 × Bool))
              ({(0, true)} : Finset (Fin 3 × Bool))ᶜ :=
            maxFlowVal_le_arrowSum (splitUndirCap_nonneg Q₀) (by decide) (by decide)
      _ ≤ 2 := by
            rw [splitUndirCap_def, SplitHom.arrowSum_assignment_compl]
            have hV : SplitHom.cutVertices ({(0, true)} : Finset (Fin 3 × Bool)) = ∅ := by
              ext v
              fin_cases v <;> simp [SplitHom.mem_cutVertices]
            let a₁ : Σ x y, SimpleUndirHom Q₀ x y := ⟨0, 1, s01⟩
            let a₂ : Σ x y, SimpleUndirHom Q₀ x y := ⟨0, 2, s02⟩
            have hASub : SplitHom.cutArrows (SimpleUndirHom Q₀)
                ({(0, true)} : Finset (Fin 3 × Bool)) ⊆ {a₁, a₂} := by
              rintro ⟨x, y, e⟩ ha
              rw [SplitHom.mem_cutArrows] at ha
              simp only [mem_singleton, Prod.mk.injEq, and_true] at ha
              obtain rfl : x = 0 := ha.1
              have hy0 := e.ne
              fin_cases y
              · exact False.elim (hy0 rfl)
              · simp [a₁, Subsingleton.elim e s01]
              · simp [a₂, Subsingleton.elim e s02]
            have hACard : (SplitHom.cutArrows (SimpleUndirHom Q₀)
                ({(0, true)} : Finset (Fin 3 × Bool))).card ≤ 2 :=
              (card_le_card hASub).trans card_le_two
            simp only [hV, sum_empty, zero_add]
            simp only [sum_const, nsmul_eq_mul, mul_one]
            omega
  have hRev : maxFlowVal (splitUndirCap Q₀) (1, false) (0, true) = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        maxFlowVal (splitUndirCap Q₀) (1, false) (0, true)
            ≤ arrowSum (splitUndirCap Q₀) ({(1, false)} : Finset (Fin 3 × Bool))
                ({(1, false)} : Finset (Fin 3 × Bool))ᶜ :=
              maxFlowVal_le_arrowSum (splitUndirCap_nonneg Q₀) (by decide) (by decide)
        _ = 1 := by
              rw [splitUndirCap_def, SplitHom.arrowSum_assignment_compl]
              have hV : SplitHom.cutVertices ({(1, false)} : Finset (Fin 3 × Bool)) = {1} := by
                ext v
                fin_cases v <;> simp [SplitHom.mem_cutVertices]
              have hA : SplitHom.cutArrows (SimpleUndirHom Q₀)
                  ({(1, false)} : Finset (Fin 3 × Bool)) = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                rintro ⟨x, y, e⟩ ha
                rw [SplitHom.mem_cutArrows] at ha
                simp at ha
              simp [hV, hA]
    · let p : ArrowWalk (SplitHom (SimpleUndirHom Q₀)) (1, false) (0, true) :=
        (((ArrowWalk.nil (1, false)).cons (SplitHom.split 1)).cons
          (SplitHom.original s10)).cons (SplitHom.split 0)
      refine le_maxFlowVal_of_arrowWalk (splitUndirCap_nonneg Q₀) (by decide) p fun a _ ↦ ?_
      rw [splitUndirCap_apply]
  refine ⟨Q₀, inferInstance, cap₀, hNonneg, fun _ ↦ ⟨fun e ↦ e.2 rfl⟩,
    hSymm, hConn, hFwd, hRev, by rw [hFwd, hRev]; decide⟩

end DirectedSplitAndErrata

/-! ### 3. Concrete Non-Vacuity Witnesses (Leaf, Barbell Bridge, and Triangle) -/

section NonVacuityWitnesses

/-- Symmetric path graph `0 - 1 - 2` on `Fin 3`, where `0` is an undirected leaf adjacent to
key vertex `k = 1`. -/
def LeafHom (x y : Fin 3) : Type :=
  {_u : PUnit.{1} // (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)}

/-- Leaf `0` adjacent to key vertex `1` in `LeafHom` lacks two distinct internally
vertex-disjoint paths to `1`, has split max-flow `1`, and belongs to both `nonCycleVerts` and
`splitNonCycleVerts`. -/
theorem leaf_zero_mem_splitNonCycleVerts :
    ¬ HasTwoVertexDisjointUndirPaths LeafHom 0 1 ∧
      (0 : Fin 3) ∈ nonCycleVerts LeafHom 1 ∧
      (0 : Fin 3) ∈ splitNonCycleVerts LeafHom 1 ∧
      maxFlowVal (splitUndirCap LeafHom) (0, true) (1, false) = 1 := by
  have hCard : (undirNeighbors (Q := LeafHom) 0).card ≤ 1 := by
    have hSub : undirNeighbors (Q := LeafHom) 0 ⊆ {1} := by
      intro u hu
      obtain ⟨hu0, hEdge⟩ := mem_undirNeighbors.mp hu
      rcases hEdge with ⟨⟨_, hProp⟩⟩ | ⟨⟨_, hProp⟩⟩ <;>
        rcases hProp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        fin_cases u <;> simp_all
    exact (card_le_card hSub).trans (by simp)
  have hNo := not_hasTwoVertexDisjointUndirPaths_of_undirNeighbors_card_le_one (Q := LeafHom)
    (i := 0) (k := 1) (by decide) hCard
  have hMemNon : (0 : Fin 3) ∈ nonCycleVerts LeafHom 1 := mem_nonCycleVerts.mpr ⟨by decide, hNo⟩
  have hMemSplit : (0 : Fin 3) ∈ splitNonCycleVerts LeafHom 1 := by
    rw [splitNonCycleVerts_eq_nonCycleVerts]
    exact hMemNon
  have e01 : SimpleUndirHom LeafHom 0 1 :=
    ⟨by decide, Or.inl ⟨⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
  have hEq : maxFlowVal (splitUndirCap LeafHom) (0, true) (1, false) = 1 :=
    (maxFlowVal_splitUndirCap_eq_one_iff_of_connected (Q := LeafHom) (by decide)
      ⟨(ArrowWalk.nil 0).cons e01⟩).mpr hNo
  exact ⟨hNo, hMemNon, hMemSplit, hEq⟩

/-- Symmetric barbell graph on `Fin 6`: triangle `0-1-2-0`, bridge `2-3`, and triangle `3-4-5-3`.
Vertices `2` and `3` are adjacent across the bridge `2-3` with no alternate `2`–`3` path. -/
def BarbellHom (x y : Fin 6) : Type :=
  {_u : PUnit.{1} //
    (x.val < 3 ∧ y.val < 3 ∧ x ≠ y) ∨
    (3 ≤ x.val ∧ 3 ≤ y.val ∧ x ≠ y) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)}

/-- Bridge endpoint `2` adjacent to key vertex `3` in `BarbellHom` lacks two distinct internally
vertex-disjoint paths to `3`, has split max-flow `1`, and belongs to both `nonCycleVerts` and
`splitNonCycleVerts`. -/
theorem barbell_two_mem_splitNonCycleVerts :
    ¬ HasTwoVertexDisjointUndirPaths BarbellHom 2 3 ∧
      (2 : Fin 6) ∈ nonCycleVerts BarbellHom 3 ∧
      (2 : Fin 6) ∈ splitNonCycleVerts BarbellHom 3 ∧
      maxFlowVal (splitUndirCap BarbellHom) (2, true) (3, false) = 1 := by
  let e23 : SimpleUndirHom BarbellHom 2 3 :=
    ⟨by decide, Or.inl ⟨⟨PUnit.unit, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩⟩
  have hNoReach : ¬ ReachableWithout (bridgeArrows BarbellHom 2 3) 2 3 := by
    rw [reachableWithout_def]
    rintro ⟨p, hp⟩
    have hLeft : ∀ v : Fin 6, ReachableWithout (bridgeArrows BarbellHom 2 3) 2 v → v.val < 3 := by
      intro v hv
      refine hv.mem_of_mem (C := {v : Fin 6 | v.val < 3}) (by decide) ?_
      intro a b e ha hNotBr
      rw [mem_bridgeArrows] at hNotBr
      have ha3 : a.val < 3 := ha
      rcases e.edge with ⟨⟨_, hProp⟩⟩ | ⟨⟨_, hProp⟩⟩
      · rcases hProp with ⟨_, hb3, _⟩ | ⟨haGe, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb3
        · exact absurd ha3 (by omega)
        · exact False.elim (hNotBr (Or.inl ⟨rfl, rfl⟩))
        · exact absurd ha3 (by decide)
      · rcases hProp with ⟨hb3, _, _⟩ | ⟨_, haGe, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb3
        · exact absurd ha3 (by omega)
        · exact absurd ha3 (by decide)
        · exact False.elim (hNotBr (Or.inl ⟨rfl, rfl⟩))
    have h3 := hLeft 3 (reachableWithout_def.mpr ⟨p, hp⟩)
    exact absurd h3 (by decide)
  have hNo : ¬ HasTwoVertexDisjointUndirPaths BarbellHom 2 3 := by
    rw [hasTwoVertexDisjointUndirPaths_iff_reachableWithout e23]
    exact hNoReach
  have hMemNon : (2 : Fin 6) ∈ nonCycleVerts BarbellHom 3 := mem_nonCycleVerts.mpr ⟨by decide, hNo⟩
  have hMemSplit : (2 : Fin 6) ∈ splitNonCycleVerts BarbellHom 3 := by
    rw [splitNonCycleVerts_eq_nonCycleVerts]
    exact hMemNon
  have hEq : maxFlowVal (splitUndirCap BarbellHom) (2, true) (3, false) = 1 :=
    (maxFlowVal_splitUndirCap_eq_one_iff_of_connected (Q := BarbellHom) (by decide)
      ⟨(ArrowWalk.nil 2).cons e23⟩).mpr hNo
  exact ⟨hNo, hMemNon, hMemSplit, hEq⟩

/-- Symmetric complete 3-vertex triangle on `Fin 3`. -/
def TriangleHom (x y : Fin 3) : Type :=
  {_u : PUnit.{1} // x ≠ y}

/-- On `TriangleHom`, neighbor `0` of key vertex `1` lies on a 3-cycle with `1`, so it has
two distinct internally vertex-disjoint paths to `1`, has split max-flow `2`, and lies outside
both `nonCycleVerts` and `splitNonCycleVerts`. -/
theorem triangle_zero_notMem_splitNonCycleVerts :
    HasTwoVertexDisjointUndirPaths TriangleHom 0 1 ∧
      (0 : Fin 3) ∉ nonCycleVerts TriangleHom 1 ∧
      (0 : Fin 3) ∉ splitNonCycleVerts TriangleHom 1 ∧
      (2 : ℤ) ≤ maxFlowVal (splitUndirCap TriangleHom) (0, true) (1, false) := by
  let s01 : SimpleUndirHom TriangleHom 0 1 := ⟨by decide, Or.inl ⟨⟨PUnit.unit, by decide⟩⟩⟩
  let s02 : SimpleUndirHom TriangleHom 0 2 := ⟨by decide, Or.inl ⟨⟨PUnit.unit, by decide⟩⟩⟩
  let s21 : SimpleUndirHom TriangleHom 2 1 := ⟨by decide, Or.inl ⟨⟨PUnit.unit, by decide⟩⟩⟩
  let p₀ : ArrowWalk (SimpleUndirHom TriangleHom) 0 1 := (ArrowWalk.nil 0).cons s01
  let p₁ : ArrowWalk (SimpleUndirHom TriangleHom) 0 1 := ((ArrowWalk.nil 0).cons s02).cons s21
  have hTwo : HasTwoVertexDisjointUndirPaths TriangleHom 0 1 := by
    rw [hasTwoVertexDisjointUndirPaths_iff]
    refine ⟨fun r ↦ if r = 0 then p₀ else p₁, fun r ↦ ?_, ?_, ?_⟩
    · fin_cases r
      · simp [p₀, ArrowWalk.isPath_def]
      · simp [p₁, ArrowWalk.isPath_def]
    · simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
      rw [ArrowWalk.internallyDisjoint_def]
      intro v hv _
      simp only [p₀, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      exact hv
    · intro hEq
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h01] at hEq
      have hLen := congrArg ArrowWalk.length hEq
      simp [p₀, p₁] at hLen
  have hNotNon : (0 : Fin 3) ∉ nonCycleVerts TriangleHom 1 := by
    simp [mem_nonCycleVerts, hTwo]
  have hNotSplit : (0 : Fin 3) ∉ splitNonCycleVerts TriangleHom 1 := by
    rw [splitNonCycleVerts_eq_nonCycleVerts]
    exact hNotNon
  exact ⟨hTwo, hNotNon, hNotSplit, two_le_maxFlowVal_splitUndirCap_of_hasTwo hTwo⟩

end NonVacuityWitnesses

end Papers.arxiv_2302_01227
