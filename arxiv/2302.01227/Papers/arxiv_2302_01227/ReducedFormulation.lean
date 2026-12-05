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

public import Papers.arxiv_2302_01227.Formulations
public import Papers.arxiv_2302_01227.CutReduction

/-!
# Reduced MILP Optimality Preservation (Section 6.1, Equation 6)

Combines Theorem 2 (`allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths`) and the
neighborhood-deletion corollary (`allPairsVitality_eq_zero_of_undirNeighbors_subsingleton`) from
`CutReduction.lean` with the MILP characterization (`VimaxReducedConstraints`,
`exists_vimaxMILP_eq_of_set`) from `Formulations.lean` to prove that adding the preprocessing
constraints of Section 6.1 (`arXiv:2302.01227v1`, Equation 6,
, lines 576–590) preserves the exact optimal VIMAX
objective value whenever key vertex `k` has at least two undirected neighbors (`2 ≤ |N(k)|`), and
shows that `vimaxCardValue cap k m = 0` in the degenerate case `|N(k)| ≤ 1`.

## Main declarations

- `nonCycleVerts`, `mem_nonCycleVerts`: preprocessing set $Q \subseteq V \setminus \{k\}$ of
  vertices without two internally vertex-disjoint undirected paths to `k`.
- `allPairsVitality_deleteVertsCap_sdiff_ge_of_not_two_undir_paths`: peeling any subset of
  non-2-connected vertices from a removal set `S` never decreases `allPairsVitality`.
- `vimaxCardValue_eq_zero_of_undirNeighbors_card_le_one`: leaf/isolated `k` degeneracy.
- `exists_reduced_optimal_removalSet`: set-level reduced optimality preservation.
- `exists_vimaxMILP_reduced_eq_vimaxCardValue`,
  `exists_vimaxMILP_nonCycleVerts_eq_vimaxCardValue`: MILP-level reduced optimality preservation
  for Equation (6).

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 6.1,
  , lines 557–590):
  `nonCycleVerts`, `exists_reduced_optimal_removalSet`,
  `exists_vimaxMILP_reduced_eq_vimaxCardValue`,
  `exists_vimaxMILP_nonCycleVerts_eq_vimaxCardValue`.

## Formalization Notes

None beyond the undirected-path interpretation of Theorem 2 (`README.md` §1); note that the
neighbor-retention constraint $\sum_{i \in N(k)} z_i \ge 2$ of Equation (6) requires
$2 \le |N(k)|$ (otherwise `k` is a leaf or isolated vertex and `vimaxCardValue cap k m = 0`).
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

section NonCycleVerts

variable {V : Type u} [Fintype V]

/-- Preprocessing vertex subset $Q \subseteq V \setminus \{k\}$ (`arXiv:2302.01227v1`, Section 6.1,
line 574): vertices `i ≠ k` lacking two distinct internally vertex-disjoint paths to `k` in
`SimpleUndirHom Q`. -/
noncomputable def nonCycleVerts (Q : V → V → Type v) (k : V) : Finset V := by
  classical
  exact (univ.erase k).filter fun i ↦ ¬ HasTwoVertexDisjointUndirPaths Q i k

@[simp, grind =]
theorem mem_nonCycleVerts {Q : V → V → Type v} {k i : V} :
    i ∈ nonCycleVerts Q k ↔ i ≠ k ∧ ¬ HasTwoVertexDisjointUndirPaths Q i k := by
  classical
  simp [nonCycleVerts]

end NonCycleVerts

section ReducedOptimality

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ a b, Fintype (Q a b)]
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Degeneracy when `|N(k)| ≤ 1` (`arXiv:2302.01227v1`, Section 6.1, line 557): if `k` has at
most one undirected neighbor, then every removal subset gives zero vitality and
`vimaxCardValue cap k m = 0`. -/
theorem vimaxCardValue_eq_zero_of_undirNeighbors_card_le_one
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    (hDeg : (undirNeighbors (Q := Q) k).card ≤ 1) (m : ℕ) :
    vimaxCardValue cap k m = 0 := by
  obtain ⟨S, -, -, hOpt⟩ := exists_eq_vimaxCardValue cap k m
  rw [← hOpt]
  refine allPairsVitality_eq_zero_of_undirNeighbors_subsingleton hcap fun w₁ hw₁ _ w₂ hw₂ _ ↦ ?_
  exact card_le_one.mp hDeg w₁ hw₁ w₂ hw₂

variable [DecidableEq V]

private lemma allPairsVitality_deleteVertsCap_sdiff_ge_aux
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V} :
    ∀ R : Finset V, (∀ i ∈ R, ¬ HasTwoVertexDisjointUndirPaths Q i k) → ∀ S : Finset V,
      allPairsVitality (deleteVertsCap cap (S : Set V)) k ≤
        allPairsVitality (deleteVertsCap cap ((S \ R : Finset V) : Set V)) k := by
  intro R
  induction R using Finset.induction with
  | empty =>
    intro _ S
    rw [sdiff_empty]
  | @insert a R haR ih =>
    intro hR S
    have hR' : ∀ i ∈ R, ¬ HasTwoVertexDisjointUndirPaths Q i k :=
      fun i hi ↦ hR i (mem_insert_of_mem hi)
    by_cases haS : a ∈ S
    · have hSetEq : (S : Set V) = insert a ((S.erase a : Finset V) : Set V) := by
        ext x
        simp [haS]
      have hStep :
          allPairsVitality (deleteVertsCap cap (S : Set V)) k ≤
            allPairsVitality (deleteVertsCap cap ((S.erase a : Finset V) : Set V)) k := by
        rw [hSetEq]
        exact allPairsVitality_deleteVertsCap_insert_le_of_not_two_undir_paths hcap
          (hR a (mem_insert_self a R)) _
      have hSdiff : S.erase a \ R = S \ insert a R := by
        ext x
        simp only [mem_sdiff, mem_erase, mem_insert, not_or]
        tauto
      exact hStep.trans (hSdiff ▸ ih hR' (S.erase a))
    · have hSdiff : S \ insert a R = S \ R := by
        ext x
        simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨hxS, _, hxR⟩; exact ⟨hxS, hxR⟩
        · rintro ⟨hxS, hxR⟩; exact ⟨hxS, fun h ↦ haS (h ▸ hxS), hxR⟩
      rw [hSdiff]
      exact ih hR' S

/-- Iterated Theorem 2 (`arXiv:2302.01227v1`, Section 6.1): removing any finite set `Q_set` of
vertices lacking two internally vertex-disjoint undirected paths to `k` from a candidate removal
set `S` never decreases `allPairsVitality`. -/
theorem allPairsVitality_deleteVertsCap_sdiff_ge_of_not_two_undir_paths
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V} {Q_set : Finset V}
    (hQ : ∀ i ∈ Q_set, ¬ HasTwoVertexDisjointUndirPaths Q i k) (S : Finset V) :
    allPairsVitality (deleteVertsCap cap (S : Set V)) k ≤
      allPairsVitality (deleteVertsCap cap ((S \ Q_set : Finset V) : Set V)) k :=
  allPairsVitality_deleteVertsCap_sdiff_ge_aux hcap Q_set hQ S

/-- **Set-level Section 6.1 Reduced Optimality Preservation** (`arXiv:2302.01227v1`, lines 576–590):
whenever `2 ≤ |N(k)|` and every vertex in `Q_set` fails to have two internally vertex-disjoint
undirected paths to `k`, there exists an optimal admissible removal subset `S` (`k ∉ S`,
`S.card ≤ m`) disjoint from `Q_set` and retaining at least two neighbors of `k`
(`2 ≤ (undirNeighbors (Q := Q) k \ S).card`). -/
theorem exists_reduced_optimal_removalSet {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    (hDeg : 2 ≤ (undirNeighbors (Q := Q) k).card) (m : ℕ) {Q_set : Finset V}
    (hQ : ∀ i ∈ Q_set, ¬ HasTwoVertexDisjointUndirPaths Q i k) :
    ∃ S : Finset V, k ∉ S ∧ S.card ≤ m ∧ S ∩ Q_set = ∅ ∧
      2 ≤ (undirNeighbors (Q := Q) k \ S).card ∧
      allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxCardValue cap k m := by
  obtain ⟨S₀, hk₀, hm₀, hOpt₀⟩ := exists_eq_vimaxCardValue cap k m
  let S₁ : Finset V := S₀ \ Q_set
  have hk₁ : k ∉ S₁ := fun hk ↦ hk₀ (mem_sdiff.mp hk).1
  have hm₁ : S₁.card ≤ m := (card_le_card sdiff_subset).trans hm₀
  have hDisj₁ : S₁ ∩ Q_set = ∅ := by
    ext x
    simp [S₁]
  have hVit₁ : allPairsVitality (deleteVertsCap cap (S₁ : Set V)) k = vimaxCardValue cap k m := by
    refine le_antisymm (le_vimaxCardValue cap hk₁ hm₁) ?_
    calc
      vimaxCardValue cap k m = allPairsVitality (deleteVertsCap cap (S₀ : Set V)) k := hOpt₀.symm
      _ ≤ allPairsVitality (deleteVertsCap cap (S₁ : Set V)) k :=
          allPairsVitality_deleteVertsCap_sdiff_ge_of_not_two_undir_paths hcap hQ S₀
  by_cases hN₁ : 2 ≤ (undirNeighbors (Q := Q) k \ S₁).card
  · exact ⟨S₁, hk₁, hm₁, hDisj₁, hN₁, hVit₁⟩
  · have hNLe : (undirNeighbors (Q := Q) k \ S₁).card ≤ 1 := by omega
    have hVitZero : allPairsVitality (deleteVertsCap cap (S₁ : Set V)) k = 0 :=
      allPairsVitality_eq_zero_of_undirNeighbors_subsingleton hcap fun w₁ hw₁ hw₁S w₂ hw₂ hw₂S ↦
        card_le_one.mp hNLe w₁ (mem_sdiff.mpr ⟨hw₁, hw₁S⟩) w₂ (mem_sdiff.mpr ⟨hw₂, hw₂S⟩)
    have hMaxZero : vimaxCardValue cap k m = 0 := hVit₁.symm.trans hVitZero
    have hEmptyLe : allPairsVitality cap k ≤ 0 := by
      have h0 : allPairsVitality (deleteVertsCap cap ((∅ : Finset V) : Set V)) k ≤
          vimaxCardValue cap k m :=
        le_vimaxCardValue cap (notMem_empty k) (Nat.zero_le m)
      simpa [hMaxZero] using h0
    have hEmptyEq : allPairsVitality (deleteVertsCap cap ((∅ : Finset V) : Set V)) k =
        vimaxCardValue cap k m := by
      rw [hMaxZero]
      simpa using le_antisymm hEmptyLe (allPairsVitality_nonneg hcap k)
    refine ⟨∅, notMem_empty k, Nat.zero_le m, empty_inter Q_set, ?_, hEmptyEq⟩
    simpa [sdiff_empty] using hDeg

end ReducedOptimality

section ReducedMILPOptimality

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **MILP-level Section 6.1 Reduced Optimality Preservation** (`arXiv:2302.01227v1`, Equation 6,
, lines 581–590): when `0 ≤ cap` and
`2 ≤ |N(k)|`, there exists a VIMAX MILP feasible solution satisfying `VimaxReducedConstraints`
for `Q_set` and `N(k) = undirNeighbors (Q := Q) k` whose objective attains `vimaxCardValue cap k m`.
Conversely, every reduced-feasible MILP solution is bounded above by `vimaxCardValue cap k m`. -/
theorem exists_vimaxMILP_reduced_eq_vimaxCardValue
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    (hDeg : 2 ≤ (undirNeighbors (Q := Q) k).card) (m : ℕ) {Q_set : Finset V}
    (hQ : ∀ i ∈ Q_set, ¬ HasTwoVertexDisjointUndirPaths Q i k) :
    ∃ sol : VimaxMILPFeasible cap k m,
      VimaxReducedConstraints Q_set (undirNeighbors (Q := Q) k) sol.z ∧
      vimaxMILPObj cap k sol = vimaxCardValue cap k m := by
  obtain ⟨S, hk, hm, hDisj, hN, hOpt⟩ :=
    exists_reduced_optimal_removalSet hcap hDeg m hQ
  obtain ⟨sol, hzEq, hObj⟩ := exists_vimaxMILP_eq_of_set hcap k hk hm
  refine ⟨sol, ?_, hObj.trans hOpt⟩
  rw [hzEq, vimaxReducedConstraints_indicator_iff]
  exact ⟨hDisj, hN⟩

/-- Canonical specialization of `exists_vimaxMILP_reduced_eq_vimaxCardValue` to
`Q_set = nonCycleVerts Q k`. -/
theorem exists_vimaxMILP_nonCycleVerts_eq_vimaxCardValue
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    (hDeg : 2 ≤ (undirNeighbors (Q := Q) k).card) (m : ℕ) :
    ∃ sol : VimaxMILPFeasible cap k m,
      VimaxReducedConstraints (nonCycleVerts Q k) (undirNeighbors (Q := Q) k) sol.z ∧
      vimaxMILPObj cap k sol = vimaxCardValue cap k m :=
  exists_vimaxMILP_reduced_eq_vimaxCardValue hcap hDeg m fun _ hi ↦ (mem_nonCycleVerts.mp hi).2

end ReducedMILPOptimality

end Papers.arxiv_2302_01227
