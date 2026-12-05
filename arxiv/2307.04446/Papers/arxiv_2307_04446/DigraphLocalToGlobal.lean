module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Klingelhoefer, Alantha Newman,
   "Bounding the Chromatic Number of Dense Digraphs by Arc Neighborhoods", arXiv:2307.04446,
   https://arxiv.org/abs/2307.04446, DOI: https://doi.org/10.1007/s00493-024-00098-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04446.TournamentLocalToGlobal

/-!
# Arc Local-to-Global Chromatic Bounds for Dense Digraphs and Appendix A Errata

This module formalizes Section 3 and the Appendix A structural claims and errata of
Klingelhoefer and Newman (*Bounding the Chromatic Number of Dense Digraphs by Arc Neighborhoods*,
arXiv:2307.04446):

1. **Separate-sets domination–absorption dichotomies and Appendix A claims/errata**:
   `exists_dom_and_absorb_le_or_isCluster`, its tournament specialization and existential
   function forms, the non-neighborhood domination bound, the minimum-dominating-set open
   out-neighborhood lower bound, and compiling finite tournament counterexamples refuting the
   unguarded domination inequalities in Appendix A (reusing the sharp repaired bound
   `Digraph.outDominationNumber_induce_le_add_sdiff` from
   `PaperLib.Combinatorics.Digraph.Domination`).
2. **Oriented tournament completion and arc-neighborhood coloring**:
   `orientedCompletion` (with definitional, adjacency, monotonicity, tournament, non-edge
   arc-neighborhood, and `Fin 3` witness API) and the completion arc-neighborhood chromatic bound
   `isOriented_chromaticNumber_induce_orientedCompletion_arcNeighborSet_le`.
3. **Spanning-subdigraph dominating–absorbing bound and main dense-digraph theorem**:
   `isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph`, its global specialization
   `isTournament_chromaticNumber_le_of_dom_absorb_subdigraph`, the explicit computable bound
   `denseArcBound`, `isOriented_chromaticNumber_le_denseArcBound`, and the existential main theorem
   `exists_chromaticNumber_bound_of_isArcBounded_indepNum_le`.

## Main declarations

- `exists_dom_and_absorb_le_or_isCluster`,
  `isTournament_exists_dom_and_absorb_le_or_isCluster`,
  `exists_dom_absorb_or_isCluster_functions`,
  `exists_dom_absorb_or_isCluster_functions_tournament`
- `outDominationNumber_induce_nonNeighborSet_le_of_not_exists_isCluster`,
  `outDominationNumber_induce_setOutNeighborSet_ge`,
  `exists_fin_four_counterexample_domination_sdiff`,
  `exists_fin_four_counterexample_domination_openOut`,
  `exists_fin_five_counterexample_appendix_line1148`
- `orientedCompletion`, `orientedCompletion_def`, `orientedCompletion_adj`,
  `le_orientedCompletion`, `isOriented_isTournament_orientedCompletion`,
  `orientedCompletion_non_edge_arcNeighborSet_nonempty`,
  `exists_fin_three_orientedCompletion_witness`,
  `isOriented_chromaticNumber_induce_orientedCompletion_arcNeighborSet_le`
- `isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph`,
  `isTournament_chromaticNumber_le_of_dom_absorb_subdigraph`,
  `denseArcBound`, `denseArcBound_zero`, `denseArcBound_one`, `denseArcBound_add_two`,
  `isOriented_chromaticNumber_le_denseArcBound`,
  `exists_chromaticNumber_bound_of_isArcBounded_indepNum_le`

## Source correspondence

- `main.tex`:
  - `\label{cor:uset}`: `isTournament_exists_dom_and_absorb_le_or_isCluster`,
    `exists_dom_absorb_or_isCluster_functions_tournament`.
  - `\label{cor:uset_alpha}`: `exists_dom_and_absorb_le_or_isCluster`,
    `exists_dom_absorb_or_isCluster_functions`.
  - `\label{clm:non_neighborhood}`:
    `outDominationNumber_induce_nonNeighborSet_le_of_not_exists_isCluster`.
  - `\label{Splus}`: `outDominationNumber_induce_setOutNeighborSet_ge`.
  - `\label{clm:inequalities}`: repaired sharp form `outDominationNumber_induce_le_add_sdiff`
    (reused from `PaperLib.Combinatorics.Digraph.Domination`) and refutations
    `exists_fin_four_counterexample_domination_sdiff`,
    `exists_fin_four_counterexample_domination_openOut`,
    `exists_fin_five_counterexample_appendix_line1148`.
  - `\label{clm:neighborhood}`: `orientedCompletion`,
    `isOriented_chromaticNumber_induce_orientedCompletion_arcNeighborSet_le`.
  - `\label{clm:dom_bounded}`:
    `isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph`,
    `isTournament_chromaticNumber_le_of_dom_absorb_subdigraph`.
  - `\label{thm:boundedAlpha}`: `denseArcBound`, `isOriented_chromaticNumber_le_denseArcBound`,
    `exists_chromaticNumber_bound_of_isArcBounded_indepNum_le`.

## Formalization Notes

In `main.tex` Appendix A:
1. `\eqref{clm:inequalities}` asserts `\gamma(D[Y]) \le \gamma(D[X]) + \gamma(D[Y \setminus X])`
   without assuming `X \subseteq Y`; this fails on a 4-vertex tournament with `X = V` and
   `Y = \{1,2,3\}` (`exists_fin_four_counterexample_domination_sdiff`). Under `X \subseteq Y`, the
   sharp bound holds (`Digraph.outDominationNumber_induce_le_add_sdiff`).
2. Appendix A line 1148 uses the open out-neighborhood bound `\gamma(D[N^+(A)]) \le |A|` (which
   fails on a 4-vertex tournament with `A = \{0\}`,
   `exists_fin_four_counterexample_domination_openOut`) and the unguarded subtraction on
   `N' = N^+(S) \setminus (N^+(A) \cup N^o(A))` (which fails on a 5-vertex tournament with
   `A = \{0\}`, `S = \{1\}`, `exists_fin_five_counterexample_appendix_line1148`).
3. In Section 3, applying `\label{clm:dom_bounded}` to `D[Y]` uses shortest paths in the ambient
   strongly connected tournament `T`
   (`isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph`), and at `d = 0` a jewel `S`
   may have size `1` (where `betweenSet T S = \emptyset`) rather than size at least `3`.
-/

@[expose] public section

open Digraph Relation

universe u

namespace Papers.arxiv_2307_04446

/-! ### 1. Separate-Sets Domination–Absorption Dichotomies and Appendix A Claims/Errata -/

section DominationDichotomyAndAppendixA
variable {V : Type*}

private def isoInduceUniv (D : Digraph V) : (D.induce Set.univ).Iso D where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := by simp [induce_adj]

/-- **Separate-sets domination–absorption dichotomy for oriented graphs**: every finite oriented
digraph `D` with independence number at most `α` either admits a dominating set `S_dom` and an
absorbing set `S_abs`, each of cardinality at most `domClusterK α k`, or contains a
`(k, domClusterL α k)`-cluster. -/
theorem exists_dom_and_absorb_le_or_isCluster [Finite V] {D : Digraph V} {α k : ℕ}
    (hD : D.IsOriented) (hα : D.indepNum ≤ α) :
    (∃ S_dom S_abs : Set V, D.IsDominatingSet S_dom ∧ D.IsAbsorbingSet S_abs ∧
      S_dom.ncard ≤ domClusterK α k ∧ S_abs.ncard ≤ domClusterK α k) ∨
      ∃ C : Set V, D.IsCluster k (domClusterL α k) C := by
  by_cases hcl : ∃ C : Set V, D.IsCluster k (domClusterL α k) C
  · exact .inr hcl
  · left
    have hdom_le : D.outDominationNumber ≤ domClusterK α k := by
      by_contra hgt
      exact hcl (exists_isCluster_of_outDominationNumber_ge hD hα (by omega))
    have habs_le : D.absorbingNumber ≤ domClusterK α k := by
      by_contra hgt
      have hrev_ge : domClusterK α k ≤ D.reverse.outDominationNumber := by
        rw [outDominationNumber_reverse]; omega
      obtain ⟨C, hC⟩ := exists_isCluster_of_outDominationNumber_ge
        (isOriented_reverse_iff.mpr hD) (by simpa using hα) hrev_ge
      exact hcl ⟨C, isCluster_reverse_iff.mp hC⟩
    obtain ⟨S_dom, hS_dom, hS_dom_c⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber D
    obtain ⟨S_abs, hS_abs, hS_abs_c⟩ := exists_isAbsorbingSet_ncard_eq_absorbingNumber D
    exact ⟨S_dom, S_abs, hS_dom, hS_abs, hS_dom_c ▸ hdom_le, hS_abs_c ▸ habs_le⟩

/-- **Separate-sets domination–absorption dichotomy for tournaments**: every finite tournament `T`
either admits a dominating set `S_dom` and an absorbing set `S_abs`, each of cardinality at most
`domClusterK 1 k`, or contains a `(k, domClusterL 1 k)`-cluster. -/
theorem isTournament_exists_dom_and_absorb_le_or_isCluster [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (k : ℕ) :
    (∃ S_dom S_abs : Set V, T.IsDominatingSet S_dom ∧ T.IsAbsorbingSet S_abs ∧
      S_dom.ncard ≤ domClusterK 1 k ∧ S_abs.ncard ≤ domClusterK 1 k) ∨
      ∃ C : Set V, T.IsCluster k (domClusterL 1 k) C :=
  exists_dom_and_absorb_le_or_isCluster hT.isOriented hT.indepNum_le_one

/-- **Existential-function domination–absorption dichotomy for oriented graphs**: there exist
functions `K, l : ℕ → ℕ → ℕ` such that every finite oriented digraph `D` with `D.indepNum ≤ α`
contains either a dominating set and an absorbing set each of size at most `K α k`, or a
`(k, l α k)`-cluster. -/
theorem exists_dom_absorb_or_isCluster_functions :
    ∃ K l : ℕ → ℕ → ℕ, ∀ (α k : ℕ) {V : Type u} [Finite V] {D : Digraph V},
      D.IsOriented → D.indepNum ≤ α →
      (∃ S_dom S_abs : Set V, D.IsDominatingSet S_dom ∧ D.IsAbsorbingSet S_abs ∧
        S_dom.ncard ≤ K α k ∧ S_abs.ncard ≤ K α k) ∨
        ∃ C : Set V, D.IsCluster k (l α k) C :=
  ⟨domClusterK, domClusterL, fun _ _ _ _ _ hD hα ↦
    exists_dom_and_absorb_le_or_isCluster hD hα⟩

/-- **Existential-function domination–absorption dichotomy for tournaments**: there exist
functions `K, l : ℕ → ℕ` such that every finite tournament `T` contains either a dominating set
and an absorbing set each of size at most `K k`, or a `(k, l k)`-cluster. -/
theorem exists_dom_absorb_or_isCluster_functions_tournament :
    ∃ K l : ℕ → ℕ, ∀ (k : ℕ) {V : Type u} [Finite V] {T : Digraph V},
      T.IsTournament →
      (∃ S_dom S_abs : Set V, T.IsDominatingSet S_dom ∧ T.IsAbsorbingSet S_abs ∧
        S_dom.ncard ≤ K k ∧ S_abs.ncard ≤ K k) ∨
        ∃ C : Set V, T.IsCluster k (l k) C :=
  ⟨domClusterK 1, domClusterL 1, fun k _ _ _ hT ↦
    isTournament_exists_dom_and_absorb_le_or_isCluster hT k⟩

/-- **Non-neighborhood domination bound**: if a finite oriented digraph `D` with `D.indepNum ≤ α`
contains no `(k, domClusterL (α - 1) k)`-cluster, then the non-neighborhood of every vertex `v`
has out-domination number at most `domClusterK (α - 1) k`. -/
theorem outDominationNumber_induce_nonNeighborSet_le_of_not_exists_isCluster [Finite V]
    {D : Digraph V} {α k : ℕ} (hD : D.IsOriented) (hα : D.indepNum ≤ α)
    (hno : ¬ ∃ C : Set V, D.IsCluster k (domClusterL (α - 1) k) C) (v : V) :
    (D.induce (D.nonNeighborSet v)).outDominationNumber ≤ domClusterK (α - 1) k := by
  by_contra hgt
  have hα' : (D.induce (D.nonNeighborSet v)).indepNum ≤ α - 1 :=
    (indepNum_induce_nonNeighborSet_le_sub_one D v).trans (Nat.sub_le_sub_right hα 1)
  obtain ⟨C', hC'⟩ :=
    exists_isCluster_of_outDominationNumber_ge (k := k) (hD.induce _) hα' (by omega)
  exact hno ⟨Subtype.val '' C', hC'.induce_image⟩

/-- **Minimum dominating set open out-neighborhood lower bound**: if `B` is a minimum dominating
set of a finite digraph `D`, `S ⊆ B`, and some vertex `x` beats every vertex of `S`, then
`S.ncard - 1 ≤ (D.induce (D.setOutNeighborSet S)).outDominationNumber`. -/
theorem outDominationNumber_induce_setOutNeighborSet_ge [Finite V] {D : Digraph V} {B S : Set V}
    (hBdom : D.IsDominatingSet B) (hBcard : B.ncard = D.outDominationNumber) (hSB : S ⊆ B)
    (hx : ∃ x : V, ∀ s ∈ S, D.Adj x s) :
    S.ncard - 1 ≤ (D.induce (D.setOutNeighborSet S)).outDominationNumber := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨S', hS'dom, hS'card⟩ :=
    exists_isDominatingSet_ncard_eq_outDominationNumber (D.induce (D.setOutNeighborSet S))
  let B' : Set V := (B \ S) ∪ insert x (Subtype.val '' S')
  have hB'dom : D.IsDominatingSet B' := by
    intro v hvB'
    by_cases hvB : v ∈ B
    · by_cases hvS : v ∈ S
      · exact ⟨x, .inr (Set.mem_insert _ _), hx v hvS⟩
      · exact (hvB' (.inl ⟨hvB, hvS⟩)).elim
    · obtain ⟨b, hbB, hbv⟩ := hBdom v hvB
      by_cases hbS : b ∈ S
      · have hvN : v ∈ D.setOutNeighborSet S := mem_setOutNeighborSet_iff.mpr ⟨b, hbS, hbv⟩
        have hvS' : (⟨v, hvN⟩ : D.setOutNeighborSet S) ∉ S' :=
          fun h ↦ hvB' (.inr (Set.mem_insert_of_mem x ⟨⟨v, hvN⟩, h, rfl⟩))
        obtain ⟨u, hu, huv⟩ := hS'dom ⟨v, hvN⟩ hvS'
        exact ⟨u.1, .inr (Set.mem_insert_of_mem x ⟨u, hu, rfl⟩), induce_adj.mp huv⟩
      · exact ⟨b, .inl ⟨hbB, hbS⟩, hbv⟩
  have hdiff : (B \ S).ncard + S.ncard = B.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset hSB]
  have hB'le : B'.ncard ≤ (B \ S).ncard + (S'.ncard + 1) := by
    have h1 : B'.ncard ≤ (B \ S).ncard + (insert x (Subtype.val '' S')).ncard :=
      Set.ncard_union_le (B \ S) (insert x (Subtype.val '' S'))
    have h2 := Set.ncard_insert_le x (Subtype.val '' S')
    rw [Set.ncard_image_of_injective S' Subtype.val_injective] at h2
    omega
  have hmin : B.ncard ≤ B'.ncard := hBcard ▸ outDominationNumber_le_of_isDominatingSet hB'dom
  omega

private def counterexampleFin4 : Digraph (Fin 4) :=
  ⟨fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩

private lemma isTournament_counterexampleFin4 : counterexampleFin4.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v h ↦ by fin_cases v <;> simp [counterexampleFin4] at h, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [counterexampleFin4]

private lemma outDominationNumber_counterexampleFin4_le_one :
    counterexampleFin4.outDominationNumber ≤ 1 := by
  refine (outDominationNumber_le_of_isDominatingSet (S := ({0} : Set (Fin 4))) ?_).trans_eq
    (Set.ncard_singleton 0)
  intro v hv
  exact ⟨0, rfl, .inl ⟨rfl, fun h ↦ hv h⟩⟩

private lemma outDominationNumber_counterexampleFin4_induce_tail :
    (counterexampleFin4.induce ({1, 2, 3} : Set (Fin 4))).outDominationNumber = 2 := by
  let φ : cycTournamentFinThree.Iso (counterexampleFin4.induce ({1, 2, 3} : Set (Fin 4))) :=
    { toFun := fun i ↦ ⟨i.succ, by fin_cases i <;> simp⟩
      invFun := fun x ↦ ⟨x.1.1 - 1, by
        rcases x with ⟨v, hv⟩; rcases hv with rfl | rfl | rfl <;> decide⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩; rcases hv with rfl | rfl | rfl <;> rfl
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [induce_adj, counterexampleFin4] }
  rw [← φ.outDominationNumber_eq]
  exact exists_fin_three_domination_and_cluster_witnesses.1

/-- **Counterexample to the unguarded set-difference domination inequality**: on a 4-vertex
tournament (`0` beating `{1, 2, 3}` with cyclic triangle `1 → 2 → 3 → 1`), taking `X = Set.univ`
and `Y = {1, 2, 3}` yields
`(D.induce X).outDominationNumber + (D.induce (Y \ X)).outDominationNumber <
(D.induce Y).outDominationNumber`. -/
theorem exists_fin_four_counterexample_domination_sdiff :
    ∃ (D : Digraph (Fin 4)) (X Y : Set (Fin 4)),
      D.IsTournament ∧
        (D.induce X).outDominationNumber + (D.induce (Y \ X)).outDominationNumber <
          (D.induce Y).outDominationNumber := by
  refine ⟨counterexampleFin4, Set.univ, {1, 2, 3}, isTournament_counterexampleFin4, ?_⟩
  have h1 : (counterexampleFin4.induce Set.univ).outDominationNumber ≤ 1 := by
    rw [(isoInduceUniv counterexampleFin4).outDominationNumber_eq]
    exact outDominationNumber_counterexampleFin4_le_one
  have h2 :
      (counterexampleFin4.induce (({1, 2, 3} : Set (Fin 4)) \ Set.univ)).outDominationNumber =
        0 := by
    rw [Set.sdiff_univ, outDominationNumber_eq_zero_iff]
    exact inferInstanceAs (IsEmpty (∅ : Set (Fin 4)))
  rw [h2, outDominationNumber_counterexampleFin4_induce_tail]
  omega

/-- **Counterexample to the open out-neighborhood domination bound**: on a 4-vertex tournament
(`0` beating the cyclic triangle `{1, 2, 3}`), `A = {0}` satisfies
`A.ncard < (D.induce (D.setOutNeighborSet A)).outDominationNumber`. -/
theorem exists_fin_four_counterexample_domination_openOut :
    ∃ (D : Digraph (Fin 4)) (A : Set (Fin 4)),
      D.IsTournament ∧
        A.ncard < (D.induce (D.setOutNeighborSet A)).outDominationNumber := by
  refine ⟨counterexampleFin4, {0}, isTournament_counterexampleFin4, ?_⟩
  have hout : counterexampleFin4.setOutNeighborSet {0} = {1, 2, 3} := by
    ext v; fin_cases v <;> simp [counterexampleFin4]
  rw [hout, Set.ncard_singleton, outDominationNumber_counterexampleFin4_induce_tail]
  omega

private def counterexampleFin5 : Digraph (Fin 5) :=
  ⟨fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2)⟩

private lemma isTournament_counterexampleFin5 : counterexampleFin5.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v h ↦ by fin_cases v <;> simp [counterexampleFin5] at h, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [counterexampleFin5]

/-- **Counterexample to the unguarded open out-neighborhood difference inequality**: on a 5-vertex
tournament (`0` beating `{1, 2, 3, 4}`, `1` beating `{2, 3, 4}`, cyclic triangle `2 → 3 → 4 → 2`),
taking `A = {0}` and `S = {1}` gives a complete pair `(A, S)` with empty remainder
`N' = N⁺(S) \ (N⁺(A) ∪ N⁰(A))`, refuting both the difference bound via
`γ⁺(D[N⁺(A)]) + γ⁺(D[N⁰(A)])` and the size bound via `|A|`. -/
theorem exists_fin_five_counterexample_appendix_line1148 :
    ∃ (D : Digraph (Fin 5)) (A S : Set (Fin 5)),
      let N' := D.setOutNeighborSet S \ (D.setOutNeighborSet A ∪ D.setNonNeighborSet A)
      D.IsTournament ∧ D.IsCompletePair A S ∧
        (D.induce N').outDominationNumber +
          (D.induce (D.setOutNeighborSet A)).outDominationNumber +
          (D.induce (D.setNonNeighborSet A)).outDominationNumber <
            (D.induce (D.setOutNeighborSet S)).outDominationNumber ∧
        (D.induce N').outDominationNumber + A.ncard <
          (D.induce (D.setOutNeighborSet S)).outDominationNumber := by
  have houtS : counterexampleFin5.setOutNeighborSet {1} = {2, 3, 4} := by
    ext v; fin_cases v <;> simp [counterexampleFin5]
  have houtA : counterexampleFin5.setOutNeighborSet {0} = {1, 2, 3, 4} := by
    ext v; fin_cases v <;> simp [counterexampleFin5]
  have hnnA : counterexampleFin5.setNonNeighborSet {0} = ∅ := by
    ext v
    simp only [mem_setNonNeighborSet_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    rintro u rfl hne
    have h0 := isTournament_counterexampleFin5.nonNeighborSet_eq_empty 0
    have hv : v ∉ counterexampleFin5.nonNeighborSet 0 := by simp [h0]
    rw [mem_nonNeighborSet_iff] at hv
    exact fun h1 h2 ↦ hv ⟨hne, h1, h2⟩
  have hN' : counterexampleFin5.setOutNeighborSet {1} \
      (counterexampleFin5.setOutNeighborSet {0} ∪ counterexampleFin5.setNonNeighborSet {0}) =
      ∅ := by
    rw [houtS, houtA, hnnA, Set.union_empty]
    ext v; fin_cases v <;> simp
  have hdomN' : (counterexampleFin5.induce (counterexampleFin5.setOutNeighborSet {1} \
      (counterexampleFin5.setOutNeighborSet {0} ∪
        counterexampleFin5.setNonNeighborSet {0}))).outDominationNumber = 0 := by
    rw [hN', outDominationNumber_eq_zero_iff]
    exact inferInstanceAs (IsEmpty (∅ : Set (Fin 5)))
  have hdomS : (counterexampleFin5.induce (counterexampleFin5.setOutNeighborSet {1})
      ).outDominationNumber = 2 := by
    rw [houtS]
    let φ : cycTournamentFinThree.Iso (counterexampleFin5.induce ({2, 3, 4} : Set (Fin 5))) :=
      { toFun := fun i ↦ ⟨i.succ.succ, by fin_cases i <;> simp⟩
        invFun := fun x ↦ ⟨x.1.1 - 2, by
          rcases x with ⟨v, hv⟩; rcases hv with rfl | rfl | rfl <;> decide⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨v, hv⟩; rcases hv with rfl | rfl | rfl <;> rfl
        map_rel_iff' := fun {a b} ↦ by
          fin_cases a <;> fin_cases b <;> simp [induce_adj, counterexampleFin5] }
    rw [← φ.outDominationNumber_eq]
    exact exists_fin_three_domination_and_cluster_witnesses.1
  have hdomA : (counterexampleFin5.induce (counterexampleFin5.setOutNeighborSet {0})
      ).outDominationNumber ≤ 1 := by
    rw [houtA]
    let s1 : Set ({1, 2, 3, 4} : Set (Fin 5)) := {⟨1, by simp⟩}
    refine (outDominationNumber_le_of_isDominatingSet (S := s1) ?_).trans_eq (Set.ncard_singleton _)
    intro v hv
    refine ⟨⟨1, by simp⟩, rfl, induce_adj.mpr ?_⟩
    rcases v with ⟨w, hw⟩
    rcases hw with rfl | rfl | rfl | rfl
    · exact (hv rfl).elim
    · exact .inr (.inl ⟨rfl, .inl rfl⟩)
    · exact .inr (.inl ⟨rfl, .inr (.inl rfl)⟩)
    · exact .inr (.inl ⟨rfl, .inr (.inr rfl)⟩)
  have hdomNN : (counterexampleFin5.induce (counterexampleFin5.setNonNeighborSet {0})
      ).outDominationNumber = 0 := by
    rw [hnnA, outDominationNumber_eq_zero_iff]
    exact inferInstanceAs (IsEmpty (∅ : Set (Fin 5)))
  refine ⟨counterexampleFin5, {0}, {1}, isTournament_counterexampleFin5, ?_, ?_, ?_⟩
  · refine isTournament_counterexampleFin5.isCompletePair_iff.mpr
      ⟨Set.disjoint_singleton.mpr (by decide), ?_⟩
    rintro u rfl v rfl; exact .inl ⟨rfl, by decide⟩
  · rw [hdomN', hdomNN, hdomS]; omega
  · rw [hdomN', Set.ncard_singleton, hdomS]; omega

end DominationDichotomyAndAppendixA

/-! ### 2. Oriented Tournament Completion and Arc-Neighborhood Chromatic Bound -/

section OrientedCompletion
variable {V : Type*}

/-- The tournament completion of a digraph `D` relative to a linear order `l` on `V`: it preserves
all arcs of `D` and directs each distinct non-edge `{u, v}` from `u` to `v` if
`D.arcNeighborSet u v` is empty while `D.arcNeighborSet v u` is nonempty, or if their nonemptiness
statuses agree and `u < v` in `l`. -/
def orientedCompletion (D : Digraph V) (l : LinearOrder V) : Digraph V :=
  ⟨fun u v ↦ D.Adj u v ∨
    (u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧
      ((¬ (D.arcNeighborSet u v).Nonempty ∧ (D.arcNeighborSet v u).Nonempty) ∨
        (((D.arcNeighborSet u v).Nonempty ↔ (D.arcNeighborSet v u).Nonempty) ∧
          @LT.lt V l.toLT u v)))⟩

/-- Definitional unfolding of `orientedCompletion`. -/
lemma orientedCompletion_def (D : Digraph V) (l : LinearOrder V) :
    orientedCompletion D l =
      ⟨fun u v ↦ D.Adj u v ∨
        (u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧
          ((¬ (D.arcNeighborSet u v).Nonempty ∧ (D.arcNeighborSet v u).Nonempty) ∨
            (((D.arcNeighborSet u v).Nonempty ↔ (D.arcNeighborSet v u).Nonempty) ∧
              @LT.lt V l.toLT u v)))⟩ := rfl

@[simp, grind =] theorem orientedCompletion_adj (D : Digraph V) (l : LinearOrder V) (u v : V) :
    (orientedCompletion D l).Adj u v ↔
      D.Adj u v ∨
        (u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧
          ((¬ (D.arcNeighborSet u v).Nonempty ∧ (D.arcNeighborSet v u).Nonempty) ∨
            (((D.arcNeighborSet u v).Nonempty ↔ (D.arcNeighborSet v u).Nonempty) ∧
              @LT.lt V l.toLT u v))) := .rfl

/-- `D` is a spanning subdigraph of `orientedCompletion D l`. -/
theorem le_orientedCompletion (D : Digraph V) (l : LinearOrder V) :
    D ≤ orientedCompletion D l := fun _ _ h ↦ .inl h

/-- The oriented completion of an oriented digraph is a tournament. -/
theorem isOriented_isTournament_orientedCompletion {D : Digraph V} (hD : D.IsOriented)
    (l : LinearOrder V) : (orientedCompletion D l).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ⟨?_, ?_⟩⟩
  · rcases (orientedCompletion_adj D l v v).mp hv with h | ⟨h, -⟩
    · exact hD.isLoopless.not_adj_self v h
    · exact h rfl
  · intro huv hvu
    rcases (orientedCompletion_adj D l u v).mp huv with h | ⟨-, hnuv, hnvu, hdir⟩
    · rcases (orientedCompletion_adj D l v u).mp hvu with h' | ⟨-, -, hn, -⟩
      · exact hD.not_adj_symm h h'
      · exact hn h
    · rcases (orientedCompletion_adj D l v u).mp hvu with h' | ⟨-, -, -, hdir'⟩
      · exact hnvu h'
      · rcases hdir with ⟨h1, h2⟩ | ⟨hiff, hlt⟩ <;> rcases hdir' with ⟨h1', h2'⟩ | ⟨hiff', hlt'⟩
        · exact h1' h2
        · exact h1 (hiff'.mp h2)
        · exact h1' (hiff.mp h2')
        · exact @lt_asymm V l.toPreorder u v hlt hlt'
  · intro hnvu
    by_cases huv : D.Adj u v
    · exact (orientedCompletion_adj D l u v).mpr (.inl huv)
    by_cases hvu : D.Adj v u
    · exact (hnvu ((orientedCompletion_adj D l v u).mpr (.inl hvu))).elim
    refine (orientedCompletion_adj D l u v).mpr (.inr ⟨hne, huv, hvu, ?_⟩)
    by_cases h1 : (D.arcNeighborSet u v).Nonempty
    · by_cases h2 : (D.arcNeighborSet v u).Nonempty
      · right
        refine ⟨⟨fun _ ↦ h2, fun _ ↦ h1⟩, ?_⟩
        rcases @lt_or_gt_of_ne V l u v hne with hlt | hgt
        · exact hlt
        · exact (hnvu ((orientedCompletion_adj D l v u).mpr
            (.inr ⟨hne.symm, hvu, huv, .inr ⟨⟨fun _ ↦ h1, fun _ ↦ h2⟩, hgt⟩⟩))).elim
      · exact (hnvu ((orientedCompletion_adj D l v u).mpr
          (.inr ⟨hne.symm, hvu, huv, .inl ⟨h2, h1⟩⟩))).elim
    · by_cases h2 : (D.arcNeighborSet v u).Nonempty
      · exact .inl ⟨h1, h2⟩
      · right
        refine ⟨⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩, ?_⟩
        rcases @lt_or_gt_of_ne V l u v hne with hlt | hgt
        · exact hlt
        · exact (hnvu ((orientedCompletion_adj D l v u).mpr
            (.inr ⟨hne.symm, hvu, huv,
              .inr ⟨⟨fun h ↦ (h2 h).elim, fun h ↦ (h1 h).elim⟩, hgt⟩⟩))).elim

/-- For every non-`D` arc `(u, v)` of `orientedCompletion D l`, nonemptiness of
`D.arcNeighborSet u v` implies nonemptiness of `D.arcNeighborSet v u`. -/
theorem orientedCompletion_non_edge_arcNeighborSet_nonempty {D : Digraph V} {l : LinearOrder V}
    {u v : V} (hT : (orientedCompletion D l).Adj u v) (hnuv : ¬ D.Adj u v)
    (hne : (D.arcNeighborSet u v).Nonempty) : (D.arcNeighborSet v u).Nonempty := by
  rcases (orientedCompletion_adj D l u v).mp hT with huv | ⟨-, -, -, ⟨hno, -⟩ | ⟨hiff, -⟩⟩
  · exact (hnuv huv).elim
  · exact (hno hne).elim
  · exact hiff.mp hne

/-- Nontrivial witness on `Fin 3` for `orientedCompletion`: on the directed path `2 → 1 → 0`,
`orientedCompletion` yields a tournament and directs the non-edge `{0, 2}` as `2 → 0` (against the
linear order `0 < 2`) because `1 ∈ D.arcNeighborSet 0 2`. -/
theorem exists_fin_three_orientedCompletion_witness :
    ∃ D : Digraph (Fin 3),
      D.IsOriented ∧ ¬ D.IsTournament ∧
        (orientedCompletion D inferInstance).IsTournament ∧
        (orientedCompletion D inferInstance).Adj 2 0 ∧
        ¬ D.Adj 2 0 ∧
        ¬ (orientedCompletion D inferInstance).Adj 0 2 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
  have hD : D.IsOriented := fun u v h1 h2 ↦ by fin_cases u <;> fin_cases v <;> simp_all [D]
  have hT : (orientedCompletion D inferInstance).IsTournament :=
    isOriented_isTournament_orientedCompletion hD inferInstance
  have h20 : (orientedCompletion D inferInstance).Adj 2 0 := by
    refine (orientedCompletion_adj D inferInstance 2 0).mpr (.inr ⟨by decide, by simp [D],
      by simp [D], .inl ⟨?_, ⟨1, mem_arcNeighborSet_iff.mpr ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩⟩⟩⟩)
    rintro ⟨w, hw⟩
    rw [mem_arcNeighborSet_iff] at hw
    fin_cases w <;> simp [D] at hw
  refine ⟨D, hD, fun hDt ↦ ?_, hT, h20, by simp [D], hT.isOriented.not_adj_symm h20⟩
  rcases hDt.adj_or_adj (by decide : (0 : Fin 3) ≠ 2) with h | h <;> simp [D] at h

/-- **Completion arc-neighborhood chromatic bound**: for a finite oriented `t`-arc-bounded digraph
`D` whose non-neighborhoods all have chromatic number at most `M`, every arc `(u, v)` of
`T = orientedCompletion D l` satisfies
`(D.induce (T.arcNeighborSet u v)).chromaticNumber ≤ 3 * M + 2 * t`. -/
theorem isOriented_chromaticNumber_induce_orientedCompletion_arcNeighborSet_le [Finite V]
    {D : Digraph V} (hD : D.IsOriented) (l : LinearOrder V) {t M : ℕ} (harc : IsArcBounded D t)
    (hnon : ∀ x : V, (D.induce (D.nonNeighborSet x)).chromaticNumber ≤ M) {u v : V}
    (hTuv : (orientedCompletion D l).Adj u v) :
    (D.induce ((orientedCompletion D l).arcNeighborSet u v)).chromaticNumber ≤ 3 * M + 2 * t := by
  let T : Digraph V := orientedCompletion D l
  have hT : T.IsTournament := isOriented_isTournament_orientedCompletion hD l
  have hDT : D ≤ T := le_orientedCompletion D l
  have harc_nat := (isArcBounded_iff_chromaticNumber hD.isLoopless).mp harc
  have hcov : T.arcNeighborSet u v ⊆
      (D.arcNeighborSet u v ∪ D.nonNeighborSet u) ∪ D.nonNeighborSet v := by
    intro w hw
    obtain ⟨hvw, hwu⟩ := mem_arcNeighborSet_iff.mp hw
    by_cases hDwu : D.Adj w u
    · by_cases hDvw : D.Adj v w
      · exact .inl (.inl (mem_arcNeighborSet_iff.mpr ⟨hDvw, hDwu⟩))
      · refine .inr (mem_nonNeighborSet_iff.mpr
          ⟨(hT.isLoopless.ne_of_adj hvw).symm, hDvw, fun hDwv ↦
            hT.isOriented.not_adj_symm hvw (hDT hDwv)⟩)
    · refine .inl (.inr (mem_nonNeighborSet_iff.mpr
        ⟨hT.isLoopless.ne_of_adj hwu, fun hDuw ↦
          hT.isOriented.not_adj_symm hwu (hDT hDuw), hDwu⟩))
  have hS1 : (D.induce (D.arcNeighborSet u v)).chromaticNumber ≤ M + 2 * t := by
    by_cases hDuv : D.Adj u v
    · exact (harc_nat hDuv).trans (by omega)
    · by_cases hne : (D.arcNeighborSet u v).Nonempty
      · obtain ⟨w, hw⟩ := orientedCompletion_non_edge_arcNeighborSet_nonempty hTuv hDuv hne
        obtain ⟨huw, hwv⟩ := mem_arcNeighborSet_iff.mp hw
        have hsub : D.arcNeighborSet u v ⊆
            (D.arcNeighborSet u w ∪ D.arcNeighborSet w v) ∪ D.nonNeighborSet w := by
          intro z hz
          obtain ⟨hvz, hzu⟩ := mem_arcNeighborSet_iff.mp hz
          have hzw_ne : z ≠ w := fun heq ↦ hD.not_adj_symm hwv (heq ▸ hvz)
          by_cases hwz : D.Adj w z
          · exact .inl (.inl (mem_arcNeighborSet_iff.mpr ⟨hwz, hzu⟩))
          · by_cases hzw : D.Adj z w
            · exact .inl (.inr (mem_arcNeighborSet_iff.mpr ⟨hvz, hzw⟩))
            · exact .inr (mem_nonNeighborSet_iff.mpr ⟨hzw_ne, hwz, hzw⟩)
        have hle := (chromaticNumber_induce_mono hD.isLoopless hsub).trans <|
          (chromaticNumber_induce_union_le hD.isLoopless _ _).trans <|
            Nat.add_le_add (chromaticNumber_induce_union_le hD.isLoopless _ _) (hnon w)
        have h1 := harc_nat huw; have h2 := harc_nat hwv
        omega
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        have : IsEmpty (∅ : Set V) := inferInstance
        simp
  have htot := (chromaticNumber_induce_mono hD.isLoopless hcov).trans <|
    (chromaticNumber_induce_union_le hD.isLoopless _ _).trans <|
      Nat.add_le_add (chromaticNumber_induce_union_le hD.isLoopless _ _) (hnon v)
  have hu := hnon u
  change (D.induce (T.arcNeighborSet u v)).chromaticNumber ≤ 3 * M + 2 * t
  omega

end OrientedCompletion

/-! ### 3. Spanning-Subdigraph Dominating–Absorbing Bound and Main Dense-Digraph Theorem -/

section DenseLocalToGlobal
variable {V : Type*}

/-- **Induced dominating–absorbing chromatic bound for spanning subdigraphs**: let `T` be a
strongly connected finite tournament, `D ≤ T`, and assume every arc-neighborhood of `T` has
`D`-chromatic number at most `d`. If `T.induce Y` admits a dominating set `S_dom` and an absorbing
set `S_abs`, then `(D.induce Y).chromaticNumber ≤ S_dom.ncard * S_abs.ncard * (5 * d + 2)`. -/
theorem isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph [Finite V]
    {T D : Digraph V} (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) (hDT : D ≤ T)
    {d : ℕ}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    {Y : Set V} {S_dom S_abs : Set Y}
    (hdom : (T.induce Y).IsDominatingSet S_dom) (habs : (T.induce Y).IsAbsorbingSet S_abs) :
    (D.induce Y).chromaticNumber ≤ S_dom.ncard * S_abs.ncard * (5 * d + 2) := by
  cases nonempty_fintype V; classical
  rcases isEmpty_or_nonempty Y with _ | _
  · simp
  · have hDloop : D.IsLoopless := hT.isLoopless.anti hDT
    let U_dom : Set V := Subtype.val '' S_dom
    let U_abs : Set V := Subtype.val '' S_abs
    have hdom_card : U_dom.ncard = S_dom.ncard :=
      Set.ncard_image_of_injective S_dom Subtype.val_injective
    have habs_card : U_abs.ncard = S_abs.ncard :=
      Set.ncard_image_of_injective S_abs Subtype.val_injective
    have hdom_pos : 1 ≤ S_dom.ncard :=
      (Set.ncard_pos (Set.toFinite S_dom)).mpr (Digraph.IsDominatingSet.nonempty_of_nonempty hdom)
    have habs_pos : 1 ≤ S_abs.ncard :=
      (Set.ncard_pos (Set.toFinite S_abs)).mpr
        (Digraph.IsDominatingSet.nonempty_of_nonempty
          (isAbsorbingSet_iff_isDominatingSet_reverse.mp habs))
    let I : Finset (V × V) := U_abs.toFinset ×ˢ U_dom.toFinset
    have hcov : Y ⊆ (U_dom ∪ U_abs) ∪
        ⋃ q ∈ I, (T.inNeighborSet q.1 ∩ T.outNeighborSet q.2) := by
      intro y hy
      by_cases hyd : (⟨y, hy⟩ : Y) ∈ S_dom
      · exact .inl (.inl ⟨⟨y, hy⟩, hyd, rfl⟩)
      by_cases hya : (⟨y, hy⟩ : Y) ∈ S_abs
      · exact .inl (.inr ⟨⟨y, hy⟩, hya, rfl⟩)
      obtain ⟨v, hv, hvy⟩ := hdom ⟨y, hy⟩ hyd
      obtain ⟨u, hu, hyu⟩ := habs ⟨y, hy⟩ hya
      refine .inr (Set.mem_iUnion₂.mpr ⟨(u.1, v.1), Finset.mem_product.mpr
        ⟨Set.mem_toFinset.mpr ⟨u, hu, rfl⟩, Set.mem_toFinset.mpr ⟨v, hv, rfl⟩⟩,
        mem_inNeighborSet_iff.mpr (induce_adj.mp hyu),
        mem_outNeighborSet_iff.mpr (induce_adj.mp hvy)⟩)
    have hsum : (D.induce (⋃ q ∈ I, (T.inNeighborSet q.1 ∩ T.outNeighborSet q.2))
        ).chromaticNumber ≤ S_dom.ncard * S_abs.ncard * (5 * d) := by
      calc (D.induce (⋃ q ∈ I, (T.inNeighborSet q.1 ∩ T.outNeighborSet q.2))).chromaticNumber
          ≤ ∑ q ∈ I, (D.induce (T.inNeighborSet q.1 ∩ T.outNeighborSet q.2)).chromaticNumber :=
            chromaticNumber_induce_biUnion_le I hDloop _
        _ ≤ ∑ _q ∈ I, (5 * d) :=
            Finset.sum_le_sum fun q _ ↦
              isTournament_chromaticNumber_induce_in_inter_out_le_five_mul hT hT_sc hDT harc q.1 q.2
        _ = S_dom.ncard * S_abs.ncard * (5 * d) := by
            simp only [Finset.sum_const, smul_eq_mul, I, Finset.card_product,
              ← Set.ncard_eq_toFinset_card', hdom_card, habs_card]
            ring
    have htot := (chromaticNumber_induce_mono hDloop hcov).trans <|
      (chromaticNumber_induce_union_le hDloop _ _).trans <|
        Nat.add_le_add ((chromaticNumber_induce_union_le hDloop _ _).trans <|
          Nat.add_le_add ((chromaticNumber_induce_le_ncard hDloop U_dom).trans_eq hdom_card)
            ((chromaticNumber_induce_le_ncard hDloop U_abs).trans_eq habs_card)) hsum
    nlinarith

/-- **Global dominating–absorbing chromatic bound for spanning subdigraphs**: let `T` be a
strongly connected finite tournament, `D ≤ T`, and assume every arc-neighborhood of `T` has
`D`-chromatic number at most `d`. If `T` has a dominating set `S_dom` and an absorbing set
`S_abs`, then `D.chromaticNumber ≤ S_dom.ncard * S_abs.ncard * (5 * d + 2)`. -/
theorem isTournament_chromaticNumber_le_of_dom_absorb_subdigraph [Finite V]
    {T D : Digraph V} (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) (hDT : D ≤ T)
    {d : ℕ}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    {S_dom S_abs : Set V} (hdom : T.IsDominatingSet S_dom) (habs : T.IsAbsorbingSet S_abs) :
    D.chromaticNumber ≤ S_dom.ncard * S_abs.ncard * (5 * d + 2) := by
  let S_dom' : Set (Set.univ : Set V) := Subtype.val ⁻¹' S_dom
  let S_abs' : Set (Set.univ : Set V) := Subtype.val ⁻¹' S_abs
  have hdom' : (T.induce Set.univ).IsDominatingSet S_dom' := fun v hv ↦
    let ⟨u, hu, huv⟩ := hdom v.1 hv; ⟨⟨u, trivial⟩, hu, induce_adj.mpr huv⟩
  have habs' : (T.induce Set.univ).IsAbsorbingSet S_abs' := fun v hv ↦
    let ⟨u, hu, hvu⟩ := habs v.1 hv; ⟨⟨u, trivial⟩, hu, induce_adj.mpr hvu⟩
  have hc_dom : S_dom'.ncard = S_dom.ncard := by
    rw [← Set.ncard_image_of_injective S_dom' Subtype.val_injective]
    congr 1; exact Set.image_preimage_eq_iff.mpr (by simp)
  have hc_abs : S_abs'.ncard = S_abs.ncard := by
    rw [← Set.ncard_image_of_injective S_abs' Subtype.val_injective]
    congr 1; exact Set.image_preimage_eq_iff.mpr (by simp)
  rw [← (isoInduceUniv D).chromaticNumber_eq, ← hc_dom, ← hc_abs]
  exact isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph hT hT_sc hDT harc hdom'
    habs'

/-- Explicit computable global chromatic-number bound for finite `t`-arc-bounded oriented digraphs
with independence number at most `α`. -/
def denseArcBound (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => tournamentArcBound t
  | α + 2 =>
    let prev := denseArcBound t (α + 1)
    let d := 3 * prev + 2 * t
    2 * ((1 + (domClusterK (α + 2) (d + 1)) ^ 2) * (5 * d + 2) +
      domClusterL (α + 2) (d + 1) * (d + 1))

@[simp] theorem denseArcBound_zero (t : ℕ) : denseArcBound t 0 = 0 := rfl

@[simp] theorem denseArcBound_one (t : ℕ) : denseArcBound t 1 = tournamentArcBound t := rfl

theorem denseArcBound_add_two (t α : ℕ) :
    denseArcBound t (α + 2) =
      let prev := denseArcBound t (α + 1)
      let d := 3 * prev + 2 * t
      2 * ((1 + (domClusterK (α + 2) (d + 1)) ^ 2) * (5 * d + 2) +
        domClusterL (α + 2) (d + 1) * (d + 1)) := rfl

private lemma chromaticNumber_induce_betweenSet_le_of_isStronglyConnected [Finite V]
    {T D : Digraph V} (hT : T.IsTournament) (hDT : D ≤ T) {S : Set V}
    (hS_sc : (T.induce S).IsStronglyConnected) {d : ℕ}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d) :
    (D.induce (betweenSet T S)).chromaticNumber ≤ S.ncard * d := by
  rcases Nat.lt_or_ge S.ncard 3 with hlt | hge
  · interval_cases hcard : S.ncard
    · have hS0 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hcard
      have hbet : betweenSet T S = ∅ := by
        ext v; simp [hS0, mem_betweenSet_iff]
      rw [hbet]; have : IsEmpty (∅ : Set V) := inferInstance; simp
    · obtain ⟨s₀, rfl⟩ := Set.ncard_eq_one.mp hcard
      have hbet : betweenSet T ({s₀} : Set V) = ∅ := by
        ext v
        simp only [mem_betweenSet_iff, Set.mem_singleton_iff, exists_eq_left,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ h1 h2 ↦ hT.isOriented.not_adj_symm h1 h2
      rw [hbet]; have : IsEmpty (∅ : Set V) := inferInstance; simp
    · exfalso
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard
      have hno_two : ∀ x y : ({a, b} : Set V), x ≠ y → T.Adj x.1 y.1 → False := by
        intro x y hne hxy
        rcases ReflTransGen.cases_head (hS_sc y x) with heq | ⟨z, hyz, -⟩
        · exact hne heq.symm
        · have hyz' : T.Adj y.1 z.1 := induce_adj.mp hyz
          have hzx : z.1 = x.1 ∨ z.1 = y.1 := by
            rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;> rcases z.2 with hz | hz
            all_goals first
              | exact (hne (Subtype.ext (hx.trans hy.symm))).elim
              | exact .inl (hz.trans hx.symm)
              | exact .inr (hz.trans hy.symm)
          rcases hzx with hzx | hzy
          · exact hT.isOriented.not_adj_symm hxy (hzx ▸ hyz')
          · exact hT.isLoopless.not_adj_self y.1 (hzy ▸ hyz')
      rcases hT.adj_or_adj hab with hab' | hba'
      · exact hno_two ⟨a, .inl rfl⟩ ⟨b, .inr rfl⟩ (fun h ↦ hab (congrArg Subtype.val h)) hab'
      · exact hno_two ⟨b, .inr rfl⟩ ⟨a, .inl rfl⟩ (fun h ↦ hab (congrArg Subtype.val h).symm) hba'
  · exact isTournament_chromaticNumber_induce_betweenSet_le hT hDT hS_sc hge harc

private lemma inNeighborSet_chromaticNumber_le_of_maximal_jewel [Finite V]
    {T D : Digraph V} (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) (hDT : D ≤ T)
    {β d : ℕ} (hDα : D.indepNum ≤ β)
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    {S : Set V} (hS : D.IsCluster (d + 1) (domClusterL β (d + 1)) S)
    (hmax : ¬ ∃ C : Set V, C ⊆ {w | w ∉ S ∧ ∀ x ∈ S, T.Adj w x} ∧
      D.IsCluster (d + 1) (domClusterL β (d + 1)) C) {v : V} (hv : v ∈ S) :
    (D.induce (T.inNeighborSet v)).chromaticNumber ≤
      (domClusterK β (d + 1)) ^ 2 * (5 * d + 2) + domClusterL β (d + 1) * (d + 1) := by
  have hD : D.IsOriented := hT.isOriented.anti hDT
  let Y : Set V := {w | w ∉ S ∧ ∀ x ∈ S, T.Adj w x}
  have hsub : T.inNeighborSet v ⊆ (S ∪ betweenSet T S) ∪ Y := by
    intro w hw; rw [mem_inNeighborSet_iff] at hw
    by_cases hwS : w ∈ S
    · exact .inl (.inl hwS)
    by_cases hex : ∃ x ∈ S, T.Adj x w
    · exact .inl (.inr (mem_betweenSet_iff.mpr ⟨hwS, hex, ⟨v, hv, hw⟩⟩))
    · push Not at hex
      exact .inr ⟨hwS, fun x hx ↦
        (hT.adj_iff_not_adj (show w ≠ x from fun heq ↦ hwS (heq ▸ hx))).mpr (hex x hx)⟩
  have hS_chi : (D.induce S).chromaticNumber ≤ domClusterL β (d + 1) :=
    (chromaticNumber_induce_le_ncard hD.isLoopless S).trans hS.2.2.1
  have hS_T_sc : (T.induce S).IsStronglyConnected := fun x y ↦
    ReflTransGen.mono (fun _ _ h ↦ induce_adj.mpr (hDT (induce_adj.mp h))) x y (hS.2.2.2 x y)
  have hbet_chi : (D.induce (betweenSet T S)).chromaticNumber ≤ domClusterL β (d + 1) * d :=
    (chromaticNumber_induce_betweenSet_le_of_isStronglyConnected hT hDT hS_T_sc harc).trans
      (Nat.mul_le_mul_right d hS.2.2.1)
  have hY_no : ¬ ∃ C' : Set Y, (D.induce Y).IsCluster (d + 1) (domClusterL β (d + 1)) C' :=
    fun ⟨C', hC'⟩ ↦ hmax ⟨Subtype.val '' C', fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, hC'.induce_image⟩
  have hY_dom_abs := (exists_dom_and_absorb_le_or_isCluster (hD.induce Y)
    ((indepNum_induce_le D Y).trans hDα) (k := d + 1)).resolve_right hY_no
  obtain ⟨S_dom, S_abs, hdom, habs, hdom_c, habs_c⟩ := hY_dom_abs
  have hDTY : D.induce Y ≤ T.induce Y := fun _ _ h ↦ induce_adj.mpr (hDT (induce_adj.mp h))
  have hY_chi : (D.induce Y).chromaticNumber ≤ (domClusterK β (d + 1)) ^ 2 * (5 * d + 2) := by
    have hle := isTournament_chromaticNumber_induce_le_of_dom_absorb_subdigraph hT hT_sc hDT harc
      (hdom.of_le hDTY) (habs.of_le hDTY)
    have hmul : S_dom.ncard * S_abs.ncard ≤ (domClusterK β (d + 1)) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hdom_c habs_c
    exact hle.trans (Nat.mul_le_mul_right _ hmul)
  have htot := (chromaticNumber_induce_mono hD.isLoopless hsub).trans <|
    (chromaticNumber_induce_union_le hD.isLoopless _ _).trans <|
      Nat.add_le_add_right (chromaticNumber_induce_union_le hD.isLoopless _ _) _
  nlinarith

private lemma chromaticNumber_le_denseArcBound_aux (t : ℕ) :
    ∀ (α : ℕ) {V : Type u} [Finite V] {D : Digraph V},
      D.IsOriented → D.indepNum ≤ α → IsArcBounded D t → D.chromaticNumber ≤ denseArcBound t α
  | 0, V, _, D, _, hα, _ => by
    have : IsEmpty V := isEmpty_of_indepNum_eq_zero (Nat.eq_zero_of_le_zero hα)
    simp
  | 1, V, _, D, hD, hα, harc => by
    rw [denseArcBound_one]
    have hT := isTournament_of_isOriented_of_indepNum_le_one hD hα
    exact isTournament_chromaticNumber_le_tournamentArcBound hT harc
  | α + 2, V, _, D, hD, hα, harc => by
    rcases isEmpty_or_nonempty V with _ | _
    · simp
    · obtain ⟨C, hCchi⟩ := exists_scc_chromaticNumber_eq hD.isLoopless
      let DC := D.induce C.carrier
      have hDC : DC.IsOriented := hD.induce C.carrier
      have hDC_sc : DC.IsStronglyConnected := isStronglyConnected_induce_scc C
      have hDC_α : DC.indepNum ≤ α + 2 := (indepNum_induce_le D C.carrier).trans hα
      have hDC_arc : IsArcBounded DC t := harc.induce C.carrier
      rw [← hCchi]
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C.carrier
      let l : LinearOrder C.carrier := LinearOrder.lift' e e.injective
      let T : Digraph C.carrier := orientedCompletion DC l
      have hT : T.IsTournament := isOriented_isTournament_orientedCompletion hDC l
      have hDT : DC ≤ T := le_orientedCompletion DC l
      have hT_sc : T.IsStronglyConnected := fun x y ↦
        ReflTransGen.mono (fun _ _ h ↦ hDT h) x y (hDC_sc x y)
      let prev := denseArcBound t (α + 1)
      let d := 3 * prev + 2 * t
      have hnon : ∀ x : C.carrier, (DC.induce (DC.nonNeighborSet x)).chromaticNumber ≤ prev := by
        intro x
        have hαx : (DC.induce (DC.nonNeighborSet x)).indepNum ≤ α + 1 :=
          (indepNum_induce_nonNeighborSet_le_sub_one DC x).trans (by omega)
        exact chromaticNumber_le_denseArcBound_aux t (α + 1) (hDC.induce _) hαx (hDC_arc.induce _)
      have hT_arc : ∀ ⦃x y : C.carrier⦄, T.Adj x y →
          (DC.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d := fun _ _ hxy ↦
        isOriented_chromaticNumber_induce_orientedCompletion_arcNeighborSet_le hDC l hDC_arc hnon
          hxy
      let K := domClusterK (α + 2) (d + 1)
      let L := domClusterL (α + 2) (d + 1)
      rw [denseArcBound_add_two]
      change DC.chromaticNumber ≤ 2 * ((1 + K ^ 2) * (5 * d + 2) + L * (d + 1))
      by_cases hjewel : ∃ S : Set C.carrier, DC.IsCluster (d + 1) L S
      · obtain ⟨p, hp, X, hX, hmax_left, hmax_right⟩ :=
          IsJewelChain.exists_maximal_of_exists_isCluster hT hDT hT_arc hjewel
        obtain ⟨v, hv⟩ := (hX.1 ⟨0, hp⟩).nonempty_of_pos (Nat.succ_pos d)
        obtain ⟨u, hu⟩ := (hX.1 ⟨p - 1, by omega⟩).nonempty_of_pos (Nat.succ_pos d)
        have hv_bound : (DC.induce (T.inNeighborSet v)).chromaticNumber ≤
            K ^ 2 * (5 * d + 2) + L * (d + 1) :=
          inNeighborSet_chromaticNumber_le_of_maximal_jewel hT hT_sc hDT hDC_α hT_arc
            (hX.1 ⟨0, hp⟩) hmax_left hv
        have hu_bound : (DC.induce (T.outNeighborSet u)).chromaticNumber ≤
            K ^ 2 * (5 * d + 2) + L * (d + 1) := by
          have harc_rev : ∀ ⦃x y : C.carrier⦄, T.reverse.Adj x y →
              (DC.reverse.induce (T.reverse.arcNeighborSet x y)).chromaticNumber ≤ d := by
            intro x y hxy
            rw [arcNeighborSet_reverse, ← reverse_induce, chromaticNumber_reverse]
            exact hT_arc ((reverse_adj T x y).mp hxy)
          have hrev := inNeighborSet_chromaticNumber_le_of_maximal_jewel
            (isTournament_reverse_iff.mpr hT) (isStronglyConnected_reverse_iff.mpr hT_sc)
            (reverse_mono hDT) (by simpa using hDC_α) harc_rev
            (isCluster_reverse_iff.mpr (hX.1 ⟨p - 1, by omega⟩))
            (by simpa only [reverse_adj, isCluster_reverse_iff] using hmax_right) hu
          rwa [inNeighborSet_reverse, ← reverse_induce, chromaticNumber_reverse] at hrev
        have hcov : (Set.univ : Set C.carrier) ⊆
            ((T.outNeighborSet u ∪ T.inNeighborSet v) ∪
              (T.inNeighborSet u ∩ T.outNeighborSet v)) ∪ {u, v} := by
          intro w _
          by_cases hwu : w = u
          · exact .inr (.inl hwu)
          by_cases hwv : w = v
          · exact .inr (.inr hwv)
          by_cases huw : T.Adj u w
          · exact .inl (.inl (.inl (mem_outNeighborSet_iff.mpr huw)))
          by_cases hwv_adj : T.Adj w v
          · exact .inl (.inl (.inr (mem_inNeighborSet_iff.mpr hwv_adj)))
          exact .inl (.inr ⟨mem_inNeighborSet_iff.mpr ((hT.adj_iff_not_adj hwu).mpr huw),
            mem_outNeighborSet_iff.mpr ((hT.adj_iff_not_adj (Ne.symm hwv)).mpr hwv_adj)⟩)
        have hpair : (DC.induce ({u, v} : Set C.carrier)).chromaticNumber ≤ 2 :=
          (chromaticNumber_induce_le_ncard hDC.isLoopless _).trans
            ((Set.ncard_insert_le u {v}).trans (by simp))
        have hmid : (DC.induce (T.inNeighborSet u ∩ T.outNeighborSet v)).chromaticNumber ≤ 5 * d :=
          isTournament_chromaticNumber_induce_in_inter_out_le_five_mul hT hT_sc hDT hT_arc u v
        have htot : DC.chromaticNumber ≤
            (DC.induce (T.outNeighborSet u)).chromaticNumber +
            (DC.induce (T.inNeighborSet v)).chromaticNumber +
            (DC.induce (T.inNeighborSet u ∩ T.outNeighborSet v)).chromaticNumber +
            (DC.induce ({u, v} : Set C.carrier)).chromaticNumber :=
          (isoInduceUniv DC).chromaticNumber_eq.symm.trans_le <|
            (chromaticNumber_induce_mono hDC.isLoopless hcov).trans <|
              (chromaticNumber_induce_union_le hDC.isLoopless _ _).trans <|
                Nat.add_le_add_right ((chromaticNumber_induce_union_le hDC.isLoopless _ _).trans
                  (Nat.add_le_add_right (chromaticNumber_induce_union_le hDC.isLoopless _ _) _)) _
        nlinarith
      · have hdom_abs :=
          (exists_dom_and_absorb_le_or_isCluster hDC hDC_α (k := d + 1)).resolve_right hjewel
        obtain ⟨S_dom, S_abs, hdom, habs, hdom_c, habs_c⟩ := hdom_abs
        have hle := isTournament_chromaticNumber_le_of_dom_absorb_subdigraph hT hT_sc hDT hT_arc
          (hdom.of_le hDT) (habs.of_le hDT)
        have hmul : S_dom.ncard * S_abs.ncard ≤ K ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hdom_c habs_c
        have hle' := hle.trans (Nat.mul_le_mul_right _ hmul)
        nlinarith

/-- **Arc local-to-global theorem for dense oriented digraphs (explicit bound)**: every finite
`t`-arc-bounded oriented digraph `D` with `D.indepNum ≤ α` satisfies
`D.chromaticNumber ≤ denseArcBound t α`. -/
theorem isOriented_chromaticNumber_le_denseArcBound [Finite V] {D : Digraph V}
    (hD : D.IsOriented) {t α : ℕ} (hα : D.indepNum ≤ α) (harc : IsArcBounded D t) :
    D.chromaticNumber ≤ denseArcBound t α :=
  chromaticNumber_le_denseArcBound_aux t α hD hα harc

/-- **Arc local-to-global theorem for dense oriented digraphs**: there exists
`dense : ℕ → ℕ → ℕ` such that every finite `t`-arc-bounded oriented digraph `D` with
`D.indepNum ≤ α` satisfies `D.chromaticNumber ≤ dense t α`. -/
theorem exists_chromaticNumber_bound_of_isArcBounded_indepNum_le :
    ∃ dense : ℕ → ℕ → ℕ, ∀ (t α : ℕ) {V : Type u} [Finite V] {D : Digraph V},
      D.IsOriented → D.indepNum ≤ α → IsArcBounded D t → D.chromaticNumber ≤ dense t α :=
  ⟨denseArcBound, fun _ _ _ _ _ hD hα harc ↦
    isOriented_chromaticNumber_le_denseArcBound hD hα harc⟩

end DenseLocalToGlobal

end Papers.arxiv_2307_04446
