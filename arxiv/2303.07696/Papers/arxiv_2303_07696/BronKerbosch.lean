module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07696.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Bron–Kerbosch and Modified Bron–Kerbosch Enumeration (`arXiv:2303.07696`)

This module formalizes both enumeration algorithms from Section 2 of
*Convex Covering Using Collections of Convex Polygons and Set Cover* (`arXiv:2303.07696`,
`main.tex` lines 119–178):

* **Listing 1 (, lines 128–142)**: the classic Bron–Kerbosch algorithm
  `bronKerbosch` for enumerating all maximal cliques of a finite simple graph.
* **Listing 2 (, lines 156–178)**: the modified Bron–Kerbosch algorithm
  `modifiedBronKerbosch` (including the `X ∩ conv(R) ≠ ∅` pruning check on lines 161–162) for
  enumerating all `S`-maximal convex polygons inside a planar region `P` (with or without
  holes).

## Main definitions

* `Papers.arxiv_2303_07696.bronKerboschAux` and `Papers.arxiv_2303_07696.bronKerbosch`:
  Listing 1 recursive maximal-clique enumeration.
* `Papers.arxiv_2303_07696.modifiedBronKerboschSetsAux`,
  `Papers.arxiv_2303_07696.modifiedBronKerboschUnprunedSetsAux`,
  `Papers.arxiv_2303_07696.modifiedBronKerboschAux`,
  `Papers.arxiv_2303_07696.modifiedBronKerbosch`, and
  `Papers.arxiv_2303_07696.modifiedBronKerboschUnpruned`: Listing 2 enumeration of
  `S`-maximal convex polygons, with and without the `X ∩ conv(R) ≠ ∅` pruning guard.

## Main results

* `Papers.arxiv_2303_07696.mem_bronKerbosch_iff` and
  `Papers.arxiv_2303_07696.nodup_bronKerbosch`: Listing 1 enumerates all maximal cliques of
  `G`, each exactly once.
* `Papers.arxiv_2303_07696.mem_modifiedBronKerbosch_iff` and
  `Papers.arxiv_2303_07696.nodup_modifiedBronKerbosch`: Listing 2 enumerates all
  `S`-maximal convex polygons in `P`, each exactly once.
* `Papers.arxiv_2303_07696.modifiedBronKerbosch_eq_unpruned`: the pruning check
  `if X ∩ conv(R) ≠ ∅ then return` (`main.tex` lines 161–162) produces the exact same output
  list as the unpruned algorithm.
-/

public section

namespace Papers.arxiv_2303_07696

open Set

/-! ### Listing 1: Classic Bron–Kerbosch Algorithm -/

section ClassicBronKerbosch

variable {V : Type*} [DecidableEq V]

/-- Recursive helper implementing Listing 1 (, `main.tex` lines 129–141):
given current clique `R`, candidate list `S`, and exclusion set `X`, enumerates all maximal
cliques `K` of `G` with `R ⊆ K ⊆ R ∪ S` and `K ∩ X = ∅`. -/
def bronKerboschAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) : List V → Finset V → List (Finset V)
  | [], X => if X = ∅ then [R] else []
  | v :: tail, X =>
    let S' := tail.filter (fun u ↦ G.Adj v u)
    let X' := X.filter (fun u ↦ G.Adj v u)
    bronKerboschAux G (insert v R) S' X' ++ bronKerboschAux G R tail (insert v X)
termination_by S => S.length
decreasing_by
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))
  · exact Nat.lt_succ_self _

/-- Top-level Listing 1 Bron–Kerbosch algorithm starting from `R = ∅`, candidate vertex order
`order`, and `X = ∅`. -/
def bronKerbosch (G : SimpleGraph V) [DecidableRel G.Adj] (order : List V) : List (Finset V) :=
  bronKerboschAux G ∅ order ∅

omit [DecidableEq V] in
private lemma maximal_isClique_iff_adj {G : SimpleGraph V} {K : Finset V} :
    Maximal G.IsClique (K : Set V) ↔
      G.IsClique (K : Set V) ∧ ∀ u : V, u ∉ K → ∃ r ∈ K, ¬ G.Adj u r := by
  classical
  rw [SimpleGraph.isMaximalClique_iff]
  constructor
  · intro ⟨hK, hmax⟩
    refine ⟨hK, fun u hu ↦ ?_⟩
    by_contra h
    push Not at h
    have hins : G.IsClique ((insert u K : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      intro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | haK <;>
        rcases mem_insert_iff.mp hb with rfl | hbK
      · exact (hab rfl).elim
      · exact h b hbK
      · exact (h a haK).symm
      · exact hK haK hbK hab
    have hsub : ((insert u K : Finset V) : Set V) ⊆ (K : Set V) :=
      hmax _ hins (by exact_mod_cast Finset.subset_insert u K)
    exact hu (by exact_mod_cast hsub (by simp))
  · intro ⟨hK, hno⟩
    refine ⟨hK, fun T hT hKT x hxT ↦ ?_⟩
    by_contra hxK
    rcases hno x hxK with ⟨r, hrK, hnr⟩
    have hrT : r ∈ T := hKT hrK
    have hxr : x ≠ r := fun heq ↦ hxK (heq ▸ hrK)
    exact hnr (hT hxT hrT hxr)

private lemma bronKerboschAux_spec (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (n : ℕ) (S : List V), S.length ≤ n →
    ∀ (R X : Finset V),
      S.Nodup →
      Disjoint R S.toFinset →
      Disjoint R X →
      Disjoint S.toFinset X →
      G.IsClique (R : Set V) →
      (∀ u : V, u ∈ S.toFinset ∪ X ↔ u ∉ R ∧ ∀ r ∈ R, G.Adj u r) →
      (∀ K : Finset V, K ∈ bronKerboschAux G R S X ↔
        Maximal G.IsClique (K : Set V) ∧ R ⊆ K ∧ K ⊆ R ∪ S.toFinset ∧ Disjoint K X) ∧
      (bronKerboschAux G R S X).Nodup := by
  intro n
  induction n with
  | zero =>
      intro S hlen R X _ _ _ _ hR hSX_eq
      cases S with
      | nil =>
          simp only [bronKerboschAux, List.toFinset_nil, Finset.union_empty]
          constructor
          · intro K
            by_cases hX : X = ∅
            · subst hX
              simp only [↓reduceIte, List.mem_singleton, Finset.disjoint_empty_right, and_true]
              have hmaxR : Maximal G.IsClique (R : Set V) := by
                rw [maximal_isClique_iff_adj]
                refine ⟨hR, fun u hu ↦ ?_⟩
                by_contra hall
                push Not at hall
                have := (hSX_eq u).mpr ⟨hu, hall⟩
                simp at this
              constructor
              · rintro rfl; exact ⟨hmaxR, Subset.rfl, Subset.rfl⟩
              · rintro ⟨_, hRK, hKR⟩; exact Finset.Subset.antisymm hKR hRK
            · simp only [hX, ↓reduceIte, List.not_mem_nil, false_iff]
              rintro ⟨hmaxK, hRK, hKR, _⟩
              have hEq : K = R := Finset.Subset.antisymm hKR hRK
              subst hEq
              obtain ⟨x, hxX⟩ := Finset.nonempty_iff_ne_empty.mpr hX
              have hx := (hSX_eq x).mp (by simp [hxX])
              obtain ⟨r, hrR, hnr⟩ := (maximal_isClique_iff_adj.mp hmaxK).2 x hx.1
              exact hnr (hx.2 r hrR)
          · split_ifs <;> simp
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro S hlen R X hS_nodup hRS hRX hSX hR hSX_eq
      cases S with
      | nil =>
          exact ih [] (Nat.zero_le m) R X hS_nodup hRS hRX hSX hR hSX_eq
      | cons v tail =>
          have htail_len : tail.length ≤ m := Nat.le_of_succ_le_succ hlen
          have hv_not_tail : v ∉ tail := (List.nodup_cons.mp hS_nodup).1
          have htail_nodup : tail.Nodup := (List.nodup_cons.mp hS_nodup).2
          have hv_mem_S : v ∈ (v :: tail).toFinset := by simp
          have hv_info : v ∉ R ∧ ∀ r ∈ R, G.Adj v r :=
            (hSX_eq v).mp (Finset.mem_union_left X hv_mem_S)
          have hv_not_X : v ∉ X := Finset.disjoint_left.mp hSX hv_mem_S
          let S' := tail.filter (fun u ↦ G.Adj v u)
          let X' := X.filter (fun u ↦ G.Adj v u)
          have hS'_len : S'.length ≤ m :=
            le_trans (List.length_filter_le _ _) htail_len
          have hS'_nodup : S'.Nodup := htail_nodup.filter _
          have hR'_clique : G.IsClique ((insert v R : Finset V) : Set V) := by
            rw [Finset.coe_insert]
            intro a ha b hb hab
            rcases mem_insert_iff.mp ha with rfl | haR <;>
              rcases mem_insert_iff.mp hb with rfl | hbR
            · exact (hab rfl).elim
            · exact hv_info.2 b hbR
            · exact (hv_info.2 a haR).symm
            · exact hR haR hbR hab
          have hRS' : Disjoint (insert v R) S'.toFinset := by
            rw [Finset.disjoint_left]
            intro a ha haS'
            have haS'1 : a ∈ tail ∧ G.Adj v a := by
              simpa [S'] using haS'
            rcases Finset.mem_insert.mp ha with rfl | haR
            · exact hv_not_tail haS'1.1
            · exact Finset.disjoint_left.mp hRS haR (by simp [haS'1.1])
          have hRX' : Disjoint (insert v R) X' := by
            rw [Finset.disjoint_left]
            intro a ha haX'
            have haX'1 : a ∈ X ∧ G.Adj v a := by
              simpa [X'] using haX'
            rcases Finset.mem_insert.mp ha with rfl | haR
            · exact hv_not_X haX'1.1
            · exact Finset.disjoint_left.mp hRX haR haX'1.1
          have hS'X' : Disjoint S'.toFinset X' := by
            rw [Finset.disjoint_left]
            intro a haS' haX'
            have ha1 : a ∈ tail := (by simpa [S'] using haS' : a ∈ tail ∧ G.Adj v a).1
            have ha2 : a ∈ X := (Finset.mem_filter.mp haX').1
            exact Finset.disjoint_left.mp hSX (by simp [ha1]) ha2
          have hS'X'_eq : ∀ u : V, u ∈ S'.toFinset ∪ X' ↔
              u ∉ insert v R ∧ ∀ r ∈ insert v R, G.Adj u r := by
            intro u
            simp only [S', X', Finset.mem_union, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_insert, not_or, forall_eq_or_imp]
            constructor
            · rintro (⟨hut, huv⟩ | ⟨huX, huv⟩)
              · have huSX : u ∈ (v :: tail).toFinset ∪ X := by simp [hut]
                have huInfo := (hSX_eq u).mp huSX
                exact ⟨⟨huv.ne.symm, huInfo.1⟩, huv.symm, huInfo.2⟩
              · have huSX : u ∈ (v :: tail).toFinset ∪ X := Finset.mem_union_right _ huX
                have huInfo := (hSX_eq u).mp huSX
                exact ⟨⟨huv.ne.symm, huInfo.1⟩, huv.symm, huInfo.2⟩
            · rintro ⟨⟨huv_ne, huR⟩, huv, huAdj⟩
              have huSX := (hSX_eq u).mpr ⟨huR, huAdj⟩
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                List.mem_toFinset] at huSX
              rcases huSX with (rfl | hut) | huX
              · exact (huv_ne rfl).elim
              · exact Or.inl ⟨hut, huv.symm⟩
              · exact Or.inr ⟨huX, huv.symm⟩
          have hleft := ih S' hS'_len (insert v R) X' hS'_nodup hRS' hRX' hS'X' hR'_clique hS'X'_eq
          have hR_tail : Disjoint R tail.toFinset :=
            hRS.mono_right (by intro a ha; simp [List.mem_toFinset.mp ha])
          have hR_Xins : Disjoint R (insert v X) := by
            rw [Finset.disjoint_insert_right]
            exact ⟨hv_info.1, hRX⟩
          have htail_Xins : Disjoint tail.toFinset (insert v X) := by
            rw [Finset.disjoint_insert_right]
            refine ⟨by simpa using hv_not_tail, ?_⟩
            exact hSX.mono_left (by intro a ha; simp [List.mem_toFinset.mp ha])
          have htail_eq : ∀ u : V, u ∈ tail.toFinset ∪ insert v X ↔
              u ∉ R ∧ ∀ r ∈ R, G.Adj u r := by
            intro u
            rw [← hSX_eq u]
            simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
            tauto
          have hright := ih tail htail_len R (insert v X) htail_nodup hR_tail hR_Xins
            htail_Xins hR htail_eq
          have hunfold : bronKerboschAux G R (v :: tail) X =
              bronKerboschAux G (insert v R) S' X' ++ bronKerboschAux G R tail (insert v X) := by
            rw [bronKerboschAux]
          rw [hunfold]
          constructor
          · intro K
            rw [List.mem_append, hleft.1 K, hright.1 K]
            constructor
            · rintro (⟨hmaxK, hinsK, hKS', hKX'⟩ | ⟨hmaxK, hRK, hKtail, hKXins⟩)
              · refine ⟨hmaxK, (Finset.subset_insert v R).trans hinsK, ?_, ?_⟩
                · intro a haK
                  have ha := hKS' haK
                  simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
                    List.mem_filter, decide_eq_true_eq, List.toFinset_cons] at ha ⊢
                  rcases ha with (rfl | haR) | ⟨hatail, _⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl haR
                  · exact Or.inr (Or.inr hatail)
                · rw [Finset.disjoint_left]
                  intro x hxK hxX
                  have hvK : v ∈ K := hinsK (Finset.mem_insert_self v R)
                  have hvx : v ≠ x := fun heq ↦ hv_not_X (heq ▸ hxX)
                  have hadj : G.Adj v x := hmaxK.1 hvK hxK hvx
                  exact Finset.disjoint_left.mp hKX' hxK (Finset.mem_filter.mpr ⟨hxX, hadj⟩)
              · refine ⟨hmaxK, hRK, ?_, hKXins.mono_right (Finset.subset_insert v X)⟩
                intro a haK
                have ha := hKtail haK
                simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                  List.mem_toFinset] at ha ⊢
                rcases ha with haR | hatail
                · exact Or.inl haR
                · exact Or.inr (Or.inr hatail)
            · intro ⟨hmaxK, hRK, hKS, hKX⟩
              by_cases hvK : v ∈ K
              · left
                refine ⟨hmaxK, Finset.insert_subset hvK hRK, ?_,
                  hKX.mono_right (Finset.filter_subset _ _)⟩
                intro a haK
                by_cases hav : a = v
                · simp [hav]
                · by_cases haR : a ∈ R
                  · simp [haR]
                  · have ha := hKS haK
                    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                      List.mem_toFinset] at ha
                    rcases ha with haR' | rfl | hatail
                    · exact (haR haR').elim
                    · exact (hav rfl).elim
                    · have hadj : G.Adj v a := hmaxK.1 hvK haK (Ne.symm hav)
                      simp [S', hatail, hadj]
              · right
                refine ⟨hmaxK, hRK, ?_, Finset.disjoint_insert_right.mpr ⟨hvK, hKX⟩⟩
                intro a haK
                have ha := hKS haK
                simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                  List.mem_toFinset] at ha ⊢
                rcases ha with haR | rfl | hatail
                · exact Or.inl haR
                · exact (hvK haK).elim
                · exact Or.inr hatail
          · rw [List.nodup_append]
            refine ⟨hleft.2, hright.2, fun K₁ hKL K₂ hKR heq ↦ ?_⟩
            subst heq
            have hvL : v ∈ K₁ := ((hleft.1 K₁).mp hKL).2.1 (Finset.mem_insert_self v R)
            have hvR : v ∉ K₁ :=
              Finset.disjoint_right.mp ((hright.1 K₁).mp hKR).2.2.2 (Finset.mem_insert_self v X)
            exact hvR hvL

/-- **Correctness of Listing 1 (, `main.tex` lines 128–142)**:
given any duplicate-free enumeration `order` of all vertices of a finite simple graph `G`,
a vertex subset `K` is reported by `bronKerbosch G order` if and only if `K` is a maximal
clique of `G`. -/
theorem mem_bronKerbosch_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {order : List V} (hnodup : order.Nodup) (hfull : order.toFinset = Finset.univ)
    (K : Finset V) :
    K ∈ bronKerbosch G order ↔ Maximal G.IsClique (K : Set V) := by
  have hspec := bronKerboschAux_spec G order.length order le_rfl ∅ ∅ hnodup
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
    (by simp) (by intro u; simp [hfull])
  rw [bronKerbosch, hspec.1 K, hfull]
  simp

/-- **Uniqueness (no duplicates) of Listing 1 (, `main.tex` lines 128–142)**:
`bronKerbosch G order` reports every maximal clique of `G` at most once. -/
theorem nodup_bronKerbosch [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {order : List V} (hnodup : order.Nodup) (hfull : order.toFinset = Finset.univ) :
    (bronKerbosch G order).Nodup := by
  have hspec := bronKerboschAux_spec G order.length order le_rfl ∅ ∅ hnodup
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
    (by simp) (by intro u; simp [hfull])
  exact hspec.2

end ClassicBronKerbosch

/-! ### Listing 2: Modified Bron–Kerbosch Algorithm for `S`-Maximal Convex Polygons -/

section ModifiedBronKerbosch

/-- Set-level recursive core of Listing 2 (, `main.tex` lines 157–177),
returning the maximal vertex subsets `R ⊆ S₀` (before applying `convexHull ℝ`), with the
pruning check `X ∩ conv(R) ≠ ∅` on lines 161–162. -/
noncomputable def modifiedBronKerboschSetsAux (P : Set (EuclideanSpace ℝ (Fin 2)))
    (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) →
    Finset (EuclideanSpace ℝ (Fin 2)) →
    List (Finset (EuclideanSpace ℝ (Fin 2)))
  | [], X =>
    by
      classical
      exact if X = ∅ then [R] else []
  | v :: tail, X =>
    by
      classical
      exact
        if ∃ x ∈ X, x ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) then []
        else
          let S' := tail.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          let X' := X.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          modifiedBronKerboschSetsAux P (insert v R) S' X' ++
            modifiedBronKerboschSetsAux P R tail (insert v X)
termination_by S => S.length
decreasing_by
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))
  · exact Nat.lt_succ_self _

/-- Unpruned set-level variant of Listing 2 (omitting lines 161–162 `if X ∩ conv(R) ≠ ∅: return`),
used to verify formally that the pruning guard is purely a performance optimization. -/
noncomputable def modifiedBronKerboschUnprunedSetsAux (P : Set (EuclideanSpace ℝ (Fin 2)))
    (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) →
    Finset (EuclideanSpace ℝ (Fin 2)) →
    List (Finset (EuclideanSpace ℝ (Fin 2)))
  | [], X =>
    by
      classical
      exact if X = ∅ then [R] else []
  | v :: tail, X =>
    by
      classical
      exact
        let S' := tail.filter (fun u ↦
          u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
        let X' := X.filter (fun u ↦
          u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
        modifiedBronKerboschUnprunedSetsAux P (insert v R) S' X' ++
          modifiedBronKerboschUnprunedSetsAux P R tail (insert v X)
termination_by S => S.length
decreasing_by
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))
  · exact Nat.lt_succ_self _

/-- Recursive Listing 2 (, `main.tex` lines 157–177) reporting `conv(R)` at
each base case `S = ∅ ∧ X = ∅` and pruning whenever `X ∩ conv(R) ≠ ∅`. -/
noncomputable def modifiedBronKerboschAux (P : Set (EuclideanSpace ℝ (Fin 2)))
    (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) →
    Finset (EuclideanSpace ℝ (Fin 2)) →
    List (Set (EuclideanSpace ℝ (Fin 2)))
  | [], X =>
    by
      classical
      exact if X = ∅ then [convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))] else []
  | v :: tail, X =>
    by
      classical
      exact
        if ∃ x ∈ X, x ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) then []
        else
          let S' := tail.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          let X' := X.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          modifiedBronKerboschAux P (insert v R) S' X' ++
            modifiedBronKerboschAux P R tail (insert v X)
termination_by S => S.length
decreasing_by
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))
  · exact Nat.lt_succ_self _

/-- Unpruned polygon-reporting variant of Listing 2. -/
noncomputable def modifiedBronKerboschUnprunedAux (P : Set (EuclideanSpace ℝ (Fin 2)))
    (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) →
    Finset (EuclideanSpace ℝ (Fin 2)) →
    List (Set (EuclideanSpace ℝ (Fin 2)))
  | [], X =>
    by
      classical
      exact if X = ∅ then [convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))] else []
  | v :: tail, X =>
    by
      classical
      exact
        let S' := tail.filter (fun u ↦
          u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
        let X' := X.filter (fun u ↦
          u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
        modifiedBronKerboschUnprunedAux P (insert v R) S' X' ++
          modifiedBronKerboschUnprunedAux P R tail (insert v X)
termination_by S => S.length
decreasing_by
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))
  · exact Nat.lt_succ_self _

/-- Top-level Listing 2 (, `main.tex` lines 156–178) starting from
`(∅, order, ∅)`. -/
noncomputable def modifiedBronKerbosch (P : Set (EuclideanSpace ℝ (Fin 2)))
    (order : List (EuclideanSpace ℝ (Fin 2))) :
    List (Set (EuclideanSpace ℝ (Fin 2))) :=
  modifiedBronKerboschAux P ∅ order ∅

/-- Top-level unpruned Listing 2 starting from `(∅, order, ∅)`. -/
noncomputable def modifiedBronKerboschUnpruned (P : Set (EuclideanSpace ℝ (Fin 2)))
    (order : List (EuclideanSpace ℝ (Fin 2))) :
    List (Set (EuclideanSpace ℝ (Fin 2))) :=
  modifiedBronKerboschUnprunedAux P ∅ order ∅

private lemma modifiedBronKerboschAux_eq_map (P : Set (EuclideanSpace ℝ (Fin 2))) :
    ∀ (n : ℕ) (S : List (EuclideanSpace ℝ (Fin 2))), S.length ≤ n →
    ∀ (R X : Finset (EuclideanSpace ℝ (Fin 2))),
      modifiedBronKerboschAux P R S X =
        (modifiedBronKerboschSetsAux P R S X).map
          (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
            convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro n
  induction n with
  | zero =>
      intro S hlen R X
      cases S with
      | nil =>
          classical
          rw [modifiedBronKerboschAux, modifiedBronKerboschSetsAux]
          split_ifs <;> simp
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro S hlen R X
      cases S with
      | nil => exact ih [] (Nat.zero_le m) R X
      | cons v tail =>
          classical
          rw [modifiedBronKerboschAux, modifiedBronKerboschSetsAux]
          split_ifs with hprune
          · simp
          · dsimp only
            rw [List.map_append]
            congr 1
            · exact ih _ (le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) _ _
            · exact ih _ (Nat.le_of_succ_le_succ hlen) _ _

private lemma modifiedBronKerboschUnprunedAux_eq_map (P : Set (EuclideanSpace ℝ (Fin 2))) :
    ∀ (n : ℕ) (S : List (EuclideanSpace ℝ (Fin 2))), S.length ≤ n →
    ∀ (R X : Finset (EuclideanSpace ℝ (Fin 2))),
      modifiedBronKerboschUnprunedAux P R S X =
        (modifiedBronKerboschUnprunedSetsAux P R S X).map
          (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
            convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro n
  induction n with
  | zero =>
      intro S hlen R X
      cases S with
      | nil =>
          classical
          rw [modifiedBronKerboschUnprunedAux, modifiedBronKerboschUnprunedSetsAux]
          split_ifs <;> simp
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro S hlen R X
      cases S with
      | nil => exact ih [] (Nat.zero_le m) R X
      | cons v tail =>
          classical
          rw [modifiedBronKerboschUnprunedAux, modifiedBronKerboschUnprunedSetsAux]
          rw [List.map_append]
          congr 1
          · exact ih _ (le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) _ _
          · exact ih _ (Nat.le_of_succ_le_succ hlen) _ _

private lemma convexHull_insert_eq_of_mem {R : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))) :
    convexHull ℝ ((insert x R : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [Finset.coe_insert]
  refine Subset.antisymm ?_ (convexHull_mono (subset_insert x _))
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro y hy
  rcases mem_insert_iff.mp hy with rfl | hyR
  · exact hx
  · exact subset_convexHull ℝ _ hyR

private lemma disjoint_filter_of_disjoint_cons {α : Type*} [DecidableEq α]
    {v : α} {tail : List α} {X : Finset α} (hSX : Disjoint (v :: tail).toFinset X)
    (p : α → Bool) :
    Disjoint (tail.filter p).toFinset (X.filter fun u ↦ p u = true) := by
  rw [Finset.disjoint_left]
  intro a haS' haX'
  have ha1 : a ∈ tail := (List.mem_filter.mp (List.mem_toFinset.mp haS')).1
  have ha2 : a ∈ X := (Finset.mem_filter.mp haX').1
  exact Finset.disjoint_left.mp hSX (by simp [ha1]) ha2

private lemma modifiedBronKerboschUnprunedSetsAux_eq_nil_of_mem_convexHull
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    ∀ (n : ℕ) (S : List (EuclideanSpace ℝ (Fin 2))), S.length ≤ n →
    ∀ (R X : Finset (EuclideanSpace ℝ (Fin 2))),
      S.Nodup →
      Disjoint S.toFinset X →
      (∀ v ∈ S, convexHull ℝ ((insert v R : Finset _) : Set _) ⊆ P) →
      (∃ x ∈ X, x ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))) →
      modifiedBronKerboschUnprunedSetsAux P R S X = [] := by
  intro n
  induction n with
  | zero =>
      intro S hlen R X _ _ _ ⟨x, hxX, _⟩
      cases S with
      | nil =>
          classical
          unfold modifiedBronKerboschUnprunedSetsAux
          have hne : X ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hxX⟩
          simp [hne]
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro S hlen R X hS_nodup hSX hS_conv ⟨x, hxX, hxR⟩
      cases S with
      | nil =>
          exact ih [] (Nat.zero_le m) R X hS_nodup hSX hS_conv ⟨x, hxX, hxR⟩
      | cons v tail =>
          classical
          have hv_not_tail : v ∉ tail := (List.nodup_cons.mp hS_nodup).1
          have htail_nodup : tail.Nodup := (List.nodup_cons.mp hS_nodup).2
          have hxv : x ≠ v := fun heq ↦
            Finset.disjoint_left.mp hSX (by simp) (heq ▸ hxX)
          have htail_len : tail.length ≤ m := Nat.le_of_succ_le_succ hlen
          let S' := tail.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          let X' := X.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          have hS'X' : Disjoint S'.toFinset X' := by
            simpa [S', X'] using disjoint_filter_of_disjoint_cons hSX
              (fun u ↦ decide (u ≠ v ∧
                convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P))
          have htailX : Disjoint tail.toFinset (insert v X) := by
            rw [Finset.disjoint_insert_right]
            refine ⟨by simpa using hv_not_tail, ?_⟩
            exact hSX.mono_left (by intro a ha; simp [List.mem_toFinset.mp ha])
          have hx_ins : x ∈ convexHull ℝ ((insert v R : Finset _) : Set _) :=
            convexHull_mono (by exact_mod_cast Finset.subset_insert v R) hxR
          have hxX' : x ∈ X' := by
            refine Finset.mem_filter.mpr ⟨hxX, hxv, ?_⟩
            rw [convexHull_insert_eq_of_mem hx_ins]
            exact hS_conv v (by simp)
          have hunfold : modifiedBronKerboschUnprunedSetsAux P R (v :: tail) X =
              modifiedBronKerboschUnprunedSetsAux P (insert v R) S' X' ++
                modifiedBronKerboschUnprunedSetsAux P R tail (insert v X) := by
            rw [modifiedBronKerboschUnprunedSetsAux]
          rw [hunfold, List.append_eq_nil_iff]
          constructor
          · exact ih S' (le_trans (List.length_filter_le _ _) htail_len) (insert v R) X'
              (htail_nodup.filter _) hS'X'
              (fun u hu ↦ (by simpa [S'] using hu : u ∈ tail ∧ u ≠ v ∧ _).2.2)
              ⟨x, hxX', hx_ins⟩
          · exact ih tail htail_len R (insert v X) htail_nodup htailX
              (fun u hu ↦ hS_conv u (by simp [hu]))
              ⟨x, Finset.mem_insert_of_mem hxX, hxR⟩

private lemma modifiedBronKerboschSetsAux_eq_unpruned (P : Set (EuclideanSpace ℝ (Fin 2))) :
    ∀ (n : ℕ) (S : List (EuclideanSpace ℝ (Fin 2))), S.length ≤ n →
    ∀ (R X : Finset (EuclideanSpace ℝ (Fin 2))),
      S.Nodup →
      Disjoint S.toFinset X →
      (∀ v ∈ S, convexHull ℝ ((insert v R : Finset _) : Set _) ⊆ P) →
      modifiedBronKerboschSetsAux P R S X = modifiedBronKerboschUnprunedSetsAux P R S X := by
  intro n
  induction n with
  | zero =>
      intro S hlen R X _ _ _
      cases S with
      | nil =>
          classical
          unfold modifiedBronKerboschSetsAux modifiedBronKerboschUnprunedSetsAux
          rfl
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro S hlen R X hS_nodup hSX hS_conv
      cases S with
      | nil => exact ih [] (Nat.zero_le m) R X hS_nodup hSX hS_conv
      | cons v tail =>
          classical
          have hv_not_tail : v ∉ tail := (List.nodup_cons.mp hS_nodup).1
          have htail_nodup : tail.Nodup := (List.nodup_cons.mp hS_nodup).2
          have htail_len : tail.length ≤ m := Nat.le_of_succ_le_succ hlen
          by_cases hprune : ∃ x ∈ X, x ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))
          · have hleft : modifiedBronKerboschSetsAux P R (v :: tail) X = [] := by
              unfold modifiedBronKerboschSetsAux
              simp [hprune]
            rw [hleft]
            exact (modifiedBronKerboschUnprunedSetsAux_eq_nil_of_mem_convexHull P
              (m + 1) (v :: tail) hlen R X hS_nodup hSX hS_conv hprune).symm
          · let S' := tail.filter (fun u ↦
              u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
            let X' := X.filter (fun u ↦
              u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
            have hS'X' : Disjoint S'.toFinset X' := by
              simpa [S', X'] using disjoint_filter_of_disjoint_cons hSX
                (fun u ↦ decide (u ≠ v ∧
                  convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P))
            have htailX : Disjoint tail.toFinset (insert v X) := by
              rw [Finset.disjoint_insert_right]
              refine ⟨by simpa using hv_not_tail, ?_⟩
              exact hSX.mono_left (by intro a ha; simp [List.mem_toFinset.mp ha])
            have hlhs : modifiedBronKerboschSetsAux P R (v :: tail) X =
                modifiedBronKerboschSetsAux P (insert v R) S' X' ++
                  modifiedBronKerboschSetsAux P R tail (insert v X) := by
              rw [modifiedBronKerboschSetsAux]
              simp only [hprune, ↓reduceIte]
              rfl
            have hrhs : modifiedBronKerboschUnprunedSetsAux P R (v :: tail) X =
                modifiedBronKerboschUnprunedSetsAux P (insert v R) S' X' ++
                  modifiedBronKerboschUnprunedSetsAux P R tail (insert v X) := by
              rw [modifiedBronKerboschUnprunedSetsAux]
            rw [hlhs, hrhs]
            congr 1
            · exact ih S' (le_trans (List.length_filter_le _ _) htail_len) (insert v R) X'
                (htail_nodup.filter _) hS'X'
                (fun u hu ↦ (by simpa [S'] using hu : u ∈ tail ∧ u ≠ v ∧ _).2.2)
            · exact ih tail htail_len R (insert v X) htail_nodup htailX
                (fun u hu ↦ hS_conv u (by simp [hu]))

private lemma maximal_convexSubset_iff_no_insert
    {P : Set (EuclideanSpace ℝ (Fin 2))} {S₀ K : Finset (EuclideanSpace ℝ (Fin 2))} :
    Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        T ⊆ S₀ ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) K ↔
      K ⊆ S₀ ∧ convexHull ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P ∧
        ∀ u ∈ S₀, u ∉ K → ¬ convexHull ℝ ((insert u K : Finset _) : Set _) ⊆ P := by
  classical
  constructor
  · intro ⟨⟨hKS, hKP⟩, hmax⟩
    refine ⟨hKS, hKP, fun u huS huK hins ↦ ?_⟩
    have hsub := hmax ⟨Finset.insert_subset huS hKS, hins⟩ (Finset.subset_insert u K)
    exact huK (hsub (Finset.mem_insert_self u K))
  · intro ⟨hKS, hKP, hno⟩
    refine ⟨⟨hKS, hKP⟩, fun T ⟨hTS, hTP⟩ hKT u huT ↦ ?_⟩
    by_contra huK
    apply hno u (hTS huT) huK
    refine Subset.trans ?_ hTP
    exact convexHull_mono (by exact_mod_cast Finset.insert_subset huT hKT)

private lemma modifiedBronKerboschUnprunedSetsAux_spec
    (P : Set (EuclideanSpace ℝ (Fin 2))) (S₀ : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (n : ℕ) (S : List (EuclideanSpace ℝ (Fin 2))), S.length ≤ n →
    ∀ (R X : Finset (EuclideanSpace ℝ (Fin 2))),
      S.Nodup →
      R ⊆ S₀ →
      S.toFinset ⊆ S₀ →
      X ⊆ S₀ →
      Disjoint R S.toFinset →
      Disjoint R X →
      Disjoint S.toFinset X →
      convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P →
      (∀ u ∈ S₀, u ∈ S.toFinset ∪ X ↔
        u ∉ R ∧ convexHull ℝ ((insert u R : Finset _) : Set _) ⊆ P) →
      (∀ K : Finset (EuclideanSpace ℝ (Fin 2)),
        K ∈ modifiedBronKerboschUnprunedSetsAux P R S X ↔
          Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
              T ⊆ S₀ ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) K ∧
            R ⊆ K ∧ K ⊆ R ∪ S.toFinset ∧ Disjoint K X) ∧
      (modifiedBronKerboschUnprunedSetsAux P R S X).Nodup := by
  intro n
  induction n with
  | zero =>
      intro S hlen R X _ hRS₀ _ hXS₀ _ _ _ hRP hSX_eq
      cases S with
      | nil =>
          classical
          unfold modifiedBronKerboschUnprunedSetsAux
          simp only [List.toFinset_nil, Finset.union_empty]
          constructor
          · intro K
            by_cases hX : X = ∅
            · subst hX
              simp only [↓reduceIte, List.mem_singleton, Finset.disjoint_empty_right, and_true]
              have hmaxR : Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
                  T ⊆ S₀ ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) R := by
                rw [maximal_convexSubset_iff_no_insert]
                refine ⟨hRS₀, hRP, fun u huS₀ huR hins ↦ ?_⟩
                have := (hSX_eq u huS₀).mpr ⟨huR, hins⟩
                simp at this
              constructor
              · rintro rfl; exact ⟨hmaxR, Subset.rfl, Subset.rfl⟩
              · rintro ⟨_, hRK, hKR⟩; exact Finset.Subset.antisymm hKR hRK
            · simp only [hX, ↓reduceIte, List.not_mem_nil, false_iff]
              rintro ⟨hmaxK, hRK, hKR, _⟩
              have hEq : K = R := Finset.Subset.antisymm hKR hRK
              subst hEq
              obtain ⟨x, hxX⟩ := Finset.nonempty_iff_ne_empty.mpr hX
              have hx := (hSX_eq x (hXS₀ hxX)).mp (by simp [hxX])
              exact (maximal_convexSubset_iff_no_insert.mp hmaxK).2.2 x (hXS₀ hxX) hx.1 hx.2
          · split_ifs <;> simp
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro S hlen R X hS_nodup hRS₀ hSS₀ hXS₀ hRS hRX hSX hRP hSX_eq
      cases S with
      | nil =>
          exact ih [] (Nat.zero_le m) R X hS_nodup hRS₀ hSS₀ hXS₀ hRS hRX hSX hRP hSX_eq
      | cons v tail =>
          classical
          have htail_len : tail.length ≤ m := Nat.le_of_succ_le_succ hlen
          have hv_not_tail : v ∉ tail := (List.nodup_cons.mp hS_nodup).1
          have htail_nodup : tail.Nodup := (List.nodup_cons.mp hS_nodup).2
          have hv_mem_S : v ∈ (v :: tail).toFinset := by simp
          have hvS₀ : v ∈ S₀ := hSS₀ hv_mem_S
          have hv_info : v ∉ R ∧ convexHull ℝ ((insert v R : Finset _) : Set _) ⊆ P :=
            (hSX_eq v hvS₀).mp (Finset.mem_union_left X hv_mem_S)
          have hv_not_X : v ∉ X := Finset.disjoint_left.mp hSX hv_mem_S
          let S' := tail.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          let X' := X.filter (fun u ↦
            u ≠ v ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P)
          have hS'_sub : S'.toFinset ⊆ S₀ := by
            intro a ha
            have ha_tail : a ∈ tail := (by simpa [S'] using ha : a ∈ tail ∧ _).1
            exact hSS₀ (by simp [ha_tail])
          have hX'_sub : X' ⊆ S₀ := (Finset.filter_subset _ _).trans hXS₀
          have hRS' : Disjoint (insert v R) S'.toFinset := by
            rw [Finset.disjoint_left]
            intro a ha haS'
            have ha1 : a ∈ tail := (by simpa [S'] using haS' : a ∈ tail ∧ _).1
            rcases Finset.mem_insert.mp ha with rfl | haR
            · exact hv_not_tail ha1
            · exact Finset.disjoint_left.mp hRS haR (by simp [ha1])
          have hRX' : Disjoint (insert v R) X' := by
            rw [Finset.disjoint_left]
            intro a ha haX'
            have ha1 : a ∈ X := (Finset.mem_filter.mp haX').1
            rcases Finset.mem_insert.mp ha with rfl | haR
            · exact hv_not_X ha1
            · exact Finset.disjoint_left.mp hRX haR ha1
          have hS'X' : Disjoint S'.toFinset X' := by
            simpa [S', X'] using disjoint_filter_of_disjoint_cons hSX
              (fun u ↦ decide (u ≠ v ∧
                convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P))
          have hS'X'_eq : ∀ u ∈ S₀, u ∈ S'.toFinset ∪ X' ↔
              u ∉ insert v R ∧ convexHull ℝ ((insert u (insert v R) : Finset _) : Set _) ⊆ P := by
            intro u huS₀
            simp only [S', X', Finset.mem_union, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_insert, not_or]
            constructor
            · rintro (⟨hut, huv, hconv⟩ | ⟨huX, huv, hconv⟩)
              · have huSX : u ∈ (v :: tail).toFinset ∪ X := by simp [hut]
                exact ⟨⟨huv, ((hSX_eq u huS₀).mp huSX).1⟩, hconv⟩
              · have huSX : u ∈ (v :: tail).toFinset ∪ X := Finset.mem_union_right _ huX
                exact ⟨⟨huv, ((hSX_eq u huS₀).mp huSX).1⟩, hconv⟩
            · rintro ⟨⟨huv, huR⟩, hconv⟩
              have hsub_ins : (insert u R : Finset _) ⊆ insert u (insert v R) := by
                intro a ha
                rcases Finset.mem_insert.mp ha with rfl | haR
                · exact Finset.mem_insert_self a _
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haR)
              have hu_conv : convexHull ℝ ((insert u R : Finset _) : Set _) ⊆ P :=
                (convexHull_mono (by exact_mod_cast hsub_ins)).trans hconv
              have huSX := (hSX_eq u huS₀).mpr ⟨huR, hu_conv⟩
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                List.mem_toFinset] at huSX
              rcases huSX with (rfl | hut) | huX
              · exact (huv rfl).elim
              · exact Or.inl ⟨hut, huv, hconv⟩
              · exact Or.inr ⟨huX, huv, hconv⟩
          have hleft := ih S' (le_trans (List.length_filter_le _ _) htail_len)
            (insert v R) X' (htail_nodup.filter _) (Finset.insert_subset hvS₀ hRS₀)
            hS'_sub hX'_sub hRS' hRX' hS'X' hv_info.2 hS'X'_eq
          have htail_sub : tail.toFinset ⊆ S₀ := fun a ha ↦
            hSS₀ (by simp [List.mem_toFinset.mp ha])
          have hR_tail : Disjoint R tail.toFinset :=
            hRS.mono_right (fun a ha ↦ by simp [List.mem_toFinset.mp ha])
          have hR_Xins : Disjoint R (insert v X) :=
            Finset.disjoint_insert_right.mpr ⟨hv_info.1, hRX⟩
          have htail_Xins : Disjoint tail.toFinset (insert v X) := by
            rw [Finset.disjoint_insert_right]
            exact ⟨by simpa using hv_not_tail,
              hSX.mono_left (fun a ha ↦ by simp [List.mem_toFinset.mp ha])⟩
          have htail_eq : ∀ u ∈ S₀, u ∈ tail.toFinset ∪ insert v X ↔
              u ∉ R ∧ convexHull ℝ ((insert u R : Finset _) : Set _) ⊆ P := by
            intro u huS₀
            rw [← hSX_eq u huS₀]
            simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
            tauto
          have hright := ih tail htail_len R (insert v X) htail_nodup hRS₀ htail_sub
            (Finset.insert_subset hvS₀ hXS₀) hR_tail hR_Xins htail_Xins hRP htail_eq
          have hunfold : modifiedBronKerboschUnprunedSetsAux P R (v :: tail) X =
              modifiedBronKerboschUnprunedSetsAux P (insert v R) S' X' ++
                modifiedBronKerboschUnprunedSetsAux P R tail (insert v X) := by
            rw [modifiedBronKerboschUnprunedSetsAux]
          rw [hunfold]
          constructor
          · intro K
            rw [List.mem_append, hleft.1 K, hright.1 K]
            constructor
            · rintro (⟨hmaxK, hinsK, hKS', hKX'⟩ | ⟨hmaxK, hRK, hKtail, hKXins⟩)
              · refine ⟨hmaxK, (Finset.subset_insert v R).trans hinsK, ?_, ?_⟩
                · intro a haK
                  have ha := hKS' haK
                  simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
                    List.mem_filter, decide_eq_true_eq, List.toFinset_cons] at ha ⊢
                  rcases ha with (rfl | haR) | ⟨hatail, _, _⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl haR
                  · exact Or.inr (Or.inr hatail)
                · rw [Finset.disjoint_left]
                  intro x hxK hxX
                  have hxv : x ≠ v := fun heq ↦ hv_not_X (heq ▸ hxX)
                  have hsubK : insert x (insert v R) ⊆ K := Finset.insert_subset hxK hinsK
                  have hconvK : convexHull ℝ ((insert x (insert v R) : Finset _) : Set _) ⊆ P :=
                    (convexHull_mono (by exact_mod_cast hsubK)).trans hmaxK.1.2
                  exact Finset.disjoint_left.mp hKX' hxK
                    (Finset.mem_filter.mpr ⟨hxX, hxv, hconvK⟩)
              · refine ⟨hmaxK, hRK, ?_, hKXins.mono_right (Finset.subset_insert v X)⟩
                intro a haK
                have ha := hKtail haK
                simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                  List.mem_toFinset] at ha ⊢
                rcases ha with haR | hatail
                · exact Or.inl haR
                · exact Or.inr (Or.inr hatail)
            · intro ⟨hmaxK, hRK, hKS, hKX⟩
              by_cases hvK : v ∈ K
              · left
                refine ⟨hmaxK, Finset.insert_subset hvK hRK, ?_,
                  hKX.mono_right (Finset.filter_subset _ _)⟩
                intro a haK
                by_cases hav : a = v
                · simp [hav]
                · by_cases haR : a ∈ R
                  · simp [haR]
                  · have ha := hKS haK
                    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                      List.mem_toFinset] at ha
                    rcases ha with haR' | rfl | hatail
                    · exact (haR haR').elim
                    · exact (hav rfl).elim
                    · have hsubK : insert a (insert v R) ⊆ K :=
                        Finset.insert_subset haK (Finset.insert_subset hvK hRK)
                      have hconvK :
                          convexHull ℝ ((insert a (insert v R) : Finset _) : Set _) ⊆ P :=
                        (convexHull_mono (by exact_mod_cast hsubK)).trans hmaxK.1.2
                      simp only [S', Finset.mem_union, List.mem_toFinset, List.mem_filter,
                        decide_eq_true_eq]
                      exact Or.inr ⟨hatail, hav, hconvK⟩
              · right
                refine ⟨hmaxK, hRK, ?_, Finset.disjoint_insert_right.mpr ⟨hvK, hKX⟩⟩
                intro a haK
                have ha := hKS haK
                simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                  List.mem_toFinset] at ha ⊢
                rcases ha with haR | rfl | hatail
                · exact Or.inl haR
                · exact (hvK haK).elim
                · exact Or.inr hatail
          · rw [List.nodup_append]
            refine ⟨hleft.2, hright.2, fun K₁ hKL K₂ hKR heq ↦ ?_⟩
            subst heq
            have hvL : v ∈ K₁ := ((hleft.1 K₁).mp hKL).2.1 (Finset.mem_insert_self v R)
            have hvR : v ∉ K₁ :=
              Finset.disjoint_right.mp ((hright.1 K₁).mp hKR).2.2.2 (Finset.mem_insert_self v X)
            exact hvR hvL

/-- **Pruning invariance of Listing 2 (`main.tex` lines 161–162)**: the pruning check
`if X ∩ conv(R) ≠ ∅ then return` is purely a performance optimization and returns the
exact same list of polygons as the unpruned algorithm. -/
theorem modifiedBronKerbosch_eq_unpruned (P : Set (EuclideanSpace ℝ (Fin 2)))
    {order : List (EuclideanSpace ℝ (Fin 2))} (hnodup : order.Nodup)
    (hsub : ∀ v ∈ order, v ∈ P) :
    modifiedBronKerbosch P order = modifiedBronKerboschUnpruned P order := by
  classical
  unfold modifiedBronKerbosch modifiedBronKerboschUnpruned
  rw [modifiedBronKerboschAux_eq_map P order.length order le_rfl ∅ ∅,
    modifiedBronKerboschUnprunedAux_eq_map P order.length order le_rfl ∅ ∅]
  congr 1
  exact modifiedBronKerboschSetsAux_eq_unpruned P order.length order le_rfl ∅ ∅ hnodup
    (Finset.disjoint_empty_right _) fun v hv ↦ by
      simpa using hsub v hv

/-- **Correctness of Listing 2 (, `main.tex` lines 156–178)**:
for any duplicate-free list `order` of points in `P`, a set `C ⊆ ℝ²` is reported by
`modifiedBronKerbosch P order` if and only if `C` is an `order.toFinset`-maximal convex
polygon in `P`. -/
theorem mem_modifiedBronKerbosch_iff (P : Set (EuclideanSpace ℝ (Fin 2)))
    {order : List (EuclideanSpace ℝ (Fin 2))} (hnodup : order.Nodup)
    (hsub : ∀ v ∈ order, v ∈ P) (C : Set (EuclideanSpace ℝ (Fin 2))) :
    C ∈ modifiedBronKerbosch P order ↔
      IsSMaximalConvexPolygon P (order.toFinset : Set (EuclideanSpace ℝ (Fin 2))) C := by
  classical
  rw [modifiedBronKerbosch_eq_unpruned P hnodup hsub]
  unfold modifiedBronKerboschUnpruned
  rw [modifiedBronKerboschUnprunedAux_eq_map P order.length order le_rfl ∅ ∅, List.mem_map]
  have hspec := modifiedBronKerboschUnprunedSetsAux_spec P order.toFinset order.length order
    le_rfl ∅ ∅ hnodup (Finset.empty_subset _) Subset.rfl (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
    (by simp) (by
      intro u hu
      have huP : u ∈ P := hsub u (List.mem_toFinset.mp hu)
      simp [hu, huP])
  constructor
  · rintro ⟨K, hKmem, rfl⟩
    have hmaxK := ((hspec.1 K).mp hKmem).1
    exact (maximal_convexSubset_iff.mp hmaxK).2.1
  · intro hC
    let e := maximalConvexSubsetEquivSMaximal P order.toFinset
    let K := (e.symm ⟨C, hC⟩).1
    have hmaxK := (e.symm ⟨C, hC⟩).2
    refine ⟨K, (hspec.1 K).mpr ⟨hmaxK, Finset.empty_subset _, by simpa using hmaxK.1.1,
      Finset.disjoint_empty_right _⟩, ?_⟩
    rw [← maximalConvexSubsetEquivSMaximal_apply P order.toFinset (e.symm ⟨C, hC⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨C, hC⟩)

/-- **Uniqueness (no duplicates) of Listing 2 (, `main.tex` lines 156–178)**:
`modifiedBronKerbosch P order` reports each `S`-maximal convex polygon at most once. -/
theorem nodup_modifiedBronKerbosch (P : Set (EuclideanSpace ℝ (Fin 2)))
    {order : List (EuclideanSpace ℝ (Fin 2))} (hnodup : order.Nodup)
    (hsub : ∀ v ∈ order, v ∈ P) :
    (modifiedBronKerbosch P order).Nodup := by
  classical
  rw [modifiedBronKerbosch_eq_unpruned P hnodup hsub]
  unfold modifiedBronKerboschUnpruned
  rw [modifiedBronKerboschUnprunedAux_eq_map P order.length order le_rfl ∅ ∅]
  have hspec := modifiedBronKerboschUnprunedSetsAux_spec P order.toFinset order.length order
    le_rfl ∅ ∅ hnodup (Finset.empty_subset _) Subset.rfl (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
    (by simp) (by
      intro u hu
      have huP : u ∈ P := hsub u (List.mem_toFinset.mp hu)
      simp [hu, huP])
  refine hspec.2.map_on ?_
  intro K₁ hK₁ K₂ hK₂ heq
  have hmax₁ := ((hspec.1 K₁).mp hK₁).1
  have hmax₂ := ((hspec.1 K₂).mp hK₂).1
  let e := maximalConvexSubsetEquivSMaximal P order.toFinset
  have hsubEq : (⟨K₁, hmax₁⟩ : {R // _}) = ⟨K₂, hmax₂⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [maximalConvexSubsetEquivSMaximal_apply, maximalConvexSubsetEquivSMaximal_apply]
    exact heq
  exact congrArg Subtype.val hsubEq

end ModifiedBronKerbosch

end Papers.arxiv_2303_07696

end
