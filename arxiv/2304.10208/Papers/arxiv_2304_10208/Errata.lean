module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Stawiski, "A note on the 1-2-3
   Theorem for infinite graphs", arXiv:2304.10208, https://arxiv.org/abs/2304.10208v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2304_10208.General

import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples for `arXiv:2304.10208v1`

Formal counterexamples on canonical `SimpleGraph` carriers for three discrepancies in Marcin
Stawiski, *A note on the 1-2-3 Theorem for infinite graphs* (`arXiv:2304.10208`,
`arXiv:2304.10208v1`), proved in Lean under standard Lean axioms.

## Main declarations

- **Erratum 1 (vertex splitting in `\label{thm:general}`)**:
  - `Papers.arxiv_2304_10208.splitCounterexampleGraph`,
    `Papers.arxiv_2304_10208.splitCounterexampleLV`,
    `Papers.arxiv_2304_10208.splitCounterexampleLE`: infinite graph on `Fin 3 ⊕ ℕ` (a triangle
    `v — u₁ — u₂ — v` with infinitely many pendant leaves attached to `v`) and `3`-bounded lists.
  - `Papers.arxiv_2304_10208.hasNoIsolatedEdge_splitCounterexampleGraph`,
    `Papers.arxiv_2304_10208.isWeightListBound_splitCounterexampleGraph`,
    `Papers.arxiv_2304_10208.splitCounterexampleGraph_forall_induce_ne_k2`,
    `Papers.arxiv_2304_10208.hasInfTotalListWeighting_splitCounterexampleGraph`: verification that
    the example satisfies every hypothesis of `thm_general` / `thm_general_of_bound` and hence
    admits an infinitary total list weighting by compactness.
  - `Papers.arxiv_2304_10208.splitComponentP4`, `Papers.arxiv_2304_10208.splitComponentLV`,
    `Papers.arxiv_2304_10208.splitComponentLE`,
    `Papers.arxiv_2304_10208.hasNoIsolatedEdge_splitComponentP4`,
    `Papers.arxiv_2304_10208.not_nonempty_splitComponentP4_iso_k2`,
    `Papers.arxiv_2304_10208.not_hasTotalListWeighting_splitComponentP4`: the non-$K_2$ path
    component $P_4$ produced by splitting `v` along its incident edges fails to admit a total list
    weighting from the inherited lists.
- **Erratum 2 (Section 3 deduction of `\ref{thm}` and `\ref{thm:list}`)**:
  - `Papers.arxiv_2304_10208.hasNoIsolatedEdge_pathGraph_four`,
    `Papers.arxiv_2304_10208.not_nonempty_induce_pathGraph_four_iso_k2`,
    `Papers.arxiv_2304_10208.not_hasNoIsolatedEdge_induce_pathGraph_four`,
    `Papers.arxiv_2304_10208.not_hasVertexColoringWeighting_induce_pathGraph_four`,
    `Papers.arxiv_2304_10208.not_hasTotalListWeighting_induce_pathGraph_four_one_five`:
    `SimpleGraph.pathGraph 4` has no isolated edge, yet its induced subgraph on `{0, 1, 3}` is
    not isomorphic to $K_2$ while containing an isolated edge and failing both `3`-edge-weighting
    and `(1, 5)`-list-weighting.
- **Erratum 3 (Section 3 deduction of `\ref{thm:list1}`)**:
  - `Papers.arxiv_2304_10208.erratum_k2_satisfies_list1_hypotheses_not_general`: $K_2$ satisfies
    the `(2, 3)` list-size hypotheses of `\ref{thm:list1}` while failing `HasNoIsolatedEdge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.10208v1`):
- Lines 103–108 (splitting construction in the proof of `\label{thm:general}`):
  `splitCounterexampleGraph`, `splitCounterexampleGraph_forall_induce_ne_k2`, `splitComponentP4`,
  and `not_hasTotalListWeighting_splitComponentP4`.
- Lines 114 and 124 (Section 3 deductions of `\ref{thm}` and `\ref{thm:list}` from
  `\ref{thm:general}`): `hasNoIsolatedEdge_pathGraph_four` through
  `not_hasTotalListWeighting_induce_pathGraph_four_one_five`.
- Line 130 (Section 3 deduction of `\ref{thm:list1}` from `\ref{thm:general}`):
  `erratum_k2_satisfies_list1_hypotheses_not_general`.

## Formalization Notes

1. **Proof of `\label{thm:general}` (`main.tex` lines 103–108)**: splitting every vertex of
   infinite degree into degree-$1$ copies along its incident edges can create non-$K_2$ components
   whose inherited lists admit no total list weighting, even when the original graph satisfies all
   hypotheses of `\label{thm:general}`. The theorem itself remains valid and is proved in
   `General.lean` via compactness over finite induced subgraphs without isolated edges.
2. **Section 3 deductions of `\ref{thm}` and `\ref{thm:list}` (`main.tex` lines 114, 124)**:
   a finite induced subgraph $H$ of $G$ not isomorphic to $K_2$ can still contain an isolated edge
   (e.g. $K_2 \sqcup K_1$ inside $P_4$), so finite theorems requiring no isolated edge cannot be
   applied to every finite induced subgraph not isomorphic to $K_2$; restricting to finite induced
   subgraphs without isolated edges resolves this (`thm_general_of_hasNoIsolatedEdge`).
3. **Section 3 deduction of `\ref{thm:list1}` (`main.tex` line 130)**: `\ref{thm:list1}` allows
   isolated edges (such as $K_2$), whereas `\ref{thm:general}` assumes `HasNoIsolatedEdge`, so
   `K_2` components must be separated and weighted directly before applying `\ref{thm:general}`.
-/

@[expose] public section

namespace Papers.arxiv_2304_10208

/-! ### 1. Counterexample to the Vertex-Splitting Step -/

/-- Graph on `Fin 3 ⊕ ℕ` formed by a triangle on `Sum.inl 0`, `Sum.inl 1`, `Sum.inl 2` together
with infinitely many leaves `Sum.inr n` adjacent to `Sum.inl 0`. -/
def splitCounterexampleGraph : SimpleGraph (Fin 3 ⊕ ℕ) where
  Adj x y :=
    (x = Sum.inl 0 ∧ y ≠ Sum.inl 0) ∨
    (y = Sum.inl 0 ∧ x ≠ Sum.inl 0) ∨
    (x = Sum.inl 1 ∧ y = Sum.inl 2) ∨
    (x = Sum.inl 2 ∧ y = Sum.inl 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h2 h1
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)⟩

/-- Adjacency characterization for `splitCounterexampleGraph`. -/
@[simp, grind =]
lemma splitCounterexampleGraph_adj (x y : Fin 3 ⊕ ℕ) :
    splitCounterexampleGraph.Adj x y ↔
      (x = Sum.inl 0 ∧ y ≠ Sum.inl 0) ∨
      (y = Sum.inl 0 ∧ x ≠ Sum.inl 0) ∨
      (x = Sum.inl 1 ∧ y = Sum.inl 2) ∨
      (x = Sum.inl 2 ∧ y = Sum.inl 1) :=
  Iff.rfl

/-- Vertex list assignment for `splitCounterexampleGraph`: `Sum.inl 0 ↦ {3}`, `Sum.inl 1 ↦ {2}`,
`Sum.inl 2 ↦ {1, 2}`, and `Sum.inr n ↦ {1}`. -/
def splitCounterexampleLV : Fin 3 ⊕ ℕ → Finset ℕ
  | Sum.inl 0 => {3}
  | Sum.inl 1 => {2}
  | Sum.inl 2 => {1, 2}
  | Sum.inr _ => {1}

@[simp, grind =]
lemma splitCounterexampleLV_inl_zero : splitCounterexampleLV (Sum.inl 0) = {3} := rfl

@[simp, grind =]
lemma splitCounterexampleLV_inl_one : splitCounterexampleLV (Sum.inl 1) = {2} := rfl

@[simp, grind =]
lemma splitCounterexampleLV_inl_two : splitCounterexampleLV (Sum.inl 2) = {1, 2} := rfl

@[simp, grind =]
lemma splitCounterexampleLV_inr (n : ℕ) : splitCounterexampleLV (Sum.inr n) = {1} := rfl

/-- Edge list assignment for `splitCounterexampleGraph`: every edge has singleton list `{1}`. -/
def splitCounterexampleLE : splitCounterexampleGraph.edgeSet → Finset ℕ := fun _ ↦ {1}

@[simp, grind =]
lemma splitCounterexampleLE_apply (e : splitCounterexampleGraph.edgeSet) :
    splitCounterexampleLE e = {1} := rfl

/-- `splitCounterexampleGraph` has no isolated edge because every edge is incident to `Sum.inl 0`,
which has infinitely many leaf neighbors. -/
theorem hasNoIsolatedEdge_splitCounterexampleGraph :
    splitCounterexampleGraph.HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  intro x y hxy
  rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hy0 : y = Sum.inr 0
    · exact Or.inl ⟨Sum.inr 1, by simp [hy0], Or.inl ⟨rfl, by simp⟩⟩
    · exact Or.inl ⟨Sum.inr 0, fun h ↦ hy0 h.symm, Or.inl ⟨rfl, by simp⟩⟩
  · by_cases hx0 : x = Sum.inr 0
    · exact Or.inr ⟨Sum.inr 1, by simp [hx0], Or.inl ⟨rfl, by simp⟩⟩
    · exact Or.inr ⟨Sum.inr 0, fun h ↦ hx0 h.symm, Or.inl ⟨rfl, by simp⟩⟩
  · exact Or.inl ⟨Sum.inl 0, by decide, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩
  · exact Or.inl ⟨Sum.inl 0, by decide, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩

/-- The list assignment `(splitCounterexampleLV, splitCounterexampleLE)` is `3`-bounded. -/
theorem isWeightListBound_splitCounterexampleGraph :
    IsWeightListBound splitCounterexampleGraph 3
      splitCounterexampleLV splitCounterexampleLE := by
  rw [isWeightListBound_iff]
  refine ⟨fun x ↦ ?_, fun _ ↦ Finset.singleton_subset_iff.mpr (by decide)⟩
  rcases x with i | n
  · fin_cases i <;> decide
  · simp

private def splitCounterexampleVertexWeight : Fin 3 ⊕ ℕ → ℕ
  | Sum.inl 0 => 3
  | Sum.inl 1 => 2
  | Sum.inl 2 => 1
  | Sum.inr _ => 1

/-- Every finite induced subgraph of `splitCounterexampleGraph` not isomorphic to $K_2$ admits a
total list weighting from the restricted lists. -/
theorem splitCounterexampleGraph_forall_induce_ne_k2 (S : Finset (Fin 3 ⊕ ℕ))
    (hne : ¬ Nonempty ((splitCounterexampleGraph.induce (S : Set (Fin 3 ⊕ ℕ))) ≃g
      (⊤ : SimpleGraph (Fin 2)))) :
    (splitCounterexampleGraph.induce (S : Set (Fin 3 ⊕ ℕ))).HasTotalListWeighting
      (SimpleGraph.restrictVertexLists splitCounterexampleLV (S : Set (Fin 3 ⊕ ℕ)))
      (SimpleGraph.restrictEdgeLists splitCounterexampleGraph splitCounterexampleLE
        (S : Set (Fin 3 ⊕ ℕ))) := by
  classical
  let H := splitCounterexampleGraph.induce (S : Set (Fin 3 ⊕ ℕ))
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [SimpleGraph.hasTotalListWeighting_iff]
  let ω : H.TotalWeighting ℕ :=
    { vertex := fun x ↦ splitCounterexampleVertexWeight x.1
      edge := fun _ ↦ 1 }
  have hlists : ω.IsFromLists
      (SimpleGraph.restrictVertexLists splitCounterexampleLV (S : Set (Fin 3 ⊕ ℕ)))
      (SimpleGraph.restrictEdgeLists splitCounterexampleGraph splitCounterexampleLE
        (S : Set (Fin 3 ⊕ ℕ))) := by
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · rw [SimpleGraph.restrictVertexLists_apply]
      rcases x with ⟨i | n, _⟩
      · fin_cases i <;> simp [ω, splitCounterexampleVertexWeight]
      · simp [ω, splitCounterexampleVertexWeight]
    · rw [SimpleGraph.restrictEdgeLists_apply]
      simp [ω]
  have hdeg_eq : ∀ x : (S : Set (Fin 3 ⊕ ℕ)),
      ω.weightedDegree x = splitCounterexampleVertexWeight x.1 + H.degree x := by
    intro x
    have hconst : ω.edge.weightedDegree x =
        (SimpleGraph.EdgeLabeling.mk (G := H)
          (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)).weightedDegree x :=
      SimpleGraph.EdgeLabeling.weightedDegree_congr_of_get fun _ _ ↦ rfl
    rw [SimpleGraph.TotalWeighting.weightedDegree_def, hconst,
      SimpleGraph.EdgeLabeling.weightedDegree_const_nat, mul_one]
  have hdeg_inl1 : ∀ x : (S : Set (Fin 3 ⊕ ℕ)), x.1 = Sum.inl 1 → H.degree x ≤ 2 := by
    intro x hx
    rw [← H.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (H.neighborFinset x) Subtype.val_injective]
    refine (Finset.card_le_card (t := {Sum.inl 0, Sum.inl 2}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hadj : splitCounterexampleGraph.Adj (Sum.inl 1) w.1 :=
      hx ▸ (H.mem_neighborFinset x w).mp hw
    rcases hadj with ⟨h0, _⟩ | ⟨hw0, _⟩ | ⟨_, hw2⟩ | ⟨h2, _⟩
    · cases h0
    · simp [hw0]
    · simp [hw2]
    · cases h2
  have hdeg_inl2 : ∀ x : (S : Set (Fin 3 ⊕ ℕ)), x.1 = Sum.inl 2 → H.degree x ≤ 2 := by
    intro x hx
    rw [← H.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (H.neighborFinset x) Subtype.val_injective]
    refine (Finset.card_le_card (t := {Sum.inl 0, Sum.inl 1}) fun z hz ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hadj : splitCounterexampleGraph.Adj (Sum.inl 2) w.1 :=
      hx ▸ (H.mem_neighborFinset x w).mp hw
    rcases hadj with ⟨h0, _⟩ | ⟨hw0, _⟩ | ⟨h1, _⟩ | ⟨_, hw1⟩
    · cases h0
    · simp [hw0]
    · cases h1
    · simp [hw1]
  have hdeg_inr : ∀ (x : (S : Set (Fin 3 ⊕ ℕ))) (n : ℕ), x.1 = Sum.inr n → H.degree x ≤ 1 := by
    intro x n hx
    rw [← H.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (H.neighborFinset x) Subtype.val_injective]
    refine (Finset.card_le_card (t := {Sum.inl 0}) fun z hz ↦ ?_).trans (by simp)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hadj : splitCounterexampleGraph.Adj (Sum.inr n) w.1 :=
      hx ▸ (H.mem_neighborFinset x w).mp hw
    rcases hadj with ⟨h0, _⟩ | ⟨hw0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · cases h0
    · simp [hw0]
    · cases h1
    · cases h2
  have hdeg_inl0 : ∀ {x y : (S : Set (Fin 3 ⊕ ℕ))},
      x.1 = Sum.inl 0 → H.Adj x y → 2 ≤ H.degree x := by
    intro x y hx hxy
    by_contra hlt
    have hle1 : (H.neighborFinset x).card ≤ 1 := by
      rw [H.card_neighborFinset_eq_degree]; omega
    have hpair : ∀ w : (S : Set (Fin 3 ⊕ ℕ)), w = x ∨ w = y := fun w ↦ by
      by_cases hwx : w = x
      · exact Or.inl hwx
      · right
        have hw0 : w.1 ≠ Sum.inl 0 := fun h0 ↦ hwx (Subtype.ext (h0.trans hx.symm))
        have hwN : w ∈ H.neighborFinset x := (H.mem_neighborFinset x w).mpr (by
          change splitCounterexampleGraph.Adj x.1 w.1
          rw [hx]; exact Or.inl ⟨rfl, hw0⟩)
        have hyN : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr hxy
        exact Finset.card_le_one.mp hle1 w hwN y hyN
    have hxy_ne : x ≠ y := H.ne_of_adj hxy
    let f : (S : Set (Fin 3 ⊕ ℕ)) ≃ Fin 2 :=
      { toFun := fun w ↦ if w = x then 0 else 1
        invFun := fun i ↦ if i = 0 then x else y
        left_inv := fun w ↦ by
          rcases hpair w with rfl | rfl
          · simp
          · simp [hxy_ne.symm]
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [hxy_ne.symm] }
    refine hne ⟨⟨f, fun {a b} ↦ ?_⟩⟩
    rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
    · exact iff_of_false (by simp) (H.loopless.irrefl _)
    · exact iff_of_true (by simp; tauto) hxy
    · exact iff_of_true (by simp; tauto) hxy.symm
    · exact iff_of_false (by simp) (H.loopless.irrefl _)
  have hdeg_inl12 : ∀ {x y : (S : Set (Fin 3 ⊕ ℕ))},
      x.1 = Sum.inl 1 → y.1 = Sum.inl 2 → H.degree x = H.degree y := by
    intro x y hx hy
    have hxy : H.Adj x y := by
      change splitCounterexampleGraph.Adj x.1 y.1
      rw [hx, hy]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    by_cases h0 : Sum.inl 0 ∈ S
    · let z : (S : Set (Fin 3 ⊕ ℕ)) := ⟨Sum.inl 0, h0⟩
      have hNx : H.neighborFinset x = {z, y} := by
        ext w
        simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hw' : splitCounterexampleGraph.Adj (Sum.inl 1) w.1 := hx ▸ hw
          rcases hw' with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
          · cases h1
          · left; exact Subtype.ext h2
          · right; exact Subtype.ext (h2.trans hy.symm)
          · cases h3
        · rintro (rfl | rfl)
          · change splitCounterexampleGraph.Adj x.1 z.1
            rw [hx]; exact Or.inr (Or.inl ⟨rfl, by decide⟩)
          · exact hxy
      have hNy : H.neighborFinset y = {z, x} := by
        ext w
        simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hw' : splitCounterexampleGraph.Adj (Sum.inl 2) w.1 := hy ▸ hw
          rcases hw' with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h2⟩
          · cases h1
          · left; exact Subtype.ext h2
          · cases h3
          · right; exact Subtype.ext (h2.trans hx.symm)
        · rintro (rfl | rfl)
          · change splitCounterexampleGraph.Adj y.1 z.1
            rw [hy]; exact Or.inr (Or.inl ⟨rfl, by decide⟩)
          · exact hxy.symm
      have hzx : z ≠ x := fun h ↦ by
        have h' := congrArg Subtype.val h
        change Sum.inl 0 = x.1 at h'
        rw [hx] at h'; exact absurd h' (by decide)
      have hzy : z ≠ y := fun h ↦ by
        have h' := congrArg Subtype.val h
        change Sum.inl 0 = y.1 at h'
        rw [hy] at h'; exact absurd h' (by decide)
      rw [← H.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hNx, hNy,
        Finset.card_pair hzy, Finset.card_pair hzx]
    · have hNx : H.neighborFinset x = {y} := by
        ext w
        simp only [H.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hw
          have hw' : splitCounterexampleGraph.Adj (Sum.inl 1) w.1 := hx ▸ hw
          rcases hw' with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
          · cases h1
          · exact absurd (h2 ▸ w.2) h0
          · exact Subtype.ext (h2.trans hy.symm)
          · cases h3
        · rintro rfl; exact hxy
      have hNy : H.neighborFinset y = {x} := by
        ext w
        simp only [H.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hw
          have hw' : splitCounterexampleGraph.Adj (Sum.inl 2) w.1 := hy ▸ hw
          rcases hw' with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h2⟩
          · cases h1
          · exact absurd (h2 ▸ w.2) h0
          · cases h3
          · exact Subtype.ext (h2.trans hx.symm)
        · rintro rfl; exact hxy.symm
      rw [← H.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hNx, hNy,
        Finset.card_singleton, Finset.card_singleton]
  have hcol_inl0 : ∀ {a b : (S : Set (Fin 3 ⊕ ℕ))},
      a.1 = Sum.inl 0 → H.Adj a b → ω.weightedDegree a ≠ ω.weightedDegree b := by
    intro a b ha hab
    have ha_deg : 2 ≤ H.degree a := hdeg_inl0 ha hab
    have hwa : 5 ≤ ω.weightedDegree a := by
      rw [hdeg_eq a, ha]; dsimp only [splitCounterexampleVertexWeight]; omega
    have hb_ne : b.1 ≠ Sum.inl 0 := fun h0 ↦
      H.ne_of_adj hab (Subtype.ext (ha.trans h0.symm))
    have hwb : ω.weightedDegree b ≤ 4 := by
      rw [hdeg_eq b]
      rcases b with ⟨i | n, hbS⟩
      · fin_cases i
        · exact absurd rfl hb_ne
        · have hb1 : H.degree ⟨Sum.inl 1, hbS⟩ ≤ 2 := hdeg_inl1 ⟨Sum.inl 1, hbS⟩ rfl
          change splitCounterexampleVertexWeight (Sum.inl 1) + H.degree ⟨Sum.inl 1, hbS⟩ ≤ 4
          dsimp only [splitCounterexampleVertexWeight]; omega
        · have hb2 : H.degree ⟨Sum.inl 2, hbS⟩ ≤ 2 := hdeg_inl2 ⟨Sum.inl 2, hbS⟩ rfl
          change splitCounterexampleVertexWeight (Sum.inl 2) + H.degree ⟨Sum.inl 2, hbS⟩ ≤ 4
          dsimp only [splitCounterexampleVertexWeight]; omega
      · have hbn := hdeg_inr ⟨Sum.inr n, hbS⟩ n rfl
        dsimp only [splitCounterexampleVertexWeight]; omega
    omega
  refine ⟨ω, hlists, fun x y hxy ↦ ?_⟩
  have hadj : splitCounterexampleGraph.Adj x.1 y.1 := hxy
  rcases hadj with ⟨hx0, _⟩ | ⟨hy0, _⟩ | ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
  · exact hcol_inl0 hx0 hxy
  · exact (hcol_inl0 hy0 hxy.symm).symm
  · have hdeq := hdeg_inl12 hx1 hy2
    rw [hdeg_eq x, hdeg_eq y, hx1, hy2, hdeq]
    dsimp only [splitCounterexampleVertexWeight]; omega
  · have hdeq := hdeg_inl12 hy1 hx2
    rw [hdeg_eq x, hdeg_eq y, hx2, hy1, ← hdeq]
    dsimp only [splitCounterexampleVertexWeight]; omega

/-- `splitCounterexampleGraph` satisfies every hypothesis of `thm_general_of_bound` and hence
admits an infinitary total list weighting from `(splitCounterexampleLV, splitCounterexampleLE)`,
confirming that the statement holds even though the vertex-splitting proof fails. -/
theorem hasInfTotalListWeighting_splitCounterexampleGraph :
    HasInfTotalListWeighting splitCounterexampleGraph
      splitCounterexampleLV splitCounterexampleLE :=
  thm_general_of_bound hasNoIsolatedEdge_splitCounterexampleGraph
    splitCounterexampleLV splitCounterexampleLE
    isWeightListBound_splitCounterexampleGraph
    splitCounterexampleGraph_forall_induce_ne_k2

/-- The four-vertex path component $P_4$ (`0 — 1 — 2 — 3`) obtained by splitting `Sum.inl 0`
in `splitCounterexampleGraph` along its incident edges to `Sum.inl 1` and `Sum.inl 2`. -/
def splitComponentP4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- Definitional unfolding of `splitComponentP4`. -/
lemma splitComponentP4_def : splitComponentP4 = SimpleGraph.pathGraph 4 := rfl

/-- Adjacency characterization for `splitComponentP4`. -/
@[simp, grind =]
lemma splitComponentP4_adj (u v : Fin 4) :
    splitComponentP4.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
  SimpleGraph.pathGraph_adj

/-- Vertex list assignment inherited by `splitComponentP4` from `splitCounterexampleLV`:
`0 ↦ {3}`, `1 ↦ {2}`, `2 ↦ {1, 2}`, and `3 ↦ {3}`. -/
def splitComponentLV : Fin 4 → Finset ℕ
  | 0 => {3}
  | 1 => {2}
  | 2 => {1, 2}
  | 3 => {3}

@[simp, grind =]
lemma splitComponentLV_zero : splitComponentLV 0 = {3} := rfl

@[simp, grind =]
lemma splitComponentLV_one : splitComponentLV 1 = {2} := rfl

@[simp, grind =]
lemma splitComponentLV_two : splitComponentLV 2 = {1, 2} := rfl

@[simp, grind =]
lemma splitComponentLV_three : splitComponentLV 3 = {3} := rfl

/-- Edge list assignment inherited by `splitComponentP4` from `splitCounterexampleLE`: every
edge has singleton list `{1}`. -/
def splitComponentLE : splitComponentP4.edgeSet → Finset ℕ := fun _ ↦ {1}

@[simp, grind =]
lemma splitComponentLE_apply (e : splitComponentP4.edgeSet) : splitComponentLE e = {1} := rfl

/-- The path graph `SimpleGraph.pathGraph 4` has no isolated edge. -/
theorem hasNoIsolatedEdge_pathGraph_four : (SimpleGraph.pathGraph 4).HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals try exact absurd huv (by decide)
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inl ⟨2, by decide, by decide⟩
  · exact Or.inl ⟨0, by decide, by decide⟩
  · exact Or.inr ⟨0, by decide, by decide⟩
  · exact Or.inl ⟨1, by decide, by decide⟩
  · exact Or.inr ⟨1, by decide, by decide⟩

/-- The split component `splitComponentP4` has no isolated edge. -/
theorem hasNoIsolatedEdge_splitComponentP4 : splitComponentP4.HasNoIsolatedEdge :=
  hasNoIsolatedEdge_pathGraph_four

/-- The split component `splitComponentP4` is not isomorphic to $K_2$. -/
theorem not_nonempty_splitComponentP4_iso_k2 :
    ¬ Nonempty (splitComponentP4 ≃g (⊤ : SimpleGraph (Fin 2))) :=
  hasNoIsolatedEdge_splitComponentP4.not_nonempty_iso_top_fin_two

/-- The split component `splitComponentP4` admits no total list weighting from
`(splitComponentLV, splitComponentLE)`: any such weighting assigns `s(0) = 3 + 1 = 4` and
`s(1) = 2 + 1 + 1 = 4` across the edge `0 ~ 1`. -/
theorem not_hasTotalListWeighting_splitComponentP4 :
    ¬ splitComponentP4.HasTotalListWeighting splitComponentLV splitComponentLE := by
  let _ : DecidableRel splitComponentP4.Adj :=
    fun u v ↦ decidable_of_iff' _ (splitComponentP4_adj u v)
  intro h
  obtain ⟨ω, hlists, hcol⟩ := SimpleGraph.hasTotalListWeighting_iff.mp h
  have hv0 : ω.vertex 0 = 3 := Finset.mem_singleton.mp (hlists.1 0)
  have hv1 : ω.vertex 1 = 2 := Finset.mem_singleton.mp (hlists.1 1)
  have he : ∀ e : splitComponentP4.edgeSet, ω.edge e = 1 := fun e ↦
    Finset.mem_singleton.mp (hlists.2 e)
  have hget : ∀ {u v : Fin 4} (h : splitComponentP4.Adj u v), ω.edge.get u v h = 1 :=
    fun h ↦ he ⟨s(_, _), h⟩
  have hd0 : ω.weightedDegree 0 = 4 := by
    rw [SimpleGraph.TotalWeighting.weightedDegree_def, hv0,
      SimpleGraph.EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_four,
      dite_eq_right (by decide : ¬ splitComponentP4.Adj 0 0),
      dite_eq_left (by decide : splitComponentP4.Adj 0 1),
      dite_eq_right (by decide : ¬ splitComponentP4.Adj 0 2),
      dite_eq_right (by decide : ¬ splitComponentP4.Adj 0 3), hget]; rfl
  have hd1 : ω.weightedDegree 1 = 4 := by
    rw [SimpleGraph.TotalWeighting.weightedDegree_def, hv1,
      SimpleGraph.EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_four,
      dite_eq_left (by decide : splitComponentP4.Adj 1 0),
      dite_eq_right (by decide : ¬ splitComponentP4.Adj 1 1),
      dite_eq_left (by decide : splitComponentP4.Adj 1 2),
      dite_eq_right (by decide : ¬ splitComponentP4.Adj 1 3), hget, hget]; rfl
  exact hcol (by decide : splitComponentP4.Adj 0 1) (hd0.trans hd1.symm)

/-! ### 2. Induced Subgraphs With Isolated Edges in $P_4$ -/

/-- The induced subgraph of `SimpleGraph.pathGraph 4` on `{0, 1, 3}` (isomorphic to
$K_2 \sqcup K_1$) is not isomorphic to $K_2$. -/
theorem not_nonempty_induce_pathGraph_four_iso_k2 :
    ¬ Nonempty (((SimpleGraph.pathGraph 4).induce (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))) ≃g
      (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨φ⟩
  have hab : (φ ⟨0, by decide⟩).1 ≠ (φ ⟨1, by decide⟩).1 := fun h ↦ by
    have h' := φ.injective (Fin.ext h); cases h'
  have hac : (φ ⟨0, by decide⟩).1 ≠ (φ ⟨3, by decide⟩).1 := fun h ↦ by
    have h' := φ.injective (Fin.ext h); cases h'
  have hbc : (φ ⟨1, by decide⟩).1 ≠ (φ ⟨3, by decide⟩).1 := fun h ↦ by
    have h' := φ.injective (Fin.ext h); cases h'
  have ha := (φ ⟨0, by decide⟩).isLt
  have hb := (φ ⟨1, by decide⟩).isLt
  have hc := (φ ⟨3, by decide⟩).isLt
  omega

/-- The induced subgraph of `SimpleGraph.pathGraph 4` on `{0, 1, 3}` contains an isolated edge
between `0` and `1`. -/
theorem not_hasNoIsolatedEdge_induce_pathGraph_four :
    ¬ ((SimpleGraph.pathGraph 4).induce
      (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))).HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  push Not
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_, ?_⟩
  · rintro ⟨w, hw⟩ hne hadj
    change (SimpleGraph.pathGraph 4).Adj 0 w at hadj
    fin_cases w
    · exact absurd hadj (by decide)
    · exact hne (Subtype.ext rfl)
    · exact absurd hw (by decide)
    · exact absurd hadj (by decide)
  · rintro ⟨w, hw⟩ hne hadj
    change (SimpleGraph.pathGraph 4).Adj 1 w at hadj
    fin_cases w
    · exact hne (Subtype.ext rfl)
    · exact absurd hadj (by decide)
    · exact absurd hw (by decide)
    · exact absurd hadj (by decide)

/-- The induced subgraph of `SimpleGraph.pathGraph 4` on `{0, 1, 3}` admits no vertex-coloring
`3`-edge-weighting, so the finite 1-2-3 theorem cannot be applied to it directly. -/
theorem not_hasVertexColoringWeighting_induce_pathGraph_four :
    ¬ ((SimpleGraph.pathGraph 4).induce
      (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))).HasVertexColoringWeighting 3 :=
  fun h ↦ not_hasNoIsolatedEdge_induce_pathGraph_four h.hasNoIsolatedEdge

/-- The induced subgraph of `SimpleGraph.pathGraph 4` on `{0, 1, 3}` admits no total list
weighting from `(fun _ ↦ {1}, fun _ ↦ {1, 2, 3, 4, 5})`, so the finite `(1, 5)` list theorem
cannot be applied to it directly. -/
theorem not_hasTotalListWeighting_induce_pathGraph_four_one_five :
    ¬ ((SimpleGraph.pathGraph 4).induce
      (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))).HasTotalListWeighting
      (fun _ ↦ {1}) (fun _ ↦ {1, 2, 3, 4, 5}) := by
  classical
  let H := (SimpleGraph.pathGraph 4).induce (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  intro h
  obtain ⟨ω, hlists, hcol⟩ := SimpleGraph.hasTotalListWeighting_iff.mp h
  let v₀ : (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := ⟨0, by decide⟩
  let v₁ : (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := ⟨1, by decide⟩
  have h01 : H.Adj v₀ v₁ := SimpleGraph.pathGraph_adj.mpr (by decide)
  have hv₀ : ω.vertex v₀ = 1 := Finset.mem_singleton.mp (hlists.1 v₀)
  have hv₁ : ω.vertex v₁ = 1 := Finset.mem_singleton.mp (hlists.1 v₁)
  have hu₀ : ∀ w, H.Adj v₀ w → w = v₁ := by
    rintro ⟨w, hw⟩ hadj
    change (SimpleGraph.pathGraph 4).Adj 0 w at hadj
    fin_cases w
    · exact absurd hadj (by decide)
    · rfl
    · exact absurd hw (by decide)
    · exact absurd hadj (by decide)
  have hu₁ : ∀ w, H.Adj v₁ w → w = v₀ := by
    rintro ⟨w, hw⟩ hadj
    change (SimpleGraph.pathGraph 4).Adj 1 w at hadj
    fin_cases w
    · rfl
    · exact absurd hadj (by decide)
    · exact absurd hw (by decide)
    · exact absurd hadj (by decide)
  have hd₀ : ω.weightedDegree v₀ = 1 + ω.edge.get v₀ v₁ h01 := by
    rw [SimpleGraph.TotalWeighting.weightedDegree_def, hv₀,
      SimpleGraph.EdgeLabeling.weightedDegree_of_unique_adj ω.edge h01 hu₀]
  have hd₁ : ω.weightedDegree v₁ = 1 + ω.edge.get v₀ v₁ h01 := by
    rw [SimpleGraph.TotalWeighting.weightedDegree_def, hv₁,
      SimpleGraph.EdgeLabeling.weightedDegree_of_unique_adj ω.edge h01.symm hu₁,
      SimpleGraph.EdgeLabeling.get_comm]
  exact hcol h01 (hd₀.trans hd₁.symm)

/-! ### 3. Isolated-Edge Counterexample for Section 3 Deduction of `(2, 3)` List Weightings -/

/-- The complete graph $K_2$ satisfies the `(2, 3)` list-size hypotheses while violating the
no-isolated-edge hypothesis of the general compactness theorem. -/
theorem erratum_k2_satisfies_list1_hypotheses_not_general :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasNoIsolatedEdge ∧
      (∀ _ : Fin 2, 2 ≤ ({1, 2} : Finset ℕ).card) ∧
      (∀ _ : (⊤ : SimpleGraph (Fin 2)).edgeSet, 3 ≤ ({1, 2, 3} : Finset ℕ).card) :=
  ⟨SimpleGraph.not_hasNoIsolatedEdge_top_fin_two, fun _ ↦ by decide, fun _ ↦ by decide⟩

end Papers.arxiv_2304_10208
