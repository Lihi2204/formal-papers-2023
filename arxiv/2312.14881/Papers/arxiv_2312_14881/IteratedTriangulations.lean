module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety
public import PaperLib.Combinatorics.SimpleGraph.IteratedTriangulation

import Papers.arxiv_2312_14881.Defs

/-!
# Interval Coloring Impropriety of Iterated Triangulations (`arXiv:2312.14881`, Section 4.2)

Formalizes the upper bound on the interval coloring impropriety of the `n`-th iterated
triangulation `SimpleGraph.iteratedTriangulation n` (`Tr(n)`) for `n ≥ 1`, together with the
`n = 0` sharpness remark (`Tr(0) = K_3` has impropriety `2 > ⌈2/3⌉`) and the `n = 1` concrete
witness (`Tr(1)` has impropriety `1`).

## Main declarations

- `Papers.arxiv_2312_14881.iteratedTriangulationColoring`: `ℕ`-valued opposite-edge `3`-coloring
  of `iteratedTriangulation n`.
- `Papers.arxiv_2312_14881.isImproperIntervalColoring_iteratedTriangulation`: proves that for
  `1 ≤ n`, `iteratedTriangulationColoring n` is a `((iteratedTriangulation n).maxDegree + 2) / 3`-
  improper interval coloring.
- `Papers.arxiv_2312_14881.intervalColoringImpropriety_iteratedTriangulation_le`:
  `(iteratedTriangulation n).intervalColoringImpropriety` is at most
  `((iteratedTriangulation n).maxDegree + 2) / 3` for `1 ≤ n`.
- `Papers.arxiv_2312_14881.intervalColoringImpropriety_iteratedTriangulation_zero`,
  `Papers.arxiv_2312_14881.sharpness_iteratedTriangulation_zero`,
  `Papers.arxiv_2312_14881.intervalColoringImpropriety_iteratedTriangulation_one`:
  `Tr(0) = K_3` sharpness (`2 > 1`) and `Tr(1) ≃g K_4` (`= 1`) evaluation.

## Source correspondence

Formalizes Section 4.2 (`May_30_Interval_Coloring.tex:709-791`) of `arXiv:2312.14881v1`:
- Theorem (`May_30_Interval_Coloring.tex:767-788`):
  `intervalColoringImpropriety_iteratedTriangulation_le` and
  `isImproperIntervalColoring_iteratedTriangulation`.
- Remark on `Tr(0)` (`May_30_Interval_Coloring.tex:790`):
  `intervalColoringImpropriety_iteratedTriangulation_zero` and
  `sharpness_iteratedTriangulation_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-- The `ℕ`-valued opposite-edge `3`-coloring of `iteratedTriangulation n` obtained by embedding
`Fin 3` into `ℕ`. -/
def iteratedTriangulationColoring (n : ℕ) :
    (iteratedTriangulation n).EdgeLabeling ℕ :=
  (iteratedTriangulationOppositeColor n).compRight Fin.val

lemma iteratedTriangulationColoring_def (n : ℕ) :
    iteratedTriangulationColoring n =
      (iteratedTriangulationOppositeColor n).compRight Fin.val := by
  unfold iteratedTriangulationColoring
  rfl

@[simp]
lemma iteratedTriangulationColoring_get {n : ℕ}
    {u v : IteratedTriangulationVertex n} (h : (iteratedTriangulation n).Adj u v) :
    (iteratedTriangulationColoring n).get u v h =
      ((iteratedTriangulationOppositeColor n).get u v h).val := by
  unfold iteratedTriangulationColoring
  rfl

/-- For `n ≥ 1`, every vertex of `iteratedTriangulation n` sees all three colors `{0, 1, 2}`
under `iteratedTriangulationColoring n`. -/
lemma incidentColorSet_iteratedTriangulationColoring {n : ℕ} (hn : 1 ≤ n)
    (v : IteratedTriangulationVertex n) :
    (iteratedTriangulationColoring n).incidentColorSet v = Set.Icc 0 2 := by
  rw [iteratedTriangulationColoring_def, EdgeLabeling.incidentColorSet_compRight]
  ext c
  simp only [Set.mem_image, EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc,
    Nat.zero_le, true_and]
  constructor
  · rintro ⟨i, _, rfl⟩
    omega
  · intro hc
    let i : Fin 3 := ⟨c, by omega⟩
    have hpos : 0 < iteratedTriangulationColorCount n v i :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_iteratedTriangulationColorCount hn v i)
    rw [iteratedTriangulationColorCount_eq_card] at hpos
    obtain ⟨w, hw⟩ := Fintype.card_pos_iff.mp hpos
    rw [EdgeLabeling.labelGraph_adj] at hw
    have hadj : (iteratedTriangulation n).Adj v w := hw.1
    have hcol : (iteratedTriangulationOppositeColor n).get v w hadj = i := by
      rw [EdgeLabeling.get_eq]
      exact hw.2
    exact ⟨i, ⟨w, hadj, hcol⟩, rfl⟩

/-- For `n ≥ 1`, the opposite-edge `3`-coloring is a
`((iteratedTriangulation n).maxDegree + 2) / 3`-improper interval edge coloring. -/
theorem isImproperIntervalColoring_iteratedTriangulation {n : ℕ} (hn : 1 ≤ n) :
    (iteratedTriangulation n).IsImproperIntervalColoring
      (((iteratedTriangulation n).maxDegree + 2) / 3)
      (iteratedTriangulationColoring n) := by
  refine ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · rw [incidentColorSet_iteratedTriangulationColoring hn v]
    exact Set.ordConnected_Icc
  · refine ⟨(iteratedTriangulationColoring n).finite_incidentColorNeighbors_of_finite v c, ?_⟩
    by_cases hc : c < 3
    · let i : Fin 3 := ⟨c, hc⟩
      have hci : c = i.val := rfl
      rw [hci, iteratedTriangulationColoring_def,
        EdgeLabeling.incidentColorNeighbors_compRight_of_injective _ Fin.val_injective]
      rw [EdgeLabeling.incidentColorNeighbors_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      have hcard : Fintype.card
            ↥(((iteratedTriangulationOppositeColor n).labelGraph i).neighborSet v) =
          iteratedTriangulationColorCount n v i := by
        rw [iteratedTriangulationColorCount_eq_card]
        rfl
      rw [hcard]
      exact (iteratedTriangulationColorCount_le_degree_add_two_div_three n v i).trans
        (Nat.div_le_div_right (Nat.add_le_add_right
          ((iteratedTriangulation n).degree_le_maxDegree v) 2))
    · rw [iteratedTriangulationColoring_def,
        EdgeLabeling.incidentColorNeighbors_compRight_eq_empty _ Fin.val v
          (fun ⟨i, hi⟩ ↦ hc (hi ▸ i.isLt))]
      simp

/-- **Iterated Triangulation Bound**: for every `n ≥ 1`,
`(iteratedTriangulation n).intervalColoringImpropriety` is at most
`((iteratedTriangulation n).maxDegree + 2) / 3`. -/
theorem intervalColoringImpropriety_iteratedTriangulation_le (n : ℕ) (hn : 1 ≤ n) :
    (iteratedTriangulation n).intervalColoringImpropriety ≤
      ((iteratedTriangulation n).maxDegree + 2) / 3 :=
  intervalColoringImpropriety_le (isImproperIntervalColoring_iteratedTriangulation hn)

/-- At `n = 0`, `iteratedTriangulation 0` is isomorphic to `K_3`, so its interval coloring
impropriety is `2`. -/
theorem intervalColoringImpropriety_iteratedTriangulation_zero :
    (iteratedTriangulation 0).intervalColoringImpropriety = 2 :=
  iteratedTriangulationZeroIso.intervalColoringImpropriety_eq.trans
    intervalColoringImpropriety_top_fin_three

/-- Sharpness at `n = 0`: the condition `n ≥ 1` in
`intervalColoringImpropriety_iteratedTriangulation_le` is sharp, since
`((iteratedTriangulation 0).maxDegree + 2) / 3 = 1` while
`(iteratedTriangulation 0).intervalColoringImpropriety = 2`. -/
theorem sharpness_iteratedTriangulation_zero :
    ((iteratedTriangulation 0).maxDegree + 2) / 3 <
      (iteratedTriangulation 0).intervalColoringImpropriety := by
  have hmax : (iteratedTriangulation 0).maxDegree = 2 := by
    have hreg : (iteratedTriangulation 0).IsRegularOfDegree 2 := fun v ↦ by
      have h := iteratedTriangulationZeroIso.degree_eq v
      rw [← h]
      exact (IsRegularOfDegree.top (V := Fin 3)) _
    exact hreg.maxDegree_eq
  rw [hmax, intervalColoringImpropriety_iteratedTriangulation_zero]
  decide

/-- Concrete witness at `n = 1`: `Tr(1) ≃g K_4` is `3`-regular and hence has interval coloring
impropriety `1`, achieving equality in `intervalColoringImpropriety_iteratedTriangulation_le`. -/
theorem intervalColoringImpropriety_iteratedTriangulation_one :
    (iteratedTriangulation 1).intervalColoringImpropriety = 1 := by
  have hdeg : ∀ v : IteratedTriangulationVertex 1, (iteratedTriangulation 1).degree v = 3 := by
    intro v
    rw [← sum_iteratedTriangulationColorCount, Fin.sum_univ_three]
    simp_rw [iteratedTriangulationColorCount_one]
  have hreg : (iteratedTriangulation 1).IsRegularOfDegree 3 := hdeg
  have hmax : (iteratedTriangulation 1).maxDegree = 3 := hreg.maxDegree_eq
  have hle : (iteratedTriangulation 1).intervalColoringImpropriety ≤ 1 := by
    have h := intervalColoringImpropriety_iteratedTriangulation_le 1 le_rfl
    rw [hmax] at h
    exact h
  have hne : iteratedTriangulation 1 ≠ ⊥ := by
    intro hbot
    have hpos : 0 < ((iteratedTriangulation 1).neighborFinset (.inr ())).card := by
      rw [card_neighborFinset_eq_degree, hdeg]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hadj : (iteratedTriangulation 1).Adj (.inr ()) u := (mem_neighborFinset _ _ _).mp hu
    rw [hbot] at hadj
    exact hadj
  have hge := one_le_intervalColoringImpropriety_iff.mpr hne
  omega

end Papers.arxiv_2312_14881
