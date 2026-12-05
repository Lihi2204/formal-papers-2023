module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10861.ForestMapping
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators

/-!
# Zhang's Dynamic Programming Equations for CUTED (`arXiv:2308.10861`, Section 3.1)

Formalizes Zhang's recursive dynamic-programming equations (`recursive-equations`,
`main.tex:274-288`) on unlabeled unordered rooted trees, and proves unconditionally under standard
Lean axioms that Zhang's DP distance equals the Constrained Unordered Tree Edit Distance
`cutedDist`.

## Main definitions

* `zhangDistPair`, `zhangDist`, `zhangForestDist`, `zhangFM`: exact mutual recursive dynamic
  programming equations (`recursive-equations`, `main.tex:274-288`).

## Main results

* `zhangDist_eq`, `zhangForestDist_eq`: exact recursive equations (`recursive-equations`).
* `zhangDist_eq_zhangForestDist`: for unlabeled trees (`d(v, w) = 0`), `δ(v, w) = δ_F(v, w)`.
* `zhangDist_apply_le_add_one`: one-step Lipschitz bound across all four edit operations.
* `zhangDist_eq_cutedDist`: `zhangDist T₁ T₂ = cutedDist T₁.toUnordered T₂.toUnordered`
  (Zhang 1996).
* `zhangDist_mod_two`, `zhangDist_lt_add_size`: parity and strict upper bound used in MCF updates.
-/

public section

namespace Papers.arxiv_2308_10861

open OTree

/-! ### 1. Zhang's Recursive DP Equations (`recursive-equations`, `main.tex:274-288`) -/

private theorem size_child_fin_lt (T : OTree) (i : Fin T.children.length) :
    T.children[i].size < T.size :=
  size_child_lt' (T := T) (List.getElem_mem i.2)

private theorem size_child_val_lt (T : OTree) (i : Fin T.children.length) :
    T.children[i.1].size < T.size :=
  size_child_lt' (T := T) (List.getElem_mem i.2)

private theorem size_node_child_fin_lt (cs : List OTree) (i : Fin cs.length) :
    cs[i].size < (OTree.node cs).size :=
  size_child_lt (List.getElem_mem i.2)

private theorem size_node_child_val_lt (cs : List OTree) (i : Fin cs.length) :
    cs[i.1].size < (OTree.node cs).size :=
  size_child_lt (List.getElem_mem i.2)

/-- Simultaneous recursive computation of Zhang's subtree distance `δ(T₁, T₂)` (first component)
and forest distance `δ_F(T₁, T₂)` (second component) matching `recursive-equations`
(`main.tex:274-288`) verbatim for unlabeled trees (`d(v, w) = 0`). -/
noncomputable def zhangDistPair (T₁ T₂ : OTree) : ℕ × ℕ :=
  let fm := minForestMappingCost
    (fun (i : Fin T₁.children.length) (j : Fin T₂.children.length) =>
      have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
      have hterm₂ : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
      (zhangDistPair T₁.children[i] T₂.children[j]).1)
    (fun i => T₁.children[i].size)
    (fun j => T₂.children[j].size)
  let fB1 := (List.finRange T₂.children.length).map fun (j : Fin T₂.children.length) =>
    have hterm : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
    (T₂.size - T₂.children[j].size) + (zhangDistPair T₁ T₂.children[j]).2
  let fB2 := (List.finRange T₁.children.length).map fun (i : Fin T₁.children.length) =>
    have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    (T₁.size - T₁.children[i].size) + (zhangDistPair T₁.children[i] T₂).2
  let df := listMin (listMin fm fB1) fB2
  let tB1 := (List.finRange T₂.children.length).map fun (j : Fin T₂.children.length) =>
    have hterm : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
    (T₂.size - T₂.children[j].size) + (zhangDistPair T₁ T₂.children[j]).1
  let tB2 := (List.finRange T₁.children.length).map fun (i : Fin T₁.children.length) =>
    have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    (T₁.size - T₁.children[i].size) + (zhangDistPair T₁.children[i] T₂).1
  let dt := listMin (listMin df tB1) tB2
  (dt, df)
termination_by T₁.size + T₂.size

/-- Zhang's recursive tree edit distance `δ(T₁, T₂)` (`recursive-equations`, `main.tex:276`). -/
noncomputable def zhangDist (T₁ T₂ : OTree) : ℕ :=
  (zhangDistPair T₁ T₂).1

/-- Zhang's recursive forest edit distance `δ_F(T₁, T₂)` (`recursive-equations`, `main.tex:281`). -/
noncomputable def zhangForestDist (T₁ T₂ : OTree) : ℕ :=
  (zhangDistPair T₁ T₂).2

/-- Optimal forest mapping cost `δ_FM(T₁, T₂)` (`main.tex:284, 299`). -/
noncomputable def zhangFM (T₁ T₂ : OTree) : ℕ :=
  minForestMappingCost
    (fun (i : Fin T₁.children.length) (j : Fin T₂.children.length) =>
      zhangDist T₁.children[i] T₂.children[j])
    (fun i => T₁.children[i].size)
    (fun j => T₂.children[j].size)

/-- Semantic unfolding equation for `zhangFM` in terms of `minForestMappingCost`. -/
theorem zhangFM_eq_minForestMappingCost (T₁ T₂ : OTree) :
    zhangFM T₁ T₂ =
      minForestMappingCost
        (fun (i : Fin T₁.children.length) (j : Fin T₂.children.length) =>
          zhangDist T₁.children[i] T₂.children[j])
        (fun i => T₁.children[i].size)
        (fun j => T₂.children[j].size) := by
  rfl

/-- Exact second equation of `recursive-equations` (`main.tex:281-285`). -/
theorem zhangForestDist_eq (T₁ T₂ : OTree) :
    zhangForestDist T₁ T₂ =
      listMin
        (listMin (zhangFM T₁ T₂)
          ((List.finRange T₂.children.length).map fun j =>
            (T₂.size - T₂.children[j].size) + zhangForestDist T₁ T₂.children[j]))
        ((List.finRange T₁.children.length).map fun i =>
          (T₁.size - T₁.children[i].size) + zhangForestDist T₁.children[i] T₂) := by
  unfold zhangForestDist zhangFM zhangDist
  conv_lhs => unfold zhangDistPair

/-- Exact first equation of `recursive-equations` (`main.tex:276-280`). -/
theorem zhangDist_eq (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ =
      listMin
        (listMin (zhangForestDist T₁ T₂)
          ((List.finRange T₂.children.length).map fun j =>
            (T₂.size - T₂.children[j].size) + zhangDist T₁ T₂.children[j]))
        ((List.finRange T₁.children.length).map fun i =>
          (T₁.size - T₁.children[i].size) + zhangDist T₁.children[i] T₂) := by
  rw [zhangForestDist_eq]
  unfold zhangForestDist zhangFM zhangDist
  conv_lhs => unfold zhangDistPair

/-- Integer-form branch-1 identity verifying `main.tex:277` and `main.tex:282`:
`δ(Θ, w) + (δ(v, w_j) - δ(Θ, w_j)) = (#w - #w_j) + δ(v, w_j)` in `ℤ`. -/
theorem zhang_branch_int_eq (T₂ : OTree) (j : Fin T₂.children.length) (d : ℕ) :
    (T₂.size : ℤ) + ((d : ℤ) - (T₂.children[j].size : ℤ)) =
      (((T₂.size - T₂.children[j].size) + d : ℕ) : ℤ) := by
  have hlt : T₂.children[j].size < T₂.size := size_child_fin_lt T₂ j
  omega

/-- On unlabeled trees (`d(v, w) = 0`), Zhang's tree distance and forest distance coincide
identically: `δ(v, w) = δ_F(v, w)`. -/
theorem zhangDist_eq_zhangForestDist (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ = zhangForestDist T₁ T₂ := by
  rw [zhangDist_eq, zhangForestDist_eq]
  have h1 : ((List.finRange T₂.children.length).map fun j =>
      (T₂.size - T₂.children[j].size) + zhangDist T₁ T₂.children[j]) =
      ((List.finRange T₂.children.length).map fun j =>
        (T₂.size - T₂.children[j].size) + zhangForestDist T₁ T₂.children[j]) := by
    congr 1; funext j
    have hterm : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
    rw [zhangDist_eq_zhangForestDist T₁ T₂.children[j]]
  have h2 : ((List.finRange T₁.children.length).map fun i =>
      (T₁.size - T₁.children[i].size) + zhangDist T₁.children[i] T₂) =
      ((List.finRange T₁.children.length).map fun i =>
        (T₁.size - T₁.children[i].size) + zhangForestDist T₁.children[i] T₂) := by
    congr 1; funext i
    have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    rw [zhangDist_eq_zhangForestDist T₁.children[i] T₂]
  rw [h1, h2]
  apply le_antisymm
  · exact (listMin_le_base _ _).trans (listMin_le_base _ _)
  · rw [le_listMin_iff, le_listMin_iff]
    refine ⟨⟨le_rfl, fun x hx => ?_⟩, fun x hx => ?_⟩
    · exact (listMin_le_base _ _).trans (listMin_le_of_mem hx)
    · exact listMin_le_of_mem hx
termination_by T₁.size + T₂.size

/-- Compact characterization of `zhangDist` directly in terms of `zhangFM` and the two child
branches. -/
theorem zhangDist_eq_min (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ =
      listMin
        (listMin (zhangFM T₁ T₂)
          ((List.finRange T₂.children.length).map fun j =>
            (T₂.size - T₂.children[j].size) + zhangDist T₁ T₂.children[j]))
        ((List.finRange T₁.children.length).map fun i =>
          (T₁.size - T₁.children[i].size) + zhangDist T₁.children[i] T₂) := by
  rw [zhangDist_eq_zhangForestDist, zhangForestDist_eq]
  congr 1
  · congr 1
    congr 1; funext j; rw [zhangDist_eq_zhangForestDist]
  · congr 1; funext i; rw [zhangDist_eq_zhangForestDist]

theorem zhangDist_le_zhangFM (T₁ T₂ : OTree) : zhangDist T₁ T₂ ≤ zhangFM T₁ T₂ := by
  rw [zhangDist_eq_min]
  exact (listMin_le_base _ _).trans (listMin_le_base _ _)

theorem zhangDist_le_branch_right (T₁ T₂ : OTree) (j : Fin T₂.children.length) :
    zhangDist T₁ T₂ ≤ (T₂.size - T₂.children[j].size) + zhangDist T₁ T₂.children[j] := by
  rw [zhangDist_eq_min]
  exact (listMin_le_base _ _).trans
    (listMin_le_of_mem (List.mem_map_of_mem (List.mem_finRange j)))

theorem zhangDist_le_branch_left (T₁ T₂ : OTree) (i : Fin T₁.children.length) :
    zhangDist T₁ T₂ ≤ (T₁.size - T₁.children[i].size) + zhangDist T₁.children[i] T₂ := by
  rw [zhangDist_eq_min]
  exact listMin_le_of_mem (List.mem_map_of_mem (List.mem_finRange i))

theorem zhangDist_cases (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ = zhangFM T₁ T₂ ∨
    (∃ j : Fin T₂.children.length,
      zhangDist T₁ T₂ = (T₂.size - T₂.children[j].size) + zhangDist T₁ T₂.children[j]) ∨
    (∃ i : Fin T₁.children.length,
      zhangDist T₁ T₂ = (T₁.size - T₁.children[i].size) + zhangDist T₁.children[i] T₂) := by
  rw [zhangDist_eq_min]
  rcases listMin_eq_or_mem _ _ with h | ⟨x, hx, h⟩
  · rw [h]
    rcases listMin_eq_or_mem _ _ with h' | ⟨y, hy, h'⟩
    · exact Or.inl h'
    · rw [List.mem_map] at hy
      obtain ⟨j, _, rfl⟩ := hy
      exact Or.inr (Or.inl ⟨j, h'⟩)
  · rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Or.inr (Or.inr ⟨i, h⟩)

private theorem list_map_sum_eq_fin_sum {α : Type*} (f : α → ℕ) : (l : List α) →
    (l.map f).sum = ∑ i : Fin l.length, f l[i]
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.sum_cons, list_map_sum_eq_fin_sum f rest]
    change f a + ∑ i : Fin rest.length, f rest[i] = ∑ i : Fin (rest.length + 1), f (a :: rest)[i]
    rw [Fin.sum_univ_succ]
    rfl

private theorem sum_children_size (T : OTree) :
    (∑ i : Fin T.children.length, T.children[i].size) = T.size - 1 := by
  rw [← list_map_sum_eq_fin_sum size T.children]
  cases T with
  | node cs => simp [children_node, size_node]

theorem zhangDist_le_add_size_sub_two (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ ≤ T₁.size + T₂.size - 2 := by
  have h1 := (zhangDist_le_zhangFM T₁ T₂).trans
    (minForestMappingCost_le _ _ _ (ForestMapping.empty _ _))
  rw [ForestMapping.cost_empty, sum_children_size T₁, sum_children_size T₂] at h1
  have := T₁.size_pos
  have := T₂.size_pos
  omega

theorem zhangDist_symm (T₁ T₂ : OTree) : zhangDist T₁ T₂ = zhangDist T₂ T₁ := by
  have hfm : zhangFM T₁ T₂ = zhangFM T₂ T₁ := by
    unfold zhangFM
    rw [← minForestMappingCost_symm]
    congr 1; funext j i
    have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    have hterm₂ : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
    exact zhangDist_symm T₁.children[i] T₂.children[j]
  apply le_antisymm
  · rcases zhangDist_cases T₂ T₁ with h | ⟨i, h⟩ | ⟨j, h⟩
    · rw [h, ← hfm]; exact zhangDist_le_zhangFM T₁ T₂
    · rw [h]
      have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
      rw [← zhangDist_symm T₁.children[i] T₂]
      exact zhangDist_le_branch_left T₁ T₂ i
    · rw [h]
      have hterm : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
      rw [← zhangDist_symm T₁ T₂.children[j]]
      exact zhangDist_le_branch_right T₁ T₂ j
  · rcases zhangDist_cases T₁ T₂ with h | ⟨j, h⟩ | ⟨i, h⟩
    · rw [h, hfm]; exact zhangDist_le_zhangFM T₂ T₁
    · rw [h]
      have hterm : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
      rw [zhangDist_symm T₁ T₂.children[j]]
      exact zhangDist_le_branch_left T₂ T₁ j
    · rw [h]
      have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
      rw [zhangDist_symm T₁.children[i] T₂]
      exact zhangDist_le_branch_right T₂ T₁ i
termination_by T₁.size + T₂.size

theorem zhangDist_leaf_right (T : OTree) : zhangDist T leaf = T.size - 1 := by
  apply le_antisymm
  · have h := zhangDist_le_add_size_sub_two T leaf
    simp only [size_leaf] at h
    omega
  · rcases zhangDist_cases T leaf with h | ⟨j, _⟩ | ⟨i, h⟩
    · rw [h]
      refine le_minForestMappingCost _ _ _ fun M => ?_
      have hp : M.pairs = ∅ := by
        ext ⟨_, j⟩; exact Fin.elim0 j
      have hL : M.unmatchedLeft = Finset.univ := by
        ext i
        simp only [ForestMapping.mem_unmatchedLeft_iff, Finset.mem_univ, iff_true]
        intro j; exact Fin.elim0 j
      simp only [ForestMapping.cost_eq, hp, Finset.sum_empty, zero_add, hL, sum_children_size T]
      omega
    · exact Fin.elim0 j
    · rw [h]
      have hterm : T.children[i.1].size < T.size := size_child_val_lt T i
      rw [zhangDist_leaf_right T.children[i]]
      have := T.children[i].size_pos
      omega
termination_by T.size

theorem zhangDist_leaf_left (T : OTree) : zhangDist leaf T = T.size - 1 := by
  rw [zhangDist_symm, zhangDist_leaf_right]

theorem zhangDist_iso_congr {T₁ T₂ T₁' T₂' : OTree} (h₁ : T₁.Iso T₁') (h₂ : T₂.Iso T₂') :
    zhangDist T₁ T₂ = zhangDist T₁' T₂' := by
  cases h₁ with
  | node e₁ he₁ =>
    cases h₂ with
    | node e₂ he₂ =>
      rename_i cs₁ cs₁' cs₂ cs₂'
      have hsz₁ : (OTree.node cs₁).size = (OTree.node cs₁').size :=
        (OTree.Iso.node e₁ he₁).size_eq
      have hsz₂ : (OTree.node cs₂).size = (OTree.node cs₂').size :=
        (OTree.Iso.node e₂ he₂).size_eq
      have hfm : zhangFM (.node cs₁) (.node cs₂) = zhangFM (.node cs₁') (.node cs₂') := by
        simp only [zhangFM, children_node]
        rw [← minForestMappingCost_congr_equiv e₁ e₂]
        congr 1
        · funext i j
          have hterm : cs₁[i.1].size < 1 + (cs₁.map size).sum := by
            have := size_node_child_val_lt cs₁ i; rwa [size_node] at this
          have hterm : cs₂[j.1].size < 1 + (cs₂.map size).sum := by
            have := size_node_child_val_lt cs₂ j; rwa [size_node] at this
          exact zhangDist_iso_congr (he₁ i) (he₂ j)
        · funext i; exact (he₁ i).size_eq
        · funext j; exact (he₂ j).size_eq
      apply le_antisymm
      · rcases zhangDist_cases (.node cs₁') (.node cs₂') with h | ⟨j', h⟩ | ⟨i', h⟩
        · rw [h, ← hfm]; exact zhangDist_le_zhangFM _ _
        · simp only [children_node] at h
          rw [h]
          let j : Fin cs₂.length := e₂.symm j'
          have hj_iso : cs₂[j].Iso cs₂'[j'] := by
            have hget : cs₂'[e₂ j] = cs₂'[j'] :=
              congrArg (fun k : Fin cs₂'.length => cs₂'[k]) (e₂.apply_symm_apply j')
            exact hget ▸ he₂ j
          have hterm : cs₂[j.1].size < 1 + (cs₂.map size).sum := by
            have := size_node_child_val_lt cs₂ j; rwa [size_node] at this
          have hrec := zhangDist_iso_congr (OTree.Iso.node e₁ he₁) hj_iso
          have hle := zhangDist_le_branch_right (.node cs₁) (.node cs₂) j
          simp only [children_node] at hle
          rw [hsz₂, hj_iso.size_eq, hrec] at hle
          exact hle
        · simp only [children_node] at h
          rw [h]
          let i : Fin cs₁.length := e₁.symm i'
          have hi_iso : cs₁[i].Iso cs₁'[i'] := by
            have hget : cs₁'[e₁ i] = cs₁'[i'] :=
              congrArg (fun k : Fin cs₁'.length => cs₁'[k]) (e₁.apply_symm_apply i')
            exact hget ▸ he₁ i
          have hterm : cs₁[i.1].size < 1 + (cs₁.map size).sum := by
            have := size_node_child_val_lt cs₁ i; rwa [size_node] at this
          have hrec := zhangDist_iso_congr hi_iso (OTree.Iso.node e₂ he₂)
          have hle := zhangDist_le_branch_left (.node cs₁) (.node cs₂) i
          simp only [children_node] at hle
          rw [hsz₁, hi_iso.size_eq, hrec] at hle
          exact hle
      · rcases zhangDist_cases (.node cs₁) (.node cs₂) with h | ⟨j, h⟩ | ⟨i, h⟩
        · rw [h, hfm]; exact zhangDist_le_zhangFM _ _
        · simp only [children_node] at h
          rw [h]
          have hterm : cs₂[j.1].size < 1 + (cs₂.map size).sum := by
            have := size_node_child_val_lt cs₂ j; rwa [size_node] at this
          have hrec := zhangDist_iso_congr (OTree.Iso.node e₁ he₁) (he₂ j)
          have hle := zhangDist_le_branch_right (.node cs₁') (.node cs₂') (e₂ j)
          simp only [children_node] at hle
          rw [← hsz₂, ← (he₂ j).size_eq, ← hrec] at hle
          exact hle
        · simp only [children_node] at h
          rw [h]
          have hterm : cs₁[i.1].size < 1 + (cs₁.map size).sum := by
            have := size_node_child_val_lt cs₁ i; rwa [size_node] at this
          have hrec := zhangDist_iso_congr (he₁ i) (OTree.Iso.node e₂ he₂)
          have hle := zhangDist_le_branch_left (.node cs₁') (.node cs₂') (e₁ i)
          simp only [children_node] at hle
          rw [← hsz₁, ← (he₁ i).size_eq, ← hrec] at hle
          exact hle
termination_by T₁.size + T₂.size

@[simp] theorem zhangDist_self (T : OTree) : zhangDist T T = 0 := by
  have hle : zhangDist T T ≤ zhangFM T T := zhangDist_le_zhangFM T T
  let diag : ForestMapping T.children.length T.children.length :=
    ⟨Finset.univ.image fun i => (i, i), by
      intro a ha b hb
      rw [Finset.mem_image] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, rfl⟩ := hb
      exact Iff.rfl⟩
  have hdiag_L : diag.unmatchedLeft = ∅ := by
    ext i; simp [ForestMapping.mem_unmatchedLeft_iff, diag]
  have hdiag_R : diag.unmatchedRight = ∅ := by
    ext i; simp [ForestMapping.mem_unmatchedRight_iff, diag]
  have hcost : diag.cost (fun i j => zhangDist T.children[i] T.children[j])
      (fun i => T.children[i].size) (fun j => T.children[j].size) = 0 := by
    simp only [ForestMapping.cost_eq, hdiag_L, hdiag_R, Finset.sum_empty, add_zero, diag]
    rw [Finset.sum_image (fun a _ b _ h => by injection h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hterm : T.children[i.1].size < T.size := size_child_val_lt T i
    exact zhangDist_self T.children[i]
  have h0 := hle.trans (minForestMappingCost_le _ _ _ diag)
  omega
termination_by T.size

/-! ### 2. One-Step Lipschitz Bound and Lower Bound `zhangDist ≤ cutedDist` -/

private theorem zhangDist_le_mapping_cost (T₁ : OTree) (cs₂ : List OTree)
    (M : ForestMapping T₁.children.length cs₂.length) :
    zhangDist T₁ (.node cs₂) ≤
      M.cost (fun i j => zhangDist T₁.children[i] cs₂[j])
        (fun i => T₁.children[i].size) (fun j => cs₂[j].size) := by
  have h1 := (zhangDist_le_zhangFM T₁ (.node cs₂)).trans (minForestMappingCost_le _ _ _ M)
  simpa only [zhangFM, children_node] using h1

private theorem zhangDist_le_add_one_of_cases (T₁ : OTree) (cs₂ cs₂' : List OTree)
    (hFM : ∀ M : ForestMapping T₁.children.length cs₂.length,
      zhangDist T₁ (.node cs₂') ≤
        M.cost (fun i j => zhangDist T₁.children[i] cs₂[j])
          (fun i => T₁.children[i].size) (fun j => cs₂[j].size) + 1)
    (hRight : ∀ j : Fin cs₂.length,
      zhangDist T₁ (.node cs₂') ≤
        ((OTree.node cs₂).size - cs₂[j].size) + zhangDist T₁ cs₂[j] + 1)
    (hLeft : ∀ i : Fin T₁.children.length,
      zhangDist T₁.children[i] (.node cs₂') ≤ zhangDist T₁.children[i] (.node cs₂) + 1) :
    zhangDist T₁ (.node cs₂') ≤ zhangDist T₁ (.node cs₂) + 1 := by
  rcases zhangDist_cases T₁ (.node cs₂) with h | ⟨j, h⟩ | ⟨i, h⟩
  · rw [h]
    simp only [zhangFM, children_node]
    obtain ⟨M, hM⟩ := exists_minForestMapping
      (fun (i : Fin T₁.children.length) (j : Fin cs₂.length) => zhangDist T₁.children[i] cs₂[j])
      (fun i => T₁.children[i].size) (fun j => cs₂[j].size)
    rw [← hM]
    exact hFM M
  · simp only [children_node] at h
    rw [h]
    exact hRight j
  · rw [h]
    have hih := hLeft i
    have hle := zhangDist_le_branch_left T₁ (.node cs₂') i
    omega

private theorem zhangDist_set_child_le_add_one (T₁ : OTree) (cs₂ : List OTree)
    (j₀ : Fin cs₂.length) (S' : OTree)
    (hstep : ∀ X : OTree, X.size ≤ T₁.size → zhangDist X S' ≤ zhangDist X cs₂[j₀] + 1)
    (hsz_diff : S'.size ≤ cs₂[j₀].size + 1 ∧ cs₂[j₀].size ≤ S'.size + 1) :
    zhangDist T₁ (.node (cs₂.set j₀.1 S')) ≤ zhangDist T₁ (.node cs₂) + 1 := by
  set cs₂' := cs₂.set j₀.1 S'
  have hlen : cs₂'.length = cs₂.length := List.length_set
  have hTsz : (OTree.node cs₂').size + cs₂[j₀].size = (OTree.node cs₂).size + S'.size := by
    have hrep := size_replaceAt (.node cs₂) (.child j₀ .root) S'
    change (OTree.node cs₂').size + cs₂[j₀].size = (OTree.node cs₂).size + S'.size at hrep
    exact hrep
  refine zhangDist_le_add_one_of_cases T₁ cs₂ cs₂' (fun M => ?_) (fun j => ?_) (fun i => ?_)
  · let M' : ForestMapping T₁.children.length cs₂'.length :=
      M.ofEquiv (Equiv.refl _) (finCongr hlen.symm)
    have hle := zhangDist_le_mapping_cost T₁ cs₂' M'
    dsimp only [M'] at hle
    rw [M.cost_ofEquiv] at hle
    have hMcost : M.cost
        (fun i j => zhangDist T₁.children[i] cs₂'[(finCongr hlen.symm) j])
        (fun i => T₁.children[i].size) (fun j => cs₂'[(finCongr hlen.symm) j].size) ≤
        M.cost (fun i j => zhangDist T₁.children[i] cs₂[j])
          (fun i => T₁.children[i].size) (fun j => cs₂[j].size) + 1 := by
      simp only [ForestMapping.cost_eq]
      by_cases hj : j₀ ∈ M.unmatchedRight
      · have hp_eq : ∑ p ∈ M.pairs, zhangDist T₁.children[p.1] cs₂'[(finCongr hlen.symm) p.2] =
            ∑ p ∈ M.pairs, zhangDist T₁.children[p.1] cs₂[p.2] := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : p.2 ≠ j₀ := fun heq => (M.mem_unmatchedRight_iff j₀).mp hj p.1 (heq ▸ hp)
          have hne' : j₀.1 ≠ p.2.1 := fun heq => hne (Fin.ext heq.symm)
          change zhangDist T₁.children[p.1] (cs₂.set j₀.1 S')[p.2.1] = _
          rw [List.getElem_set_ne hne']; rfl
        have hR_le : ∑ j ∈ M.unmatchedRight, cs₂'[(finCongr hlen.symm) j].size ≤
            (∑ j ∈ M.unmatchedRight, cs₂[j].size) + 1 := by
          rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
          have herase : ∑ j ∈ M.unmatchedRight.erase j₀, cs₂'[(finCongr hlen.symm) j].size =
              ∑ j ∈ M.unmatchedRight.erase j₀, cs₂[j].size := by
            refine Finset.sum_congr rfl fun j hje => ?_
            have hne' : j₀.1 ≠ j.1 := fun heq => (Finset.mem_erase.mp hje).1 (Fin.ext heq.symm)
            change (cs₂.set j₀.1 S')[j.1].size = _
            rw [List.getElem_set_ne hne']; rfl
          have hj0 : cs₂'[(finCongr hlen.symm) j₀].size = S'.size := by
            change (cs₂.set j₀.1 S')[j₀.1].size = S'.size
            rw [List.getElem_set_self]
          omega
        omega
      · rw [ForestMapping.mem_unmatchedRight_iff] at hj
        push Not at hj
        obtain ⟨i₀, hi₀⟩ := hj
        have hR_eq : ∑ j ∈ M.unmatchedRight, cs₂'[(finCongr hlen.symm) j].size =
            ∑ j ∈ M.unmatchedRight, cs₂[j].size := by
          refine Finset.sum_congr rfl fun j hj' => ?_
          have hne : j ≠ j₀ := fun heq => (M.mem_unmatchedRight_iff j).mp hj' i₀ (heq ▸ hi₀)
          have hne' : j₀.1 ≠ j.1 := fun heq => hne (Fin.ext heq.symm)
          change (cs₂.set j₀.1 S')[j.1].size = _
          rw [List.getElem_set_ne hne']; rfl
        have hp_le : ∑ p ∈ M.pairs, zhangDist T₁.children[p.1] cs₂'[(finCongr hlen.symm) p.2] ≤
            (∑ p ∈ M.pairs, zhangDist T₁.children[p.1] cs₂[p.2]) + 1 := by
          rw [← Finset.sum_erase_add _ _ hi₀, ← Finset.sum_erase_add _ _ hi₀]
          dsimp only
          have herase : ∑ p ∈ M.pairs.erase (i₀, j₀),
              zhangDist T₁.children[p.1] cs₂'[(finCongr hlen.symm) p.2] =
              ∑ p ∈ M.pairs.erase (i₀, j₀), zhangDist T₁.children[p.1] cs₂[p.2] := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hne : p.2 ≠ j₀ := fun h2 => by
              have h1 := (M.one_to_one p (Finset.mem_erase.mp hp).2 (i₀, j₀) hi₀).mpr h2
              exact (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
            have hne' : j₀.1 ≠ p.2.1 := fun heq => hne (Fin.ext heq.symm)
            change zhangDist T₁.children[p.1] (cs₂.set j₀.1 S')[p.2.1] = _
            rw [List.getElem_set_ne hne']; rfl
          have h0 : zhangDist T₁.children[i₀] cs₂'[(finCongr hlen.symm) j₀] ≤
              zhangDist T₁.children[i₀] cs₂[j₀] + 1 := by
            have hget : cs₂'[(finCongr hlen.symm) j₀] = S' := by
              change (cs₂.set j₀.1 S')[j₀.1] = S'; rw [List.getElem_set_self]
            rw [hget]
            exact hstep T₁.children[i₀] (le_of_lt (size_child_fin_lt T₁ i₀))
          omega
        omega
    exact hle.trans hMcost
  · let j' : Fin cs₂'.length := finCongr hlen.symm j
    have hle := zhangDist_le_branch_right T₁ (.node cs₂') j'
    simp only [children_node] at hle
    by_cases hj : j = j₀
    · subst hj
      have hget : cs₂'[j'] = S' := by
        change (cs₂.set j.1 S')[j.1] = S'; rw [List.getElem_set_self]
      have hlt1 : cs₂[j].size < (OTree.node cs₂).size := size_node_child_fin_lt cs₂ j
      have hlt2 : S'.size < (OTree.node cs₂').size := by
        have := size_node_child_fin_lt cs₂' j'; rwa [hget] at this
      have hdiff : (OTree.node cs₂').size - S'.size =
          (OTree.node cs₂).size - cs₂[j].size := by omega
      have hs := hstep T₁ le_rfl
      rw [hget, hdiff] at hle
      omega
    · have hne' : j₀.1 ≠ j.1 := fun heq => hj (Fin.ext heq.symm)
      have hget : cs₂'[j'] = cs₂[j] := by
        change (cs₂.set j₀.1 S')[j.1] = cs₂[j.1]; rw [List.getElem_set_ne hne']
      have hsz1 : (OTree.node cs₂').size ≤ (OTree.node cs₂).size + 1 := by omega
      have hlt : cs₂[j].size ≤ (OTree.node cs₂).size := le_of_lt (size_node_child_fin_lt cs₂ j)
      rw [hget] at hle
      omega
  · have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    exact zhangDist_set_child_le_add_one T₁.children[i] cs₂ j₀ S'
      (fun X hX => hstep X (hX.trans (le_of_lt (size_child_fin_lt T₁ i))))
      hsz_diff
termination_by T₁.size

private theorem zhangDist_addLeaf_root_le (T₁ : OTree) (cs₂ : List OTree) :
    zhangDist T₁ (.node (cs₂ ++ [leaf])) ≤ zhangDist T₁ (.node cs₂) + 1 := by
  set cs₂' := cs₂ ++ [leaf]
  have hTsz : (OTree.node cs₂').size = (OTree.node cs₂).size + 1 := by
    simp [cs₂', size_node, List.map_append, List.sum_append]; omega
  refine zhangDist_le_add_one_of_cases T₁ cs₂ cs₂' (fun M => ?_) (fun j => ?_) (fun i => ?_)
  · let castR : Fin cs₂.length → Fin cs₂'.length := fun j => ⟨j.1, by simp [cs₂']; omega⟩
    have hcastR_inj : Function.Injective castR := fun a b hab =>
      Fin.ext (by simpa [castR] using congrArg Fin.val hab)
    let lastR : Fin cs₂'.length := ⟨cs₂.length, by simp [cs₂']⟩
    let M' : ForestMapping T₁.children.length cs₂'.length :=
      ⟨M.pairs.image fun p => (p.1, castR p.2), by
        intro a ha b hb
        rw [Finset.mem_image] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        simp only [hcastR_inj.eq_iff]
        exact M.one_to_one a' ha' b' hb'⟩
    have hle := zhangDist_le_mapping_cost T₁ cs₂' M'
    have hp : ∑ p ∈ M'.pairs, zhangDist T₁.children[p.1] cs₂'[p.2] =
        ∑ p ∈ M.pairs, zhangDist T₁.children[p.1] cs₂[p.2] := by
      change ∑ p ∈ M.pairs.image (fun p => (p.1, castR p.2)), _ = _
      rw [Finset.sum_image (fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (hcastR_inj h.2))]
      refine Finset.sum_congr rfl fun p _ => ?_
      change zhangDist T₁.children[p.1] (cs₂ ++ [leaf])[p.2.1] = _
      rw [List.getElem_append_left p.2.2]; rfl
    have hL : M'.unmatchedLeft = M.unmatchedLeft := by
      ext i
      simp only [ForestMapping.mem_unmatchedLeft_iff, M', Finset.mem_image, Prod.exists,
        Prod.mk.injEq, not_exists]
      constructor
      · intro h j hj; exact h (castR j) i j ⟨hj, rfl, rfl⟩
      · rintro h j' i' j ⟨hmem, rfl, _⟩; exact h j hmem
    have hR : M'.unmatchedRight = insert lastR (M.unmatchedRight.image castR) := by
      ext j'
      simp only [ForestMapping.mem_unmatchedRight_iff, Finset.mem_insert, Finset.mem_image,
        M', Prod.exists, Prod.mk.injEq, not_exists]
      constructor
      · intro h
        by_cases hlt : j'.1 < cs₂.length
        · refine Or.inr ⟨⟨j'.1, hlt⟩, fun i hi => h i i ⟨j'.1, hlt⟩ ⟨hi, rfl, Fin.ext rfl⟩,
            Fin.ext rfl⟩
        · have hj : j'.1 = cs₂.length := by have := j'.2; simp [cs₂'] at this; omega
          exact Or.inl (Fin.ext hj)
      · rintro (rfl | ⟨j, hj, rfl⟩) i i' j₁ ⟨hmem, _, h2⟩
        · have := congrArg Fin.val h2; simp [castR, lastR] at this; have := j₁.2; omega
        · exact hj i' ((hcastR_inj h2) ▸ hmem)
    have hnotmem : lastR ∉ M.unmatchedRight.image castR := by
      rw [Finset.mem_image]
      rintro ⟨j, _, heq⟩
      have := congrArg Fin.val heq
      simp [castR, lastR] at this
      have := j.2; omega
    have hsumR : ∑ j' ∈ M'.unmatchedRight, cs₂'[j'].size =
        1 + ∑ j ∈ M.unmatchedRight, cs₂[j].size := by
      rw [hR, Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h => hcastR_inj h)]
      have hlast : cs₂'[lastR].size = 1 := by simp [cs₂', lastR]
      have hrest : ∑ j ∈ M.unmatchedRight, cs₂'[castR j].size =
          ∑ j ∈ M.unmatchedRight, cs₂[j].size := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change (cs₂ ++ [leaf])[j.1].size = _; rw [List.getElem_append_left j.2]; rfl
      rw [hlast, hrest]
    have hcost : M'.cost (fun i j => zhangDist T₁.children[i] cs₂'[j])
        (fun i => T₁.children[i].size) (fun j => cs₂'[j].size) =
        M.cost (fun i j => zhangDist T₁.children[i] cs₂[j])
          (fun i => T₁.children[i].size) (fun j => cs₂[j].size) + 1 := by
      simp only [ForestMapping.cost_eq, hp, hL, hsumR]; omega
    omega
  · have hj_lt : j.1 < cs₂.length := j.2
    let j' : Fin cs₂'.length := ⟨j.1, by simp [cs₂']; omega⟩
    have hget : cs₂'[j'] = cs₂[j] := by
      change (cs₂ ++ [leaf])[j.1] = cs₂[j.1]
      exact List.getElem_append_left hj_lt
    have hle := zhangDist_le_branch_right T₁ (.node cs₂') j'
    simp only [children_node, hget, hTsz] at hle
    have hlt : cs₂[j].size ≤ (OTree.node cs₂).size := le_of_lt (size_node_child_fin_lt cs₂ j)
    omega
  · have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    exact zhangDist_addLeaf_root_le T₁.children[i] cs₂
termination_by T₁.size

private theorem zhangDist_delLeaf_root_le (T₁ : OTree) (cs₂ : List OTree)
    (j₀ : Fin cs₂.length) (hleaf : cs₂[j₀] = leaf) :
    zhangDist T₁ (.node (cs₂.eraseIdx j₀.1)) ≤ zhangDist T₁ (.node cs₂) + 1 := by
  set cs₂' := cs₂.eraseIdx j₀.1
  have hlen : cs₂'.length = cs₂.length - 1 := List.length_eraseIdx_of_lt j₀.2
  have hTsz : (OTree.node cs₂').size + 1 = (OTree.node cs₂).size := by
    have hdel := size_delChildAt (.node cs₂) (.child j₀ .root) (by intro h; cases h)
    change (OTree.node cs₂').size + cs₂[j₀].size = (OTree.node cs₂).size at hdel
    rw [hleaf, size_leaf] at hdel
    exact hdel
  let ins : Fin cs₂'.length → Fin cs₂.length :=
    fun k => if k.1 < j₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  have hins_inj : Function.Injective ins := fun a b hab => by
    apply Fin.ext
    have hv := congrArg Fin.val hab
    by_cases ha : a.1 < j₀.1 <;> by_cases hb : b.1 < j₀.1 <;>
      simp [ins, ha, hb] at hv <;> omega
  have hins_ne : ∀ k, ins k ≠ j₀ := fun k hk => by
    have hv := congrArg Fin.val hk
    by_cases hlt : k.1 < j₀.1 <;> simp [ins, hlt] at hv <;> omega
  have hins_get : ∀ k : Fin cs₂'.length, cs₂'[k] = cs₂[ins k] := fun k => by
    change (cs₂.eraseIdx j₀.1)[k.1] = cs₂[(ins k).1]
    rw [List.getElem_eraseIdx]
    by_cases hlt : k.1 < j₀.1 <;> simp [ins, hlt]
  have hins_surj : ∀ j : Fin cs₂.length, j ≠ j₀ → ∃ k : Fin cs₂'.length, ins k = j := fun j hj => by
    have hne : j.1 ≠ j₀.1 := fun h => hj (Fin.ext h)
    by_cases hlt : j.1 < j₀.1
    · refine ⟨⟨j.1, by have := j₀.2; omega⟩, ?_⟩
      apply Fin.ext; simp [ins, hlt]
    · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
      apply Fin.ext
      have hge : ¬ (j.1 - 1 < j₀.1) := by omega
      simp [ins, hge]; omega
  refine zhangDist_le_add_one_of_cases T₁ cs₂ cs₂' (fun M => ?_) (fun j => ?_) (fun i => ?_)
  · let M' : ForestMapping T₁.children.length cs₂'.length :=
      ⟨Finset.univ.filter fun p => (p.1, ins p.2) ∈ M.pairs, by
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have := M.one_to_one (a.1, ins a.2) ha (b.1, ins b.2) hb
        simpa [hins_inj.eq_iff] using this⟩
    have hle := zhangDist_le_mapping_cost T₁ cs₂' M'
    have hR_img : M'.unmatchedRight.image ins = M.unmatchedRight.erase j₀ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_erase, ForestMapping.mem_unmatchedRight_iff,
        M', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨hins_ne k, fun i hi => hk i hi⟩
      · rintro ⟨hne, hj⟩
        obtain ⟨k, rfl⟩ := hins_surj j hne
        exact ⟨k, fun i hi => hj i hi, rfl⟩
    have hsumR_le : ∑ k ∈ M'.unmatchedRight, cs₂'[k].size ≤
        ∑ j ∈ M.unmatchedRight, cs₂[j].size := by
      have h1 : ∑ k ∈ M'.unmatchedRight, cs₂'[k].size =
          ∑ j ∈ M'.unmatchedRight.image ins, cs₂[j].size := by
        rw [Finset.sum_image (fun _ _ _ _ h => hins_inj h)]
        exact Finset.sum_congr rfl fun k _ => by rw [hins_get k]
      rw [h1, hR_img]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset j₀ _)
    have hp_img : M'.pairs.image (fun p => (p.1, ins p.2)) =
        M.pairs.filter fun p => p.2 ≠ j₀ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_filter, M', Finset.mem_univ, true_and,
        Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨i', k, hmem, rfl, rfl⟩
        exact ⟨hmem, hins_ne k⟩
      · rintro ⟨hmem, hne⟩
        obtain ⟨k, rfl⟩ := hins_surj j hne
        exact ⟨i, k, hmem, rfl, rfl⟩
    have hsumP_eq : ∑ p ∈ M'.pairs, zhangDist T₁.children[p.1] cs₂'[p.2] =
        ∑ p ∈ M.pairs.filter (fun p => p.2 ≠ j₀), zhangDist T₁.children[p.1] cs₂[p.2] := by
      rw [← hp_img, Finset.sum_image (fun a _ b _ heq => by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (hins_inj heq.2))]
      exact Finset.sum_congr rfl fun p _ => by rw [hins_get p.2]
    by_cases hj0 : j₀ ∈ M.unmatchedRight
    · have hpf : M.pairs.filter (fun p => p.2 ≠ j₀) = M.pairs := by
        ext p
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hp h2
        exact (M.mem_unmatchedRight_iff j₀).mp hj0 p.1 (h2 ▸ hp)
      have hL : M'.unmatchedLeft = M.unmatchedLeft := by
        ext i
        simp only [ForestMapping.mem_unmatchedLeft_iff, M', Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro h j hj
          by_cases hjj : j = j₀
          · exact (M.mem_unmatchedRight_iff j₀).mp hj0 i (hjj ▸ hj)
          · obtain ⟨k, rfl⟩ := hins_surj j hjj; exact h k hj
        · intro h k hk; exact h (ins k) hk
      simp only [ForestMapping.cost_eq] at hle ⊢
      rw [hsumP_eq, hpf, hL] at hle
      omega
    · rw [ForestMapping.mem_unmatchedRight_iff] at hj0
      push Not at hj0
      obtain ⟨i₀, hi₀⟩ := hj0
      have hpf : M.pairs.filter (fun p => p.2 ≠ j₀) = M.pairs.erase (i₀, j₀) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hp, hne⟩; exact ⟨fun h => hne (congrArg Prod.snd h), hp⟩
        · rintro ⟨hne, hp⟩
          refine ⟨hp, fun h2 => hne (Prod.ext ?_ h2)⟩
          exact (M.one_to_one p hp (i₀, j₀) hi₀).mpr h2
      have hL : M'.unmatchedLeft = insert i₀ M.unmatchedLeft := by
        ext i
        simp only [ForestMapping.mem_unmatchedLeft_iff, Finset.mem_insert, M', Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h
          by_cases hi : i = i₀
          · exact Or.inl hi
          · refine Or.inr fun j hj => ?_
            have hjj : j ≠ j₀ := fun h2 => hi ((M.one_to_one (i, j) hj (i₀, j₀) hi₀).mpr h2)
            obtain ⟨k, rfl⟩ := hins_surj j hjj
            exact h k hj
        · rintro (rfl | hi) k hk
          · exact hins_ne k ((M.one_to_one (i, ins k) hk (i, j₀) hi₀).mp rfl)
          · exact hi (ins k) hk
      have hi0_not : i₀ ∉ M.unmatchedLeft := fun hm => (M.mem_unmatchedLeft_iff i₀).mp hm j₀ hi₀
      have hsumL : ∑ i ∈ M'.unmatchedLeft, T₁.children[i].size =
          T₁.children[i₀].size + ∑ i ∈ M.unmatchedLeft, T₁.children[i].size := by
        rw [hL, Finset.sum_insert hi0_not]
      have hsumP_add : (∑ p ∈ M.pairs.erase (i₀, j₀), zhangDist T₁.children[p.1] cs₂[p.2]) +
          zhangDist T₁.children[i₀] cs₂[j₀] =
          ∑ p ∈ M.pairs, zhangDist T₁.children[p.1] cs₂[p.2] :=
        Finset.sum_erase_add _ _ hi₀
      have hleaf_d : zhangDist T₁.children[i₀] cs₂[j₀] = T₁.children[i₀].size - 1 := by
        rw [hleaf, zhangDist_leaf_right]
      have hsz_pos : 0 < T₁.children[i₀].size := T₁.children[i₀].size_pos
      simp only [ForestMapping.cost_eq] at hle ⊢
      rw [hsumP_eq, hpf, hsumL] at hle
      omega
  · by_cases hj : j = j₀
    · subst hj
      rw [hleaf, zhangDist_leaf_right, size_leaf]
      have h1 := zhangDist_le_add_size_sub_two T₁ (.node cs₂')
      have := T₁.size_pos
      have := (OTree.node cs₂').size_pos
      omega
    · obtain ⟨k, rfl⟩ := hins_surj j hj
      have hle := zhangDist_le_branch_right T₁ (.node cs₂') k
      simp only [children_node, hins_get k] at hle
      have hlt : cs₂[ins k].size ≤ (OTree.node cs₂).size :=
        le_of_lt (size_node_child_fin_lt cs₂ (ins k))
      omega
  · have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    exact zhangDist_delLeaf_root_le T₁.children[i] cs₂ j₀ hleaf
termination_by T₁.size

private theorem zhangDist_delInternal_root_le (T₁ S : OTree) :
    zhangDist T₁ S ≤ zhangDist T₁ (.node [S]) + 1 := by
  have hTsz : (OTree.node [S]).size = S.size + 1 := by simp [size_node]; omega
  rcases zhangDist_cases T₁ (.node [S]) with h | ⟨j, h⟩ | ⟨i, h⟩
  · rw [h]
    change zhangDist T₁ S ≤
      minForestMappingCost
        (fun (i : Fin T₁.children.length) (j : Fin 1) => zhangDist T₁.children[i] [S][j])
        (fun i => T₁.children[i].size) (fun j => [S][j].size) + 1
    obtain ⟨M, hM⟩ := exists_minForestMapping
      (fun (i : Fin T₁.children.length) (j : Fin 1) => zhangDist T₁.children[i] [S][j])
      (fun i => T₁.children[i].size) (fun j => [S][j].size)
    by_cases h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) ∈ M.unmatchedRight
    · have hp : M.pairs = ∅ := by
        ext ⟨i, j⟩
        simp only [Finset.notMem_empty, iff_false]
        have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
        subst hj0
        exact (M.mem_unmatchedRight_iff _).mp h0 i
      have hL : M.unmatchedLeft = Finset.univ := by
        ext i; simp [ForestMapping.mem_unmatchedLeft_iff, hp]
      have hR : M.unmatchedRight = Finset.univ := by
        ext j; have := Fin.eq_zero j; subst this; simpa using h0
      have hcost : M.cost (fun i j => zhangDist T₁.children[i] [S][j])
          (fun i => T₁.children[i].size) (fun j => [S][j].size) = (T₁.size - 1) + S.size := by
        rw [ForestMapping.cost_eq, hp, hL, hR, Finset.sum_empty, zero_add, sum_children_size T₁]
        simp
      have hle := zhangDist_le_add_size_sub_two T₁ S
      have := T₁.size_pos
      have := S.size_pos
      rw [← hM, hcost]; omega
    · rw [ForestMapping.mem_unmatchedRight_iff] at h0
      push Not at h0
      obtain ⟨i₀, hi₀⟩ := h0
      have hp : M.pairs = {(i₀, ⟨0, Nat.zero_lt_one⟩)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hij
          have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
          exact ⟨(M.one_to_one (i, j) hij (i₀, ⟨0, Nat.zero_lt_one⟩) hi₀).mpr hj0, hj0⟩
        · rintro ⟨rfl, rfl⟩; exact hi₀
      have hL : M.unmatchedLeft = Finset.univ.erase i₀ := by
        ext i
        simp only [ForestMapping.mem_unmatchedLeft_iff, Finset.mem_erase, Finset.mem_univ,
          and_true, hp, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro h hi; exact h ⟨0, Nat.zero_lt_one⟩ ⟨hi, rfl⟩
        · rintro hne j ⟨hi, _⟩; exact hne hi
      have hsumL : (∑ i ∈ Finset.univ.erase i₀, T₁.children[i].size) + T₁.children[i₀].size =
          T₁.size - 1 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i₀), sum_children_size T₁]
      have hcost : zhangDist T₁.children[i₀] S +
          (T₁.size - 1 - T₁.children[i₀].size) ≤
          M.cost (fun i j => zhangDist T₁.children[i] [S][j])
            (fun i => T₁.children[i].size) (fun j => [S][j].size) := by
        simp only [ForestMapping.cost_eq, hp, Finset.sum_singleton, hL]
        change zhangDist T₁.children[i₀] S + (T₁.size - 1 - T₁.children[i₀].size) ≤
          zhangDist T₁.children[i₀] S + (∑ i ∈ Finset.univ.erase i₀, T₁.children[i].size) + _
        omega
      have hle := zhangDist_le_branch_left T₁ S i₀
      have hlt := size_child_fin_lt T₁ i₀
      rw [← hM]; omega
  · simp only [children_node] at h
    rw [h]
    have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
    subst hj0
    change zhangDist T₁ S ≤ (OTree.node [S]).size - S.size + zhangDist T₁ S + 1
    omega
  · rw [h]
    have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    have hih := zhangDist_delInternal_root_le T₁.children[i] S
    have hle := zhangDist_le_branch_left T₁ S i
    omega
termination_by T₁.size

/-- One-step Lipschitz bound for Zhang's DP distance across all four elementary edit operations. -/
theorem zhangDist_apply_le_add_one (T₁ T₂ : OTree) (o : EditOp T₂) :
    zhangDist T₁ o.apply ≤ zhangDist T₁ T₂ + 1 := by
  cases o with
  | addLeaf u =>
    cases T₂ with
    | node cs₂ =>
      cases u with
      | root =>
        change zhangDist T₁ (.node (cs₂ ++ [leaf])) ≤ zhangDist T₁ (.node cs₂) + 1
        exact zhangDist_addLeaf_root_le T₁ cs₂
      | child j₀ p =>
        change zhangDist T₁ (.node (cs₂.set j₀.1 (EditOp.addLeaf p).apply)) ≤
          zhangDist T₁ (.node cs₂) + 1
        have hterm : cs₂[j₀.1].size < (OTree.node cs₂).size := size_node_child_val_lt cs₂ j₀
        have hsz : (EditOp.addLeaf p).apply.size = cs₂[j₀].size + 1 :=
          EditOp.size_apply_of_isAdd (o := EditOp.addLeaf p) rfl
        exact zhangDist_set_child_le_add_one T₁ cs₂ j₀ (EditOp.addLeaf p).apply
          (fun X _ => zhangDist_apply_le_add_one X cs₂[j₀] (.addLeaf p)) (by omega)
  | delLeaf k hl hne =>
    cases T₂ with
    | node cs₂ =>
      cases k with
      | root => exact absurd rfl hne
      | child j₀ p =>
        cases p with
        | root =>
          have hleaf : cs₂[j₀] = leaf := by
            have hl' : cs₂[j₀].children = [] := hl
            cases h : cs₂[j₀] with
            | node sub => rw [h] at hl'; have : sub = [] := hl'; subst this; rfl
          change zhangDist T₁ (.node (cs₂.eraseIdx j₀.1)) ≤ zhangDist T₁ (.node cs₂) + 1
          exact zhangDist_delLeaf_root_le T₁ cs₂ j₀ hleaf
        | child r q =>
          have hl_sub : IsLeaf (T := cs₂[j₀]) (.child r q) := hl
          let o_sub : EditOp cs₂[j₀] := .delLeaf (.child r q) hl_sub (by intro h; cases h)
          change zhangDist T₁ (.node (cs₂.set j₀.1 o_sub.apply)) ≤ zhangDist T₁ (.node cs₂) + 1
          have hterm : cs₂[j₀.1].size < (OTree.node cs₂).size := size_node_child_val_lt cs₂ j₀
          have hsz : o_sub.apply.size + 1 = cs₂[j₀].size :=
            EditOp.size_apply_of_not_isAdd (o := o_sub) rfl
          exact zhangDist_set_child_le_add_one T₁ cs₂ j₀ o_sub.apply
            (fun X _ => zhangDist_apply_le_add_one X cs₂[j₀] o_sub) (by omega)
  | addInternal u hnl =>
    cases T₂ with
    | node cs₂ =>
      cases u with
      | root =>
        have hle := zhangDist_le_branch_right T₁ (.node [.node cs₂]) ⟨0, Nat.zero_lt_one⟩
        have hsz : (OTree.node [OTree.node cs₂]).size = (OTree.node cs₂).size + 1 := by
          simp [size_node]; omega
        change zhangDist T₁ (.node [.node cs₂]) ≤ zhangDist T₁ (.node cs₂) + 1
        simp only [children_node, hsz] at hle
        change zhangDist T₁ (.node [.node cs₂]) ≤
          ((OTree.node cs₂).size + 1 - (OTree.node cs₂).size) + zhangDist T₁ (.node cs₂) at hle
        omega
      | child j₀ p =>
        have hnl_sub : ¬ IsLeaf (T := cs₂[j₀]) p := hnl
        let o_sub : EditOp cs₂[j₀] := .addInternal p hnl_sub
        change zhangDist T₁ (.node (cs₂.set j₀.1 o_sub.apply)) ≤ zhangDist T₁ (.node cs₂) + 1
        have hterm : cs₂[j₀.1].size < (OTree.node cs₂).size := size_node_child_val_lt cs₂ j₀
        have hsz : o_sub.apply.size = cs₂[j₀].size + 1 :=
          EditOp.size_apply_of_isAdd (o := o_sub) rfl
        exact zhangDist_set_child_le_add_one T₁ cs₂ j₀ o_sub.apply
          (fun X _ => zhangDist_apply_le_add_one X cs₂[j₀] o_sub) (by omega)
  | delInternal k hnl hu =>
    cases T₂ with
    | node cs₂ =>
      cases k with
      | root => exact False.elim hu
      | child j₀ p =>
        cases p with
        | root =>
          have hlen : cs₂.length = 1 := hu
          cases cs₂ with
          | nil => simp at hlen
          | cons S rest =>
            cases rest with
            | nil =>
              have hj0 : j₀.1 = 0 := by have := j₀.2; simp at this; omega
              have happ : (EditOp.delInternal (T := .node [S]) (.child j₀ .root) hnl hu).apply =
                  S := by
                change ([S][j₀.1]'(j₀.2)) = S
                simp [hj0]
              rw [happ]
              exact zhangDist_delInternal_root_le T₁ S
            | cons _ _ => simp at hlen
        | child r q =>
          have hnl_sub : ¬ IsLeaf (T := cs₂[j₀]) (.child r q) := hnl
          have hu_sub : IsUniqueChild (T := cs₂[j₀]) (.child r q) := hu
          let o_sub : EditOp cs₂[j₀] := .delInternal (.child r q) hnl_sub hu_sub
          change zhangDist T₁ (.node (cs₂.set j₀.1 o_sub.apply)) ≤ zhangDist T₁ (.node cs₂) + 1
          have hterm : cs₂[j₀.1].size < (OTree.node cs₂).size := size_node_child_val_lt cs₂ j₀
          have hsz : o_sub.apply.size + 1 = cs₂[j₀].size :=
            EditOp.size_apply_of_not_isAdd (o := o_sub) rfl
          exact zhangDist_set_child_le_add_one T₁ cs₂ j₀ o_sub.apply
            (fun X _ => zhangDist_apply_le_add_one X cs₂[j₀] o_sub) (by omega)
termination_by T₂.size

theorem zhangDist_le_of_editReach {n : ℕ} {T₁ T₂ : OTree}
    (h : EditReach n T₁.toUnordered T₂.toUnordered) :
    zhangDist T₁ T₂ ≤ n := by
  suffices hq : ∀ {m : ℕ} {x y : UnorderedTree}, EditReach m x y →
      ∀ (A B : OTree), A.toUnordered = x → B.toUnordered = y →
        zhangDist A B ≤ m from
    hq h T₁ T₂ rfl rfl
  intro m x y hr
  induction hr with
  | zero x =>
    intro A B hA hB
    have hiso : A.Iso B := OTree.toUnordered_eq_iff.mp (hA.trans hB.symm)
    rw [zhangDist_iso_congr hiso (iso_refl B), zhangDist_self]
  | step hxy _ ih =>
    intro A B hA hB
    obtain ⟨S, o, hSy, hSx⟩ := oneStepEdit_symm hxy
    have hisoA : A.Iso o.apply := OTree.toUnordered_eq_iff.mp (hA.trans hSx.symm)
    have hih := ih S B hSy hB
    have hlip := zhangDist_apply_le_add_one B S o
    rw [zhangDist_iso_congr hisoA (iso_refl B), zhangDist_symm]
    rw [zhangDist_symm] at hih
    omega

theorem zhangDist_le_cutedDist (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ ≤ cutedDist T₁.toUnordered T₂.toUnordered :=
  zhangDist_le_of_editReach (cutedDist_spec _ _)

/-! ### 3. Upper Bound `cutedDist ≤ zhangDist` and Main Equivalence Theorem -/

private theorem liftEditOp_child (cs : List OTree) (i : Fin cs.length) (o : EditOp cs[i]) :
    OneStepEdit (OTree.node cs).toUnordered (OTree.node (cs.set i.1 o.apply)).toUnordered := by
  cases o with
  | addLeaf u =>
    exact ⟨.node cs, .addLeaf (.child i u), rfl, rfl⟩
  | delLeaf k hl hne =>
    cases k with
    | root => exact absurd rfl hne
    | child r q =>
      exact ⟨.node cs, .delLeaf (.child i (.child r q)) hl (by intro h; cases h), rfl, rfl⟩
  | addInternal u hnl =>
    exact ⟨.node cs, .addInternal (.child i u) hnl, rfl, rfl⟩
  | delInternal k hnl hu =>
    cases k with
    | root => exact False.elim hu
    | child r q =>
      exact ⟨.node cs, .delInternal (.child i (.child r q)) hnl hu, rfl, rfl⟩

private theorem oneStepEdit_set_child (cs : List OTree) (i : Fin cs.length) (S : OTree)
    (h : OneStepEdit cs[i].toUnordered S.toUnordered) :
    OneStepEdit (OTree.node cs).toUnordered (OTree.node (cs.set i.1 S)).toUnordered := by
  obtain ⟨A, o, hA, hS⟩ := h
  have hisoA : A.Iso cs[i] := OTree.toUnordered_eq_iff.mp hA
  obtain ⟨d⟩ := (OTree.iso_iff_nonempty_isoData A cs[i]).mp hisoA
  have hstep := liftEditOp_child cs i (d.mapEditOp o)
  have hisoApp : (d.mapEditOp o).apply.Iso S :=
    iso_trans (iso_symm (d.iso_apply_mapEditOp o)) (OTree.toUnordered_eq_iff.mp hS)
  have hisoNode : (OTree.node (cs.set i.1 (d.mapEditOp o).apply)).Iso
      (OTree.node (cs.set i.1 S)) := by
    refine .node (finCongr (by simp)) fun m => ?_
    change (cs.set i.1 (d.mapEditOp o).apply)[m.1].Iso (cs.set i.1 S)[m.1]
    by_cases hm : m.1 = i.1
    · simp only [hm, List.getElem_set_self]; exact hisoApp
    · rw [List.getElem_set_ne (Ne.symm hm), List.getElem_set_ne (Ne.symm hm)]
      exact iso_refl _
  rw [OTree.toUnordered_eq_iff.mpr hisoNode] at hstep
  exact hstep

private theorem editReach_set_child (cs : List OTree) (i : Fin cs.length)
    {n : ℕ} {S : OTree}
    (hr : EditReach n cs[i].toUnordered S.toUnordered) :
    EditReach n (OTree.node cs).toUnordered (OTree.node (cs.set i.1 S)).toUnordered := by
  suffices h : ∀ {m : ℕ} {x y : UnorderedTree}, EditReach m x y →
      ∀ (cs : List OTree) (i : Fin cs.length) (S : OTree),
        cs[i].toUnordered = x → S.toUnordered = y →
        EditReach m (OTree.node cs).toUnordered (OTree.node (cs.set i.1 S)).toUnordered from
    h hr cs i S rfl rfl
  intro m x y hxy
  induction hxy with
  | zero x =>
    intro cs i S h1 h2
    have hiso : cs[i].Iso S := OTree.toUnordered_eq_iff.mp (h1.trans h2.symm)
    have hisoNode : (OTree.node cs).Iso (OTree.node (cs.set i.1 S)) := by
      refine .node (finCongr (by simp)) fun k => ?_
      change cs[k.1].Iso (cs.set i.1 S)[k.1]
      by_cases hk : k.1 = i.1
      · simp only [hk, List.getElem_set_self]; exact hiso
      · rw [List.getElem_set_ne (Ne.symm hk)]; exact iso_refl _
    rw [OTree.toUnordered_eq_iff.mpr hisoNode]
    exact .zero _
  | @step n' a b c h1 h2 ih =>
    intro cs i S ha hc
    induction b using Quotient.ind with
    | _ M =>
      have h1' : OneStepEdit cs[i].toUnordered M.toUnordered := ha.symm ▸ h1
      have hstep := oneStepEdit_set_child cs i M h1'
      let cs' := cs.set i.1 M
      let i' : Fin cs'.length := ⟨i.1, by simp [cs', i.2]⟩
      have hget : cs'[i'] = M := by simp [cs', i']
      have hrest := ih cs' i' S (by rw [hget]; rfl) hc
      have hset : cs'.set i'.1 S = cs.set i.1 S := by
        change (cs.set i.1 M).set i.1 S = cs.set i.1 S
        exact List.set_set M
      rw [hset] at hrest
      exact .step hstep hrest

private theorem editReach_eraseChild (cs : List OTree) (i : Fin cs.length) :
    EditReach cs[i].size (OTree.node cs).toUnordered
      (OTree.node (cs.eraseIdx i.1)).toUnordered := by
  suffices h : ∀ k (cs : List OTree) (i : Fin cs.length), cs[i].size = k →
      EditReach k (OTree.node cs).toUnordered (OTree.node (cs.eraseIdx i.1)).toUnordered from
    h _ cs i rfl
  intro k
  induction k with
  | zero => intro cs i hi; have := cs[i].size_pos; omega
  | succ k ih =>
    intro cs i hi
    cases k with
    | zero =>
      have hleaf : IsLeaf (T := .node cs) (.child i .root) := by
        cases h : cs[i] with
        | node sub =>
          cases sub with
          | nil => change (cs[i]).children = []; rw [h]; rfl
          | cons a _ =>
            rw [h, size_node, List.map_cons, List.sum_cons] at hi
            have := a.size_pos; omega
      exact .step ⟨.node cs, .delLeaf (.child i .root) hleaf (by intro h; cases h), rfl, rfl⟩
        (.zero _)
    | succ m =>
      have h2 : 2 ≤ cs[i].size := by omega
      obtain ⟨o, ho⟩ := EditOp.delOps_nonempty h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      have hsz := EditOp.size_apply_of_not_isAdd ho
      have hstep := liftEditOp_child cs i o
      let cs' := cs.set i.1 o.apply
      let i' : Fin cs'.length := ⟨i.1, by simp [cs', i.2]⟩
      have hsz' : cs'[i'].size = m + 1 := by
        have hget : cs'[i'] = o.apply := by simp [cs', i']
        rw [hget]; omega
      have hrest := ih cs' i' hsz'
      have herase : cs'.eraseIdx i'.1 = cs.eraseIdx i.1 := by
        simp [cs', i', List.eraseIdx_set_eq]
      rw [herase] at hrest
      exact .step hstep hrest

private theorem editReach_eraseList : (pref suf : List OTree) →
    EditReach (pref.map size).sum
      (OTree.node (pref ++ suf)).toUnordered
      (OTree.node suf).toUnordered
  | [], suf => by simpa using EditReach.zero _
  | a :: rest, suf => by
    have h1 := editReach_eraseChild ((a :: rest) ++ suf) ⟨0, by simp⟩
    have hrest := editReach_eraseList rest suf
    simpa [List.map_cons, List.sum_cons] using h1.trans hrest

private theorem perm_cons_eraseIdx : ∀ (cs : List OTree) (j : Fin cs.length),
    (cs[j] :: cs.eraseIdx j.1).Perm cs
  | [], j => Fin.elim0 j
  | a :: as, ⟨0, _⟩ => List.Perm.refl _
  | a :: as, ⟨n + 1, hn⟩ =>
    have hlt : n < as.length := Nat.lt_of_succ_lt_succ hn
    (List.Perm.swap a as[n] (as.eraseIdx n)).trans
      ((perm_cons_eraseIdx as ⟨n, hlt⟩).cons a)

private theorem list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem cutedDist_child_le (T : OTree) (j : Fin T.children.length) :
    cutedDist T.children[j].toUnordered T.toUnordered ≤ T.size - T.children[j].size := by
  cases T with
  | node cs =>
    let rest := cs.eraseIdx j.1
    have hperm : (rest ++ [cs[j]]).Perm cs :=
      List.perm_append_comm.trans (perm_cons_eraseIdx cs j)
    have hsum : (rest.map size).sum + cs[j].size = (cs.map size).sum := by
      have := (hperm.map size).sum_eq
      simpa [List.map_append, List.sum_append] using this
    have hr1 : EditReach (rest.map size).sum
        (OTree.node cs).toUnordered (OTree.node [cs[j]]).toUnordered := by
      rw [← OTree.toUnordered_eq_iff.mpr (iso_of_perm hperm)]
      exact editReach_eraseList rest [cs[j]]
    have hr2 : OneStepEdit (OTree.node [cs[j]]).toUnordered cs[j].toUnordered := by
      by_cases hl : IsLeaf (T := .node [cs[j]]) (.child ⟨0, Nat.zero_lt_one⟩ .root)
      · have hleaf : cs[j] = leaf := by
          have hl' : cs[j].children = [] := hl
          cases h : cs[j] with
          | node sub => rw [h] at hl'; have : sub = [] := hl'; subst this; rfl
        have hstep : OneStepEdit (OTree.node [cs[j]]).toUnordered leaf.toUnordered :=
          ⟨.node [cs[j]], .delLeaf (.child ⟨0, Nat.zero_lt_one⟩ .root) hl (by intro h; cases h),
            rfl, rfl⟩
        have hq : cs[j].toUnordered = leaf.toUnordered := congrArg OTree.toUnordered hleaf
        rw [hq]; exact hstep
      · have huniq : IsUniqueChild (T := .node [cs[j]]) (.child ⟨0, Nat.zero_lt_one⟩ .root) := rfl
        exact ⟨.node [cs[j]],
          .delInternal (.child ⟨0, Nat.zero_lt_one⟩ .root) hl huniq, rfl, rfl⟩
    have htot : EditReach ((rest.map size).sum + 1)
        (OTree.node cs).toUnordered cs[j].toUnordered :=
      hr1.trans (.step hr2 (.zero _))
    rw [cutedDist_symm]
    have hle := cutedDist_le_of_editReach htot
    simp only [children_node, size_node] at hle ⊢
    omega

private theorem editReach_transform_list :
    ∀ (l₁ l₂ : List OTree) (hlen : l₁.length = l₂.length),
      EditReach (∑ i : Fin l₁.length,
          cutedDist l₁[i].toUnordered l₂[finCongr hlen i].toUnordered)
        (OTree.node l₁).toUnordered (OTree.node l₂).toUnordered := by
  intro l₁
  suffices h : ∀ (pref suf₁ suf₂ : List OTree) (hlen : suf₁.length = suf₂.length),
      EditReach (∑ i : Fin suf₁.length,
          cutedDist suf₁[i].toUnordered suf₂[finCongr hlen i].toUnordered)
        (OTree.node (pref ++ suf₁)).toUnordered (OTree.node (pref ++ suf₂)).toUnordered by
    intro l₂ hlen
    simpa using h [] l₁ l₂ hlen
  intro pref suf₁
  induction suf₁ generalizing pref with
  | nil =>
    intro suf₂ hlen
    cases suf₂ with
    | nil => simpa using EditReach.zero _
    | cons _ _ => simp at hlen
  | cons a rest₁ ih =>
    intro suf₂ hlen
    cases suf₂ with
    | nil => simp at hlen
    | cons b rest₂ =>
      have hlen' : rest₁.length = rest₂.length := by
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      let idx : Fin (pref ++ a :: rest₁).length := ⟨pref.length, by simp⟩
      have hget : (pref ++ a :: rest₁)[idx] = a := by simp [idx]
      have hspec : EditReach (cutedDist a.toUnordered b.toUnordered)
          (pref ++ a :: rest₁)[idx].toUnordered b.toUnordered := by
        rw [hget]; exact cutedDist_spec _ _
      have hr1 := editReach_set_child (pref ++ a :: rest₁) idx hspec
      have hset : (pref ++ a :: rest₁).set idx.1 b = (pref ++ [b]) ++ rest₁ := by
        simp [idx, List.set_append_right]
      rw [hset] at hr1
      have hr2 := ih (pref ++ [b]) rest₂ hlen'
      have happ : (pref ++ [b]) ++ rest₂ = pref ++ b :: rest₂ := by simp
      rw [happ] at hr2
      have htot := hr1.trans hr2
      simpa [Fin.sum_univ_succ] using htot

/-- Upper bound `cutedDist T₁.toUnordered T₂.toUnordered ≤ zhangDist T₁ T₂`. -/
theorem cutedDist_le_zhangDist (T₁ T₂ : OTree) :
    cutedDist T₁.toUnordered T₂.toUnordered ≤ zhangDist T₁ T₂ := by
  rcases zhangDist_cases T₁ T₂ with h | ⟨j, h⟩ | ⟨i, h⟩
  · rw [h]
    obtain ⟨M, hM⟩ := exists_minForestMapping
      (fun (i : Fin T₁.children.length) (j : Fin T₂.children.length) =>
        zhangDist T₁.children[i] T₂.children[j])
      (fun i => T₁.children[i].size) (fun j => T₂.children[j].size)
    change cutedDist T₁.toUnordered T₂.toUnordered ≤
      minForestMappingCost
        (fun (i : Fin T₁.children.length) (j : Fin T₂.children.length) =>
          zhangDist T₁.children[i] T₂.children[j])
        (fun i => T₁.children[i].size) (fun j => T₂.children[j].size)
    rw [← hM]
    cases T₁ with
    | node cs₁ =>
      cases T₂ with
      | node cs₂ =>
        simp only [children_node] at M ⊢
        let pList := M.pairs.toList
        have hp_nd : pList.Nodup := Finset.nodup_toList _
        let matchedL := pList.map fun p => cs₁[p.1]
        let matchedR := pList.map fun p => cs₂[p.2]
        let unmL := M.unmatchedLeft.toList.map fun i => cs₁[i]
        let unmR := M.unmatchedRight.toList.map fun j => cs₂[j]
        have hpermL : (unmL ++ matchedL).Perm cs₁ := by
          have hfinL : (M.unmatchedLeft.toList ++ pList.map Prod.fst).Perm
              (List.finRange cs₁.length) := by
            have hnd1 : M.unmatchedLeft.toList.Nodup := Finset.nodup_toList _
            have hnd2 : (pList.map Prod.fst).Nodup :=
              hp_nd.map_on fun a ha b hb heq =>
                Prod.ext heq ((M.one_to_one a (Finset.mem_toList.mp ha)
                  b (Finset.mem_toList.mp hb)).mp heq)
            have hnd : (M.unmatchedLeft.toList ++ pList.map Prod.fst).Nodup := by
              rw [List.nodup_append]
              refine ⟨hnd1, hnd2, fun i hi1 i' hi2 heq => ?_⟩
              subst heq
              rw [List.mem_map] at hi2
              obtain ⟨p, hp, rfl⟩ := hi2
              exact (M.mem_unmatchedLeft_iff p.1).mp (Finset.mem_toList.mp hi1) p.2
                (Finset.mem_toList.mp hp)
            refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun i => ?_
            simp only [List.mem_append, Finset.mem_toList, List.mem_map, List.mem_finRange,
              iff_true, ForestMapping.mem_unmatchedLeft_iff]
            by_cases hm : ∃ j, (i, j) ∈ M.pairs
            · obtain ⟨j, hj⟩ := hm; exact Or.inr ⟨(i, j), Finset.mem_toList.mpr hj, rfl⟩
            · push Not at hm; exact Or.inl hm
          have hmap := hfinL.map (fun i : Fin cs₁.length => cs₁[i])
          have hfin_eq : (List.finRange cs₁.length).map (fun i : Fin cs₁.length => cs₁[i]) = cs₁ :=
            List.map_getElem_finRange cs₁
          simpa [unmL, matchedL, List.map_append, List.map_map, Function.comp_def, hfin_eq] using
            hmap
        have hpermR : (unmR ++ matchedR).Perm cs₂ := by
          have hfinR : (M.unmatchedRight.toList ++ pList.map Prod.snd).Perm
              (List.finRange cs₂.length) := by
            have hnd1 : M.unmatchedRight.toList.Nodup := Finset.nodup_toList _
            have hnd2 : (pList.map Prod.snd).Nodup :=
              hp_nd.map_on fun a ha b hb heq =>
                Prod.ext ((M.one_to_one a (Finset.mem_toList.mp ha)
                  b (Finset.mem_toList.mp hb)).mpr heq) heq
            have hnd : (M.unmatchedRight.toList ++ pList.map Prod.snd).Nodup := by
              rw [List.nodup_append]
              refine ⟨hnd1, hnd2, fun j hj1 j' hj2 heq => ?_⟩
              subst heq
              rw [List.mem_map] at hj2
              obtain ⟨p, hp, rfl⟩ := hj2
              exact (M.mem_unmatchedRight_iff p.2).mp (Finset.mem_toList.mp hj1) p.1
                (Finset.mem_toList.mp hp)
            refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun j => ?_
            simp only [List.mem_append, Finset.mem_toList, List.mem_map, List.mem_finRange,
              iff_true, ForestMapping.mem_unmatchedRight_iff]
            by_cases hm : ∃ i, (i, j) ∈ M.pairs
            · obtain ⟨i, hi⟩ := hm; exact Or.inr ⟨(i, j), Finset.mem_toList.mpr hi, rfl⟩
            · push Not at hm; exact Or.inl hm
          have hmap := hfinR.map (fun j : Fin cs₂.length => cs₂[j])
          have hfin_eq : (List.finRange cs₂.length).map (fun j : Fin cs₂.length => cs₂[j]) = cs₂ :=
            List.map_getElem_finRange cs₂
          simpa [unmR, matchedR, List.map_append, List.map_map, Function.comp_def, hfin_eq] using
            hmap
        have hrL : EditReach (unmL.map size).sum
            (OTree.node cs₁).toUnordered (OTree.node matchedL).toUnordered := by
          rw [← OTree.toUnordered_eq_iff.mpr (iso_of_perm hpermL)]
          exact editReach_eraseList unmL matchedL
        have hrR : EditReach (unmR.map size).sum
            (OTree.node matchedR).toUnordered (OTree.node cs₂).toUnordered := by
          rw [← OTree.toUnordered_eq_iff.mpr (iso_of_perm hpermR)]
          exact (editReach_eraseList unmR matchedR).symm
        have hmlen : matchedL.length = matchedR.length := by simp [matchedL, matchedR]
        have hrMid := editReach_transform_list matchedL matchedR hmlen
        have htot := cutedDist_le_of_editReach ((hrL.trans hrMid).trans hrR)
        have hsumL : (unmL.map size).sum = ∑ i ∈ M.unmatchedLeft, cs₁[i].size := by
          simp only [unmL, List.map_map, Function.comp_def]
          exact list_sum_map_toList M.unmatchedLeft (fun i => cs₁[i].size)
        have hsumR : (unmR.map size).sum = ∑ j ∈ M.unmatchedRight, cs₂[j].size := by
          simp only [unmR, List.map_map, Function.comp_def]
          exact list_sum_map_toList M.unmatchedRight (fun j => cs₂[j].size)
        have hsumMid : (∑ k : Fin matchedL.length,
            cutedDist matchedL[k].toUnordered matchedR[finCongr hmlen k].toUnordered) ≤
            ∑ p ∈ M.pairs, zhangDist cs₁[p.1] cs₂[p.2] := by
          rw [← list_sum_map_toList M.pairs (fun p => zhangDist cs₁[p.1] cs₂[p.2])]
          have hlenP : matchedL.length = pList.length := by simp [matchedL]
          let eP : Fin matchedL.length ≃ Fin pList.length := finCongr hlenP
          have hlist_sum : (pList.map fun p => zhangDist cs₁[p.1] cs₂[p.2]).sum =
              ∑ k : Fin matchedL.length, zhangDist cs₁[pList[eP k].1] cs₂[pList[eP k].2] := by
            rw [list_map_sum_eq_fin_sum (fun p => zhangDist cs₁[p.1] cs₂[p.2]) pList]
            exact Fintype.sum_equiv eP.symm _ _ fun j => by simp
          rw [hlist_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hLget : matchedL[k] = cs₁[pList[eP k].1] := by simp [matchedL, eP]
          have hRget : matchedR[finCongr hmlen k] = cs₂[pList[eP k].2] := by
            simp [matchedR, eP]
          rw [hLget, hRget]
          have hk : k.1 < M.pairs.toList.length := hlenP ▸ k.2
          have hterm : cs₁[M.pairs.toList[k.1].1.1].size < 1 + (cs₁.map size).sum := by
            have := size_node_child_val_lt cs₁ M.pairs.toList[k.1].1; rwa [size_node] at this
          have hterm : cs₂[M.pairs.toList[k.1].2.1].size < 1 + (cs₂.map size).sum := by
            have := size_node_child_val_lt cs₂ M.pairs.toList[k.1].2; rwa [size_node] at this
          exact cutedDist_le_zhangDist cs₁[pList[eP k].1] cs₂[pList[eP k].2]
        simp only [ForestMapping.cost_eq]
        omega
  · rw [h]
    have hterm : T₂.children[j.1].size < T₂.size := size_child_val_lt T₂ j
    have hih := cutedDist_le_zhangDist T₁ T₂.children[j]
    have hch := cutedDist_child_le T₂ j
    have htri := cutedDist_triangle T₁.toUnordered T₂.children[j].toUnordered T₂.toUnordered
    omega
  · rw [h]
    have hterm : T₁.children[i.1].size < T₁.size := size_child_val_lt T₁ i
    have hih := cutedDist_le_zhangDist T₁.children[i] T₂
    have hch := cutedDist_child_le T₁ i
    rw [cutedDist_symm] at hch
    have htri := cutedDist_triangle T₁.toUnordered T₁.children[i].toUnordered T₂.toUnordered
    omega
termination_by T₁.size + T₂.size

/-- **Zhang's Tree Edit Distance Theorem** (`main.tex:273-288`, Zhang 1996): Zhang's recursive DP
distance `zhangDist T₁ T₂` equals the Constrained Unordered Tree Edit Distance `cutedDist`. -/
theorem zhangDist_eq_cutedDist (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ = cutedDist T₁.toUnordered T₂.toUnordered :=
  le_antisymm (zhangDist_le_cutedDist T₁ T₂) (cutedDist_le_zhangDist T₁ T₂)

/-- Forest distance equals CUTED distance for unlabeled trees. -/
theorem zhangForestDist_eq_cutedDist (T₁ T₂ : OTree) :
    zhangForestDist T₁ T₂ = cutedDist T₁.toUnordered T₂.toUnordered := by
  rw [← zhangDist_eq_zhangForestDist, zhangDist_eq_cutedDist]

/-- Parity invariant for `zhangDist`. -/
theorem zhangDist_mod_two (T₁ T₂ : OTree) :
    zhangDist T₁ T₂ % 2 = (T₁.size + T₂.size) % 2 := by
  rw [zhangDist_eq_cutedDist]
  simpa [OTree.size_toUnordered] using cutedDist_mod_two T₁.toUnordered T₂.toUnordered

/-- Strict upper bound `zhangDist T₁ T₂ < T₁.size + T₂.size` for any two nonempty trees. -/
theorem zhangDist_lt_add_size (T₁ T₂ : OTree) : zhangDist T₁ T₂ < T₁.size + T₂.size := by
  have h := zhangDist_le_add_size_sub_two T₁ T₂
  have := T₁.size_pos
  have := T₂.size_pos
  omega

/-- Concrete non-vacuity witness: `δ(leaf, twoNode) = 1`, `δ(twoNode, star3) = 1`,
`δ(star3, path3) = 2`. -/
theorem witness_zhangDist_examples :
    zhangDist leaf twoNodeOTree = 1 ∧
    zhangDist twoNodeOTree star3OTree = 1 ∧
    zhangDist star3OTree path3OTree = 2 := by
  have h1 : zhangDist leaf twoNodeOTree = 1 := by
    rw [zhangDist_leaf_left, twoNodeOTree_size]
  have h2 : zhangDist twoNodeOTree star3OTree = 1 := by
    rw [zhangDist_eq_cutedDist, cutedDist_eq_one_iff]
    exact ⟨twoNodeOTree, .addLeaf .root, rfl, rfl⟩
  have h3 : zhangDist star3OTree path3OTree = 2 := by
    rw [zhangDist_eq_cutedDist]
    apply le_antisymm
    · have ha : OneStepEdit star3OTree.toUnordered twoNodeOTree.toUnordered :=
        oneStepEdit_symm ⟨twoNodeOTree, .addLeaf .root, rfl, rfl⟩
      have hb : OneStepEdit twoNodeOTree.toUnordered path3OTree.toUnordered :=
        ⟨twoNodeOTree, .addInternal .root not_isLeaf_twoNodeOTree_root, rfl, rfl⟩
      exact cutedDist_le_of_editReach (.step ha (.step hb (.zero _)))
    · have hne : star3OTree.toUnordered ≠ path3OTree.toUnordered := by
        intro heq
        have hht := congrArg UnorderedTree.height heq
        simp only [OTree.height_toUnordered] at hht
        have := witness_tree_characteristics
        omega
      have hpos : 0 < cutedDist star3OTree.toUnordered path3OTree.toUnordered :=
        Nat.pos_of_ne_zero (mt cutedDist_eq_zero_iff.mp hne)
      have hmod := cutedDist_mod_two star3OTree.toUnordered path3OTree.toUnordered
      simp only [OTree.size_toUnordered] at hmod
      have := witness_tree_characteristics
      omega
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2308_10861
