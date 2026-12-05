module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Hambardzumyan, Levon Muradyan, "On
   interval edge-colorings of planar graphs", arXiv:2303.11466 (v1),
   https://arxiv.org/abs/2303.11466v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Classification
public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.Basic
public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.PlanarExtremal.TreeOuterplanar

/-!
# Outerplanar Sharpness: Trees, Path Graphs, and Caterpillar Trees

This module formalizes the outerplanarity, interval colorability, and exact maximum interval
edge-coloring span $W(G) = |V(G)| - 1$ for finite trees, path graphs $P_n$, parameterized
caterpillars, and arbitrary finite caterpillar trees $T_n$ in Arsen Hambardzumyan and
Levon Muradyan, *On interval edge-colorings of planar graphs* (`arXiv:2303.11466v1`):

- **Path graphs $P_n$**:
  `Papers.arxiv_2303_11466.pathGraphMaxColoring`,
  `isNormalizedIntervalEdgeColoring_pathGraphMaxColoring`, `isIntervalColorable_pathGraph`,
  `maxIntervalColors_pathGraph`.
- **Parameterized caterpillar trees (`SimpleGraph.caterpillarGraph p`)**:
  `Papers.arxiv_2303_11466.isOuterplanar_caterpillarGraph`, `caterpillarOffset`,
  `caterpillarMaxColoring`, `isNormalizedIntervalEdgeColoring_caterpillarMaxColoring`,
  `isIntervalColorable_caterpillarGraph`, `maxIntervalColors_caterpillarGraph`.
- **Arbitrary finite trees and caterpillars $T_n$**:
  `Papers.arxiv_2303_11466.isOuterplanar_of_isTree`, `isIntervalColorable_of_isTree`,
  `isIntervalColorable_of_isTree_of_two_le_card`, `not_isIntervalColorable_of_card_le_one`,
  `isOuterplanar_of_isCaterpillar`, `isIntervalColorable_of_isCaterpillar`,
  `maxIntervalColors_of_isCaterpillar`, `exists_isCaterpillar_maxIntervalColors_eq`.

## Source correspondence

Corresponds to `main_new.tex`, Section 2, lines 233--236
(all trees are outerplanar and interval colorable, and caterpillar sharpness
$W(T_n) = |V(T_n)| - 1$ for Theorem 2.5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11466

open Function Set SimpleGraph

/-! ### 1. Maximum Interval Edge-Colorings of Path Graphs $P_n$ -/

section PathGraphSharpness

/-- The canonical $(n - 1)$-color edge labeling of `pathGraph n` assigning color
`min i.val j.val + 1` to each edge `{i, j}`. -/
def pathGraphMaxColoring (n : ℕ) : (pathGraph n).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun i j _ ↦ min i.val j.val + 1) (fun i j _ ↦ by simp [min_comm])

/-- Definitional expansion of `pathGraphMaxColoring`. -/
lemma pathGraphMaxColoring_def (n : ℕ) :
    pathGraphMaxColoring n =
      EdgeLabeling.mk (fun i j _ ↦ min i.val j.val + 1) (fun i j _ ↦ by simp [min_comm]) := rfl

@[simp, grind =]
theorem pathGraphMaxColoring_get {n : ℕ} (i j : Fin n) (h : (pathGraph n).Adj i j) :
    (pathGraphMaxColoring n).get i j h = min i.val j.val + 1 := rfl

/-- For `2 ≤ n`, `pathGraphMaxColoring n` is a normalized interval $(n - 1)$-coloring of
`pathGraph n`. -/
theorem isNormalizedIntervalEdgeColoring_pathGraphMaxColoring {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsNormalizedIntervalEdgeColoring (n - 1) (pathGraphMaxColoring n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro i j₁ j₂ h₁ h₂ hcol
    change (pathGraphMaxColoring n).get i j₁ h₁ = (pathGraphMaxColoring n).get i j₂ h₂ at hcol
    rw [pathGraph_adj] at h₁ h₂; simp only [pathGraphMaxColoring_get] at hcol
    exact Fin.ext (by omega)
  · ext c; refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.ind with | _ i j =>
      have := i.isLt; have := j.isLt
      change (pathGraph n).Adj i j at he
      change (pathGraphMaxColoring n).get i j he ∈ Set.Ico 1 (1 + (n - 1))
      rw [Set.mem_Ico, pathGraphMaxColoring_get]
      rw [pathGraph_adj] at he; omega
    · rintro ⟨hc1, hc2⟩
      have hadj : (pathGraph n).Adj ⟨c - 1, by omega⟩ ⟨c, by omega⟩ := by
        simp [pathGraph_adj]; omega
      refine ⟨⟨s(⟨c - 1, by omega⟩, ⟨c, by omega⟩), hadj⟩, ?_⟩
      change (pathGraphMaxColoring n).get ⟨c - 1, by omega⟩ ⟨c, by omega⟩ hadj = c
      rw [pathGraphMaxColoring_get]; dsimp; omega
  · intro i
    have hinc : (pathGraphMaxColoring n).incidentColorSet i =
        Set.Icc (if i.val = 0 then 1 else i.val) (if i.val + 1 < n then i.val + 1 else i.val) := by
      ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [pathGraph_adj] at hj; simp only [pathGraphMaxColoring_get]
        have := j.isLt; split_ifs <;> omega
      · intro hc; have := i.isLt
        have hcases : (0 < i.val ∧ c = i.val) ∨ (i.val + 1 < n ∧ c = i.val + 1) := by
          split_ifs at hc <;> omega
        rcases hcases with ⟨hi0, rfl⟩ | ⟨hin, rfl⟩
        · have hadj : (pathGraph n).Adj i ⟨i.val - 1, by omega⟩ := by simp [pathGraph_adj]; omega
          exact ⟨⟨i.val - 1, by omega⟩, hadj, by simp only [pathGraphMaxColoring_get]; omega⟩
        · have hadj : (pathGraph n).Adj i ⟨i.val + 1, by omega⟩ := by simp [pathGraph_adj]
          exact ⟨⟨i.val + 1, by omega⟩, hadj, by simp only [pathGraphMaxColoring_get]; omega⟩
    rw [hinc]; exact Set.ordConnected_Icc

/-- For `2 ≤ n`, `pathGraph n` is interval colorable. -/
theorem isIntervalColorable_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsIntervalColorable :=
  ⟨n - 1, by omega, pathGraphMaxColoring n,
    (isNormalizedIntervalEdgeColoring_pathGraphMaxColoring hn).isIntervalEdgeColoring⟩

/-- For `2 ≤ n`, the maximum interval edge-coloring span $W(P_n)$ of `pathGraph n` equals
$n - 1$. -/
theorem maxIntervalColors_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).maxIntervalColors = n - 1 := by
  refine le_antisymm ?_
    (IsIntervalColorable.le_maxIntervalColors (by omega)
      (isNormalizedIntervalEdgeColoring_pathGraphMaxColoring hn).isIntervalEdgeColoring)
  obtain ⟨_, _, hC⟩ := (isIntervalColorable_pathGraph hn).maxIntervalColors_mem
  have htree : (pathGraph n).IsTree :=
    ⟨{ preconnected := preconnected_pathGraph n
       nonempty := ⟨⟨0, by omega⟩⟩ }, isAcyclic_pathGraph n⟩
  have hcard := htree.card_edgeFinset; rw [Fintype.card_fin] at hcard
  have hncard : (pathGraph n).edgeSet.ncard = n - 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; omega
  exact hC.le_ncard_edgeSet.trans_eq hncard

end PathGraphSharpness

/-! ### 2. Outerplanarity and Maximum Interval Colorings of Parameterized Caterpillars -/

section CaterpillarSharpness

/-- For every `r : ℕ` and `p : Fin r → ℕ`, `caterpillarGraph p` is outerplanar. -/
theorem isOuterplanar_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) :
    (caterpillarGraph p).IsOuterplanar :=
  isOuterplanar_of_isAcyclic_of_finite (isAcyclic_caterpillarGraph p)

/-! #### Consecutive edge coloring of `caterpillarGraph p` -/

/-- Cumulative edge-color offset before spine vertex `i : Fin r` in `caterpillarGraph p`, defined
as `∑ j ∈ Finset.univ.filter (· < i), (p j + 1)`. -/
def caterpillarOffset {r : ℕ} (p : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), (p j + 1)

/-- Definitional expansion of `caterpillarOffset`. -/
lemma caterpillarOffset_def {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    caterpillarOffset p i = ∑ j ∈ Finset.univ.filter (· < i), (p j + 1) := rfl

private lemma caterpillarOffset_zero {r : ℕ} (p : Fin r → ℕ) {i : Fin r} (hi : i.val = 0) :
    caterpillarOffset p i = 0 := by
  rw [caterpillarOffset_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_filter, Fin.lt_def] at hj; omega

private lemma caterpillarOffset_step {r : ℕ} (p : Fin r → ℕ) {i j : Fin r}
    (hij : i.val + 1 = j.val) :
    caterpillarOffset p j = caterpillarOffset p i + (p i + 1) := by
  have hset : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]; omega
  have hnotMem : i ∉ Finset.univ.filter (· < i) := by simp
  rw [caterpillarOffset_def, caterpillarOffset_def, hset, Finset.sum_insert hnotMem, add_comm]

private lemma caterpillarOffset_le_of_lt {r : ℕ} (p : Fin r → ℕ) {i j : Fin r} (hij : i < j) :
    caterpillarOffset p i + (p i + 1) ≤ caterpillarOffset p j := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, Fin.ext_iff] at hk ⊢
    have : i.val < j.val := hij; omega
  have hnotMem : i ∉ Finset.univ.filter (· < i) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ p k + 1) hsub
  rw [Finset.sum_insert hnotMem, add_comm] at hle; exact hle

private lemma caterpillarOffset_last {r : ℕ} (p : Fin r → ℕ) {i : Fin r}
    (hi : i.val + 1 = r) :
    caterpillarOffset p i + p i = (r - 1) + ∑ j : Fin r, p j := by
  have huniv : (Finset.univ : Finset (Fin r)) = insert i (Finset.univ.filter (· < i)) := by
    ext k; have hk : k.val < r := k.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.lt_def, Fin.ext_iff]; omega
  have hnotMem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum : ∑ j : Fin r, (p j + 1) = (p i + 1) + caterpillarOffset p i := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hnotMem, caterpillarOffset_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum; omega

/-- Edge color function for `caterpillarGraph p`. -/
def caterpillarColorFun {r : ℕ} (p : Fin r → ℕ)
    (u v : Fin r ⊕ (Σ i : Fin r, Fin (p i))) : ℕ :=
  match u, v with
  | .inl i, .inl j => caterpillarOffset p (min i j) + p (min i j) + 1
  | .inl _, .inr x => caterpillarOffset p x.1 + x.2.val + 1
  | .inr x, .inl _ => caterpillarOffset p x.1 + x.2.val + 1
  | .inr _, .inr _ => 0

lemma caterpillarColorFun_symm {r : ℕ} (p : Fin r → ℕ)
    (u v : Fin r ⊕ (Σ i : Fin r, Fin (p i))) :
    caterpillarColorFun p u v = caterpillarColorFun p v u := by
  rcases u with i | x <;> rcases v with j | y <;> simp [caterpillarColorFun, min_comm]

/-- Explicit rainbow interval edge coloring of `caterpillarGraph p` assigning distinct consecutive
colors `1, ..., (r - 1) + ∑ i, p i` to all edges of `caterpillarGraph p`. -/
def caterpillarMaxColoring {r : ℕ} (p : Fin r → ℕ) : (caterpillarGraph p).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ caterpillarColorFun p u v)
    (fun u v _ ↦ caterpillarColorFun_symm p v u)

/-- Definitional expansion of `caterpillarMaxColoring`. -/
lemma caterpillarMaxColoring_def {r : ℕ} (p : Fin r → ℕ) :
    caterpillarMaxColoring p =
      EdgeLabeling.mk (fun u v _ ↦ caterpillarColorFun p u v)
        (fun u v _ ↦ caterpillarColorFun_symm p v u) := rfl

@[simp, grind =]
theorem caterpillarMaxColoring_get_inl_inl {r : ℕ} (p : Fin r → ℕ) (i j : Fin r)
    (h : (caterpillarGraph p).Adj (.inl i) (.inl j)) :
    (caterpillarMaxColoring p).get (.inl i) (.inl j) h =
      caterpillarOffset p (min i j) + p (min i j) + 1 := rfl

@[simp, grind =]
theorem caterpillarMaxColoring_get_inl_inr {r : ℕ} (p : Fin r → ℕ) (i : Fin r)
    (x : Σ j : Fin r, Fin (p j)) (h : (caterpillarGraph p).Adj (.inl i) (.inr x)) :
    (caterpillarMaxColoring p).get (.inl i) (.inr x) h =
      caterpillarOffset p x.1 + x.2.val + 1 := rfl

@[simp, grind =]
theorem caterpillarMaxColoring_get_inr_inl {r : ℕ} (p : Fin r → ℕ)
    (x : Σ i : Fin r, Fin (p i)) (j : Fin r) (h : (caterpillarGraph p).Adj (.inr x) (.inl j)) :
    (caterpillarMaxColoring p).get (.inr x) (.inl j) h =
      caterpillarOffset p x.1 + x.2.val + 1 := rfl

private lemma caterpillarMaxColoring_get_inl_neighbor {r : ℕ} (p : Fin r → ℕ) (i : Fin r)
    {w : Fin r ⊕ (Σ j : Fin r, Fin (p j))} (hw : (caterpillarGraph p).Adj (.inl i) w) :
    (∃ (j : Fin r), w = .inl j ∧ j.val + 1 = i.val ∧
        (caterpillarMaxColoring p).get (.inl i) w hw = caterpillarOffset p i) ∨
      (∃ (k : Fin (p i)), w = .inr ⟨i, k⟩ ∧
        (caterpillarMaxColoring p).get (.inl i) w hw = caterpillarOffset p i + k.val + 1) ∨
      (∃ (j : Fin r), w = .inl j ∧ i.val + 1 = j.val ∧
        (caterpillarMaxColoring p).get (.inl i) w hw = caterpillarOffset p i + p i + 1) := by
  rcases w with j | ⟨j, k⟩
  · have hadj : (pathGraph r).Adj i j := caterpillarGraph_adj_inl_inl.mp hw
    rw [pathGraph_adj] at hadj; rcases hadj with hij | hji
    · right; right; refine ⟨j, rfl, hij, ?_⟩
      have hmin : min i j = i := min_eq_left (Fin.le_def.mpr (by omega))
      simp [hmin]
    · left; refine ⟨j, rfl, hji, ?_⟩
      have hmin : min i j = j := min_eq_right (Fin.le_def.mpr (by omega))
      simp only [caterpillarMaxColoring_get_inl_inl, hmin]
      have := caterpillarOffset_step p hji; omega
  · have hij : i = j := caterpillarGraph_adj_inl_inr.mp hw; subst hij
    exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)

private lemma isProperEdgeColoring_caterpillarMaxColoring {r : ℕ} (p : Fin r → ℕ) :
    (caterpillarGraph p).IsProperEdgeColoring (caterpillarMaxColoring p) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro (i | ⟨i, k⟩) w₁ w₂ h₁ h₂ hcol
  · change (caterpillarGraph p).Adj (.inl i) w₁ at h₁
    change (caterpillarGraph p).Adj (.inl i) w₂ at h₂
    change (caterpillarMaxColoring p).get (.inl i) w₁ h₁ =
      (caterpillarMaxColoring p).get (.inl i) w₂ h₂ at hcol
    rcases caterpillarMaxColoring_get_inl_neighbor p i h₁ with
        ⟨j₁, hw₁, hj₁, hc₁⟩ | ⟨k₁, hw₁, hc₁⟩ | ⟨j₁, hw₁, hj₁, hc₁⟩ <;>
      rcases caterpillarMaxColoring_get_inl_neighbor p i h₂ with
        ⟨j₂, hw₂, hj₂, hc₂⟩ | ⟨k₂, hw₂, hc₂⟩ | ⟨j₂, hw₂, hj₂, hc₂⟩ <;>
      rw [hc₁, hc₂] at hcol
    · rw [hw₁, hw₂]; exact congrArg Sum.inl (Fin.ext (by omega))
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · rw [hw₁, hw₂]; have hk : k₁ = k₂ := Fin.ext (by omega); rw [hk]
    · exfalso; have := k₁.isLt; omega
    · exfalso; omega
    · exfalso; have := k₂.isLt; omega
    · rw [hw₁, hw₂]; exact congrArg Sum.inl (Fin.ext (by omega))
  · exact (isLeaf_caterpillarGraph_inr p i k).eq_of_adj h₁ h₂

private lemma ordConnected_incidentColorSet_caterpillarMaxColoring {r : ℕ} (p : Fin r → ℕ)
    (v : Fin r ⊕ (Σ i : Fin r, Fin (p i))) :
    Set.OrdConnected ((caterpillarMaxColoring p).incidentColorSet v) := by
  rcases v with i | ⟨i, k⟩
  · have hinc : (caterpillarMaxColoring p).incidentColorSet (.inl i) =
        Set.Icc (if i.val = 0 then 1 else caterpillarOffset p i)
          (if i.val + 1 < r then caterpillarOffset p i + p i + 1
            else caterpillarOffset p i + p i) := by
      ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]; refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, rfl⟩
        rcases caterpillarMaxColoring_get_inl_neighbor p i hw with
          ⟨j, rfl, hj, hc⟩ | ⟨k, rfl, hc⟩ | ⟨j, rfl, hj, hc⟩
        · rw [hc]; have hi0 : i.val ≠ 0 := by omega
          have := caterpillarOffset_step p hj; split_ifs <;> omega
        · rw [hc]; have := k.isLt
          by_cases hi0 : i.val = 0
          · have := caterpillarOffset_zero p hi0; split_ifs <;> omega
          · split_ifs <;> omega
        · rw [hc]; have hir : i.val + 1 < r := by have := j.isLt; omega
          by_cases hi0 : i.val = 0
          · have := caterpillarOffset_zero p hi0; split_ifs; omega
          · split_ifs; omega
      · intro hc; have := i.isLt
        have h0_imp : i.val = 0 → caterpillarOffset p i = 0 := caterpillarOffset_zero p
        by_cases h1 : 0 < i.val ∧ c = caterpillarOffset p i
        · have hadj : (caterpillarGraph p).Adj (.inl i) (.inl ⟨i.val - 1, by omega⟩) := by
            simp [pathGraph_adj]; omega
          refine ⟨.inl ⟨i.val - 1, by omega⟩, hadj, ?_⟩
          have hmin : min i ⟨i.val - 1, by omega⟩ = ⟨i.val - 1, by omega⟩ :=
            min_eq_right (Fin.le_def.mpr (by dsimp; omega))
          have := caterpillarOffset_step p (i := ⟨i.val - 1, by omega⟩) (j := i) (by dsimp; omega)
          simp only [caterpillarMaxColoring_get_inl_inl, hmin]; omega
        · by_cases h2 : i.val + 1 < r ∧ c = caterpillarOffset p i + p i + 1
          · have hadj : (caterpillarGraph p).Adj (.inl i) (.inl ⟨i.val + 1, by omega⟩) := by
              simp [pathGraph_adj]
            refine ⟨.inl ⟨i.val + 1, by omega⟩, hadj, ?_⟩
            have hmin : min i ⟨i.val + 1, by omega⟩ = i :=
              min_eq_left (Fin.le_def.mpr (by dsimp; omega))
            simp only [caterpillarMaxColoring_get_inl_inl, hmin, h2.2]
          · have hk_range : caterpillarOffset p i + 1 ≤ c ∧ c ≤ caterpillarOffset p i + p i := by
              split_ifs at hc <;> omega
            let k : Fin (p i) := ⟨c - (caterpillarOffset p i + 1), by omega⟩
            have hadj : (caterpillarGraph p).Adj (.inl i) (.inr ⟨i, k⟩) := rfl
            refine ⟨.inr ⟨i, k⟩, hadj, ?_⟩
            rw [caterpillarMaxColoring_get_inl_inr]; dsimp [k]; omega
    rw [hinc]; exact Set.ordConnected_Icc
  · have hinc : (caterpillarMaxColoring p).incidentColorSet (.inr ⟨i, k⟩) =
        {caterpillarOffset p i + k.val + 1} := by
      ext c; rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨.inl i, rfl, h.symm⟩⟩
      rintro ⟨w, hw, rfl⟩
      have hw_eq : w = .inl i := (isLeaf_caterpillarGraph_inr p i k).eq_of_adj hw rfl
      subst hw_eq; rfl
    rw [hinc]; exact Set.ordConnected_singleton

private lemma edge_owner_caterpillarMaxColoring {r : ℕ} (p : Fin r → ℕ)
    (e : (caterpillarGraph p).edgeSet) :
    ∃ (i : Fin r) (w : Fin r ⊕ (Σ j : Fin r, Fin (p j)))
      (_ : (caterpillarGraph p).Adj (.inl i) w),
      e.1 = s(.inl i, w) ∧ caterpillarOffset p i + 1 ≤ caterpillarMaxColoring p e ∧
      caterpillarMaxColoring p e ≤
        if i.val + 1 < r then caterpillarOffset p i + (p i + 1)
        else caterpillarOffset p i + p i := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
  have hval : caterpillarMaxColoring p ⟨s(u, v), hs⟩ = (caterpillarMaxColoring p).get u v hs := rfl
  change (caterpillarGraph p).Adj u v at hs
  rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩
  · have hadj : (pathGraph r).Adj i j := caterpillarGraph_adj_inl_inl.mp hs
    rw [pathGraph_adj] at hadj; rcases hadj with hij | hji
    · have hir : i.val + 1 < r := by have := j.isLt; omega
      have hmin : min i j = i := min_eq_left (Fin.le_def.mpr (by omega))
      refine ⟨i, .inl j, hs, rfl, ?_, ?_⟩
      · rw [hval, caterpillarMaxColoring_get_inl_inl, hmin]; omega
      · rw [hval, caterpillarMaxColoring_get_inl_inl, hmin]; split_ifs; omega
    · have hjr : j.val + 1 < r := by have := i.isLt; omega
      have hmin : min i j = j := min_eq_right (Fin.le_def.mpr (by omega))
      refine ⟨j, .inl i, hs.symm, Sym2.eq_swap, ?_, ?_⟩
      · rw [hval, caterpillarMaxColoring_get_inl_inl, hmin]; omega
      · rw [hval, caterpillarMaxColoring_get_inl_inl, hmin]; split_ifs; omega
  · have hij : i = j := caterpillarGraph_adj_inl_inr.mp hs; subst hij; have := l.isLt
    refine ⟨i, .inr ⟨i, l⟩, hs, rfl, ?_, ?_⟩
    · rw [hval, caterpillarMaxColoring_get_inl_inr]; dsimp; omega
    · rw [hval, caterpillarMaxColoring_get_inl_inr]; dsimp; split_ifs <;> omega
  · have hij : i = j := caterpillarGraph_adj_inr_inl.mp hs; subst hij; have := k.isLt
    refine ⟨i, .inr ⟨i, k⟩, hs.symm, Sym2.eq_swap, ?_, ?_⟩
    · rw [hval, caterpillarMaxColoring_get_inr_inl]; dsimp; omega
    · rw [hval, caterpillarMaxColoring_get_inr_inl]; dsimp; split_ifs <;> omega
  · exact False.elim hs

private lemma injective_caterpillarMaxColoring {r : ℕ} (p : Fin r → ℕ) :
    Injective (caterpillarMaxColoring p) := by
  intro e₁ e₂ heq
  obtain ⟨i₁, w₁, hw₁, he₁, hlow₁, hhigh₁⟩ := edge_owner_caterpillarMaxColoring p e₁
  obtain ⟨i₂, w₂, hw₂, he₂, hlow₂, hhigh₂⟩ := edge_owner_caterpillarMaxColoring p e₂
  have hhigh₁' : caterpillarMaxColoring p e₁ ≤ caterpillarOffset p i₁ + (p i₁ + 1) := by
    split_ifs at hhigh₁ <;> omega
  have hhigh₂' : caterpillarMaxColoring p e₂ ≤ caterpillarOffset p i₂ + (p i₂ + 1) := by
    split_ifs at hhigh₂ <;> omega
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := caterpillarOffset_le_of_lt p hlt; omega
    · rfl
    · have := caterpillarOffset_le_of_lt p hgt; omega
  subst hi_eq
  have hget₁ : (caterpillarMaxColoring p).get (.inl i₁) w₁ hw₁ = caterpillarMaxColoring p e₁ :=
    congrArg (caterpillarMaxColoring p) (Subtype.ext he₁.symm)
  have hget₂ : (caterpillarMaxColoring p).get (.inl i₁) w₂ hw₂ = caterpillarMaxColoring p e₂ :=
    congrArg (caterpillarMaxColoring p) (Subtype.ext he₂.symm)
  have hw_eq : w₁ = w₂ :=
    isProperEdgeColoring_iff_forall_adj.mp (isProperEdgeColoring_caterpillarMaxColoring p)
      (.inl i₁) w₁ w₂ hw₁ hw₂ (hget₁.trans (heq.trans hget₂.symm))
  exact Subtype.ext (he₁.trans (hw_eq ▸ he₂.symm))

/-- For `1 ≤ r`, `caterpillarMaxColoring p` is a normalized interval
$((r - 1) + \sum_{i : \mathrm{Fin}\ r} p(i))$-coloring of `caterpillarGraph p`. -/
theorem isNormalizedIntervalEdgeColoring_caterpillarMaxColoring {r : ℕ} (p : Fin r → ℕ)
    (hr : 1 ≤ r) :
    (caterpillarGraph p).IsNormalizedIntervalEdgeColoring ((r - 1) + ∑ i : Fin r, p i)
      (caterpillarMaxColoring p) := by
  refine ⟨isProperEdgeColoring_caterpillarMaxColoring p, ?_,
    ordConnected_incidentColorSet_caterpillarMaxColoring p⟩
  let N := (r - 1) + ∑ i : Fin r, p i
  let f : (caterpillarGraph p).edgeSet → ℕ := caterpillarMaxColoring p
  have hsub : Set.range f ⊆ Set.Ico 1 (1 + N) := by
    rintro _ ⟨e, rfl⟩
    obtain ⟨i, _, _, _, hlow, hhigh⟩ := edge_owner_caterpillarMaxColoring p e
    let ilast : Fin r := ⟨r - 1, by omega⟩
    have hlast_eq : caterpillarOffset p ilast + p ilast = N :=
      caterpillarOffset_last p (i := ilast) (by dsimp [ilast]; omega)
    have hle_N : f e ≤ N := by
      change caterpillarMaxColoring p e ≤ N
      by_cases hir : i.val + 1 < r
      · have hlt : i < ilast := Fin.lt_def.mpr (by dsimp [ilast]; omega)
        have := caterpillarOffset_le_of_lt p hlt; split_ifs at hhigh; omega
      · have hi_eq : i = ilast := Fin.ext (by have := i.isLt; dsimp [ilast]; omega)
        split_ifs at hhigh; rw [hi_eq] at hhigh; omega
    rw [Set.mem_Ico]; change 1 ≤ caterpillarMaxColoring p e ∧ f e < 1 + N; omega
  have hcard : (Set.Ico 1 (1 + N)).ncard ≤ (Set.range f).ncard := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico,
      ← Set.image_univ, Set.ncard_image_of_injective _ (injective_caterpillarMaxColoring p),
      Set.ncard_univ, Nat.card_coe_set_eq, ncard_edgeSet_caterpillarGraph p hr]; omega
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.finite_Ico _ _)

/-- For `1 ≤ r` and at least `2` vertices (`2 ≤ r + ∑ i, p i`), `caterpillarGraph p` is interval
colorable. -/
theorem isIntervalColorable_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hcard : 2 ≤ Nat.card (Fin r ⊕ (Σ i : Fin r, Fin (p i)))) :
    (caterpillarGraph p).IsIntervalColorable := by
  rw [Nat.card_eq_fintype_card, card_caterpillarGraph_vertex] at hcard
  exact ⟨(r - 1) + ∑ i : Fin r, p i, by omega, caterpillarMaxColoring p,
    (isNormalizedIntervalEdgeColoring_caterpillarMaxColoring p hr).isIntervalEdgeColoring⟩

/-- For `1 ≤ r` and at least `2` vertices, the maximum interval edge-coloring span $W(T)$ of
`caterpillarGraph p` equals $|V(T)| - 1$. -/
theorem maxIntervalColors_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hcard : 2 ≤ Nat.card (Fin r ⊕ (Σ i : Fin r, Fin (p i)))) :
    (caterpillarGraph p).maxIntervalColors =
      Nat.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) - 1 := by
  have hV : Nat.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) - 1 = (r - 1) + ∑ i : Fin r, p i := by
    rw [Nat.card_eq_fintype_card, card_caterpillarGraph_vertex]; omega
  rw [hV]
  refine le_antisymm ?_
    (IsIntervalColorable.le_maxIntervalColors (by omega)
      (isNormalizedIntervalEdgeColoring_caterpillarMaxColoring p hr).isIntervalEdgeColoring)
  obtain ⟨_, _, hC⟩ := (isIntervalColorable_caterpillarGraph p hr hcard).maxIntervalColors_mem
  exact hC.le_ncard_edgeSet.trans_eq (ncard_edgeSet_caterpillarGraph p hr)

end CaterpillarSharpness

/-! ### 3. General Finite Trees and Caterpillar Trees $T_n$ -/

section TreeAndGeneralCaterpillar

variable {V : Type*}

/-- Every finite tree `G` is outerplanar. -/
theorem isOuterplanar_of_isTree [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsOuterplanar :=
  hG.isOuterplanar

/-- Every nonempty (edgeless-distinct) finite tree `G ≠ ⊥` is interval colorable. -/
theorem isIntervalColorable_of_isTree [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (hne : G ≠ ⊥) : G.IsIntervalColorable :=
  hG.isAcyclic.isIntervalColorable hne

/-- Every finite tree `G` on at least `2` vertices is interval colorable. -/
theorem isIntervalColorable_of_isTree_of_two_le_card [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (hV : 2 ≤ Nat.card V) : G.IsIntervalColorable := by
  have hne : G ≠ ⊥ := by
    intro hbot
    subst hbot
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hG.connected.preconnected u v
    cases w with
    | nil => exact huv rfl
    | @cons _ _ _ h _ => exact h
  exact isIntervalColorable_of_isTree hG hne

/-- A finite graph on at most `1` vertex (such as the trivial tree $K_1$) has no edges and is
therefore not interval colorable (`IsIntervalColorable` requires `0 < t`). -/
theorem not_isIntervalColorable_of_card_le_one [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V ≤ 1) : ¬ G.IsIntervalColorable := by
  intro hcol
  have h1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr hcol.nontrivial
  omega

/-- Every finite caterpillar `G` (`SimpleGraph.IsCaterpillar`) is outerplanar. -/
theorem isOuterplanar_of_isCaterpillar [Finite V] {G : SimpleGraph V} (hG : G.IsCaterpillar) :
    G.IsOuterplanar :=
  isOuterplanar_of_isTree hG.isTree

/-- Every finite caterpillar `G` on at least `2` vertices is interval colorable. -/
theorem isIntervalColorable_of_isCaterpillar [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) (hV : 2 ≤ Nat.card V) : G.IsIntervalColorable :=
  isIntervalColorable_of_isTree_of_two_le_card hG.isTree hV

/-- **Sharpness of Theorem 2.5 for arbitrary caterpillar trees $T_n$**: every finite caterpillar
`G` on `2 ≤ Nat.card V` vertices satisfies $W(G) = |V(G)| - 1$. -/
theorem maxIntervalColors_of_isCaterpillar [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) (hV : 2 ≤ Nat.card V) :
    G.maxIntervalColors = Nat.card V - 1 := by
  obtain ⟨r, p, hr, ⟨e⟩⟩ := hG.exists_iso_caterpillarGraph
  have hcard : Nat.card V = Nat.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    Nat.card_congr e.toEquiv
  rw [e.maxIntervalColors_eq, maxIntervalColors_caterpillarGraph p hr (hcard ▸ hV), hcard]

/-- For every `n ≥ 2`, there exists a caterpillar tree on `Fin n` attaining
$W(T_n) = n - 1$. -/
theorem exists_isCaterpillar_maxIntervalColors_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsCaterpillar ∧ G.IsOuterplanar ∧ G.IsIntervalColorable ∧
        G.maxIntervalColors = n - 1 :=
  ⟨pathGraph n, isCaterpillar_pathGraph (by omega),
    isOuterplanar_of_isCaterpillar (isCaterpillar_pathGraph (by omega)),
    isIntervalColorable_pathGraph hn, maxIntervalColors_pathGraph hn⟩

end TreeAndGeneralCaterpillar

end Papers.arxiv_2303_11466
