module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.C12C14Algo
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Cycles (`k ∈ {2, 3, 4, 5}`) and Lemma 1 (`lem:de-Censor-Hillel-et-al`)

This module provides a self-contained proof (under standard Lean axioms) of **Lemma 1**
(`lem:de-Censor-Hillel-et-al`, Censor-Hillel, Fischer, Gonen, Le Gall, Oshman, Zwick 2020,
recalled in Section 2.2 of `arXiv:2304.02360`): constant-threshold `color-BFS` bad-neighbor bounds
and `O(n^{1 - 1/k})`-round CONGEST algorithms for `C_{2k}`-freeness for all `k ∈ {2, 3, 4, 5}`.
It also exports reusable structural bounds (`maxDisjointPaths_le_one_of_not_inCycle`,
`two_sources_bound_card_le_one`, `depth_one_bipartite_bound`, `depth_two_c10_bound`) used in
`C10C12Algo.lean` and `IncrementalFamilies.lean`.

## Main definitions

* `Papers.arxiv_2304_02360.fSmall`, `Papers.arxiv_2304_02360.TSmall`: threshold factor and
  schedule for `C_{2k}` (`k ∈ {2, 3, 4, 5}`).
* `Papers.arxiv_2304_02360.badSetSmall`, `Papers.arxiv_2304_02360.badUnionSmallLeft`,
  `Papers.arxiv_2304_02360.badUnionSmallBoth`: bad-neighbor sets for arbitrary `k`.
* `Papers.arxiv_2304_02360.algoC2k`, `Papers.arxiv_2304_02360.algoC2kRounds`: threshold-based
  CONGEST algorithm and round count for `C_{2k}`-freeness (`k ∈ {2, 3, 4, 5}`).

## Main results

* `Papers.arxiv_2304_02360.maxDisjointPaths_le_one_of_not_inCycle`,
  `Papers.arxiv_2304_02360.two_sources_bound_card_le_one`,
  `Papers.arxiv_2304_02360.depth_one_bipartite_bound`,
  `Papers.arxiv_2304_02360.depth_two_c10_bound`: reusable structural bad-neighbor bounds.
* `Papers.arxiv_2304_02360.lemma_censor_hillel_et_al`: **Lemma 1** (`lem:de-Censor-Hillel-et-al`)
  and `O(n^{1 - 1/k})`-round `C_{2k}`-freeness decision for `k ∈ {2, 3, 4, 5}`.
-/

namespace Papers.arxiv_2304_02360

public section

/-! ### Reusable cycle reflection and generic bad-neighbor bounds -/

section GenericBounds

variable {V : Type*} [Fintype V]

/-- Reflection of a `2k`-cycle `u` fixing `u_0` and reversing the orientation (`u'(j) = u(-j)`). -/
def reflectCycleK {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)]
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G :=
  u.comp (cycleGraphReflect (2 * k)).toCopy

omit [Fintype V] in
lemma reflectCycleK_apply {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)]
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G) (j : Fin (2 * k)) :
    reflectCycleK u j = u (-j) :=
  congrArg u (cycleGraphReflect_apply j)

omit [Fintype V] in
lemma reflectCycleK_wellColored {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)]
    {col : V → Option (Fin (2 * k))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    (hcol : ∀ j : Fin (2 * k), col (u j) = some j) (j : Fin (2 * k)) :
    reflectColor (k := k) col (reflectCycleK u j) = some j := by
  rw [reflectColor_apply, reflectCycleK_apply, hcol (-j)]
  exact reflectColorVal_some_neg (k := k) j

/-- **Two-disjoint-paths bound**: if `layer s = none`, `layer t = some i` (`i ≥ 1`), and `s` does
not lie in any `(2 * i + 2)`-cycle, then `maxDisjointPaths G layer i s t ≤ 1`. -/
theorem maxDisjointPaths_le_one_of_not_inCycle {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} (hi : 1 ≤ i) {s t : V} (hs : layer s = none) (ht : layer t = some i)
    (hno : ¬ InCycle G (2 * i + 2) s) :
    maxDisjointPaths G layer i s t ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hdisj⟩ := (hasDisjointWellColoredPaths_iff _ _ _ _ _ _).mp
    ((lt_maxDisjointPaths_iff (by omega)).mp hgt)
  exact hno (inCycle_two_disjoint_paths hi hs ht (P ⟨0, by omega⟩) (P ⟨1, by omega⟩)
    (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega)))

/-- **Two-sources bound**: for `i ≥ 1`, any set `B` of neighbors `s` of `u0` with `layer s = none`,
`¬ InCycle G (2 * i + 4) s`, and `i + 1 < maxDisjointPaths G layer i s t` has cardinality at most
`1`. -/
theorem two_sources_bound_card_le_one {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} (hi : 1 ≤ i) {u0 t : V} (hu0 : layer u0 = some 0) (ht : layer t = some i)
    {B : Finset V}
    (hB : ∀ s ∈ B, G.Adj u0 s ∧ layer s = none ∧ ¬ InCycle G (2 * i + 4) s ∧
      i + 1 < maxDisjointPaths G layer i s t) :
    B.card ≤ 1 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hadj₁, hcol₁, hno₁, hrho₁⟩ := hB s₁ hs₁
  obtain ⟨hadj₂, hcol₂, _, hrho₂⟩ := hB s₂ hs₂
  have h1lt : ({u0} : Finset V).card < maxDisjointPaths G layer i s₁ t := by
    rw [Finset.card_singleton]; omega
  obtain ⟨p₁, hp₁⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) h1lt
  have hFlt : (insert u0 p₁.internalFinset).card < maxDisjointPaths G layer i s₂ t := by
    have hcard : (insert u0 p₁.internalFinset).card ≤ i + 1 := by
      have h1 := Finset.card_insert_le u0 p₁.internalFinset
      rw [p₁.card_internalFinset] at h1
      exact h1
    omega
  obtain ⟨p₂, hp₂⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hFlt
  have hp₁u0 : p₁.vert ⟨0, by omega⟩ ≠ u0 := by
    intro heq
    have hmem : p₁.vert ⟨0, by omega⟩ ∈ p₁.internalFinset :=
      (p₁.mem_internalFinset_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩
    rw [heq] at hmem
    exact Finset.disjoint_left.mp hp₁ hmem (Finset.mem_singleton_self u0)
  have hp₂u0 : p₂.vert ⟨0, by omega⟩ ≠ u0 := by
    intro heq
    have hmem : p₂.vert ⟨0, by omega⟩ ∈ p₂.internalFinset :=
      (p₂.mem_internalFinset_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩
    rw [heq] at hmem
    exact Finset.disjoint_left.mp hp₂ hmem (Finset.mem_insert_self u0 _)
  have hdisj : p₁.InternallyDisjoint p₂ := by
    rw [← WellColoredPath.disjoint_internalFinset_iff]
    exact (Disjoint.mono_right (Finset.subset_insert u0 p₁.internalFinset) hp₂).symm
  exact hno₁ (inCycle_two_sources_disjoint_paths hi hne hu0 hcol₁ hcol₂ ht hadj₁ hadj₂
    p₁ p₂ hdisj hp₁u0 hp₂u0)

/-- **Depth-1 bipartite degeneracy bound**: for `m ≥ 1` and `k ≥ 2`, any set `B` of neighbors `s`
of `u_0` with `col s = none`, `¬ InCycle G (2 * m + 2) s`, and
`5 * (2 * m - 1) < maxDisjointPaths G (leftLayer k col) 1 s (u_1)` satisfies
`4 * B.card ≤ (coloredNeighbors G col 0 (u_1)).card`. -/
theorem depth_one_bipartite_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {col : V → Option (Fin (2 * k))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    (hu0 : col (u ⟨0, by omega⟩) = some ⟨0, by omega⟩)
    {B : Finset V}
    (hB : ∀ s ∈ B, G.Adj (u ⟨0, by omega⟩) s ∧ col s = none ∧ ¬ InCycle G (2 * m + 2) s ∧
      5 * (2 * m - 1) < maxDisjointPaths G (leftLayer k col) 1 s (u ⟨1, by omega⟩)) :
    4 * B.card ≤ (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card := by
  classical
  let W0 : Finset V :=
    (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).erase (u ⟨0, by omega⟩)
  have hdisj : Disjoint B W0 := by
    rw [Finset.disjoint_left]
    intro x hxB hxW
    have hnone := (hB x hxB).2.1
    have hsome := ((mem_coloredNeighbors_iff).mp (Finset.mem_of_mem_erase hxW)).2
    rw [hnone] at hsome
    cases hsome
  have hu0B : u ⟨0, by omega⟩ ∉ B := fun h ↦ by
    have hnone := (hB _ h).2.1
    rw [hu0] at hnone; cases hnone
  have hu0W : u ⟨0, by omega⟩ ∉ W0 := Finset.notMem_erase _ _
  have hdeg : ∀ s ∈ B, 5 * (2 * m - 1) ≤ (W0.filter (G.Adj s)).card := by
    intro s hs
    have hrho := (hB s hs).2.2.2
    let M : ℕ := 5 * (2 * m - 1) + 1
    obtain ⟨P, hPdisj⟩ := (hasDisjointWellColoredPaths_iff _ _ _ _ _ _).mp
      ((lt_maxDisjointPaths_iff (by omega)).mp hrho)
    let img : Finset V := Finset.univ.image fun a : Fin M ↦ (P a).vert ⟨0, by omega⟩
    have hinj : Function.Injective (fun a : Fin M ↦ (P a).vert ⟨0, by omega⟩) := by
      intro a b hab
      by_contra hne
      exact ((WellColoredPath.internallyDisjoint_iff (P a) (P b)).mp (hPdisj a b hne))
        ⟨0, by omega⟩ hab
    have himg_card : img.card = M := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsub : img.erase (u ⟨0, by omega⟩) ⊆ W0.filter (G.Adj s) := by
      intro w hw
      obtain ⟨hwne, hwimg⟩ := Finset.mem_erase.mp hw
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hwimg
      have hlayer := (P a).color_vert ⟨0, by omega⟩
      obtain ⟨j, hjcol, hjval⟩ := (leftLayer_eq_some_iff (by omega)).mp hlayer
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext hjval
      rw [hj0] at hjcol
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, ?_⟩, (P a).adj_start (by omega)⟩
      exact (mem_coloredNeighbors_iff).mpr ⟨((P a).adj_end (by omega)).symm, hjcol⟩
    have her : M - 1 ≤ (img.erase (u ⟨0, by omega⟩)).card := by
      have := Finset.pred_card_le_card_erase (a := u ⟨0, by omega⟩) (s := img)
      omega
    exact (by dsimp only [M]; omega : 5 * (2 * m - 1) ≤ M - 1).trans
      (her.trans (Finset.card_le_card hsub))
  have hsum_ge : 5 * (2 * m - 1) * B.card ≤ ∑ s ∈ B, (W0.filter (G.Adj s)).card := by
    calc 5 * (2 * m - 1) * B.card
        = ∑ _s ∈ B, 5 * (2 * m - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ B, (W0.filter (G.Adj s)).card := Finset.sum_le_sum hdeg
  have hsum_le : ∑ s ∈ B, (W0.filter (G.Adj s)).card ≤ (2 * m - 1) * (B.card + W0.card) :=
    bipartite_edges_le_of_no_apex_cycle hdisj hu0B hu0W (fun s hs ↦ (hB s hs).1) hm
      (fun s hs ↦ (hB s hs).2.2.1)
  have hpos : 0 < 2 * m - 1 := by omega
  have h4 : 4 * B.card ≤ W0.card := by nlinarith
  exact h4.trans Finset.card_erase_le

omit [Fintype V] in
private lemma col_eq_of_leftLayer_eq_some {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k)
    {col : V → Option (Fin (2 * k))} {x : V} (h : leftLayer k col x = some i) :
    col x = some ⟨i, by omega⟩ := by
  obtain ⟨j, hj, hval⟩ := (leftLayer_eq_some_iff hi).mp h
  have : j = ⟨i, by omega⟩ := Fin.ext hval
  rwa [← this]

/-- **Depth-2 bound for `C_{10}`-avoidance** (used for both `C_{10}` and `{C_{10}, C_{12}}`):
for any `k ≥ 5` and `u : Copy (cycleGraph (2 * k)) G` well-colored on `{0, 1, 2}`, any set `B` of
neighbors `s` of `u_0` with `col s = none`, `¬ InCycle G 10 s`, and
`6 < maxDisjointPaths G (leftLayer k col) 2 s (u_2)` satisfies
`|B| ≤ (1 / 5) * |coloredNeighbors G col 1 (u_2)| + 2`. -/
theorem depth_two_c10_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k) {col : V → Option (Fin (2 * k))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    (hu0 : col (u ⟨0, by omega⟩) = some ⟨0, by omega⟩)
    (hu1 : col (u ⟨1, by omega⟩) = some ⟨1, by omega⟩)
    (hu2 : col (u ⟨2, by omega⟩) = some ⟨2, by omega⟩)
    {B : Finset V}
    (hB : ∀ s ∈ B, G.Adj (u ⟨0, by omega⟩) s ∧ col s = none ∧ ¬ InCycle G 10 s ∧
      6 < maxDisjointPaths G (leftLayer k col) 2 s (u ⟨2, by omega⟩)) :
    (B.card : ℝ) ≤
      (1 / 5 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) + 2 := by
  classical
  by_cases hB3 : 3 ≤ B.card
  · have hno_m0 : ∀ {s₁ s₂ x₀ : V}, s₁ ∈ B → s₂ ∈ B → s₁ ≠ s₂ →
        col x₀ = some ⟨0, by omega⟩ → x₀ ≠ u ⟨0, by omega⟩ →
        G.Adj s₁ x₀ → G.Adj s₂ x₀ → False := by
      intro s₁ s₂ x₀ hs₁ hs₂ hne12 hx₀_col hx₀_ne hadj₁x hadj₂x
      have hex3 : (B \ ({s₁, s₂} : Finset V)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : B ⊆ ({s₁, s₂} : Finset V) := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := (Finset.card_le_card hsub).trans (Finset.card_le_two)
        omega
      obtain ⟨s₃, hs₃_mem⟩ := hex3
      obtain ⟨hs₃, hs₃_not⟩ := Finset.mem_sdiff.mp hs₃_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs₃_not
      have hne31 : s₃ ≠ s₁ := hs₃_not.1
      have hne32 : s₃ ≠ s₂ := hs₃_not.2
      obtain ⟨hadj_u0s₁, hcs₁, hno10_1, _⟩ := hB s₁ hs₁
      obtain ⟨hadj_u0s₂, hcs₂, _, hrho₂⟩ := hB s₂ hs₂
      obtain ⟨hadj_u0s₃, hcs₃, _, hrho₃⟩ := hB s₃ hs₃
      let F₂ : Finset V := {u ⟨0, by omega⟩, x₀}
      have hF₂ : F₂.card < maxDisjointPaths G (leftLayer k col) 2 s₂ (u ⟨2, by omega⟩) := by
        have : F₂.card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨p₂, hp₂⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF₂
      let w02 : V := p₂.vert ⟨0, by omega⟩
      let w12 : V := p₂.vert ⟨1, by omega⟩
      let F₃ : Finset V := {u ⟨0, by omega⟩, x₀, w02, w12}
      have hF₃ : F₃.card < maxDisjointPaths G (leftLayer k col) 2 s₃ (u ⟨2, by omega⟩) := by
        have h1 : F₃.card ≤ 4 := by
          dsimp only [F₃]
          have := Finset.card_insert_le (u ⟨0, by omega⟩) {x₀, w02, w12}
          have := Finset.card_insert_le x₀ {w02, w12}
          have := Finset.card_le_two (a := w02) (b := w12)
          omega
        omega
      obtain ⟨p₃, hp₃⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF₃
      let w03 : V := p₃.vert ⟨0, by omega⟩
      let w13 : V := p₃.vert ⟨1, by omega⟩
      have hp₂_0 : col w02 = some ⟨0, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₂.color_vert ⟨0, by omega⟩)
      have hp₂_1 : col w12 = some ⟨1, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₂.color_vert ⟨1, by omega⟩)
      have hp₃_0 : col w03 = some ⟨0, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₃.color_vert ⟨0, by omega⟩)
      have hp₃_1 : col w13 = some ⟨1, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₃.color_vert ⟨1, by omega⟩)
      have hp₂_notF₂ : ∀ j : Fin 2, p₂.vert j ∉ F₂ := fun j hmem ↦
        Finset.disjoint_left.mp hp₂ ((p₂.mem_internalFinset_iff _).mpr ⟨j, rfl⟩) hmem
      have hp₃_notF₃ : ∀ j : Fin 2, p₃.vert j ∉ F₃ := fun j hmem ↦
        Finset.disjoint_left.mp hp₃ ((p₃.mem_internalFinset_iff _).mpr ⟨j, rfl⟩) hmem
      have hne_p₂0_u0 : w02 ≠ u ⟨0, by omega⟩ := fun h ↦
        hp₂_notF₂ ⟨0, by omega⟩ (by change w02 ∈ F₂; rw [h]; exact Finset.mem_insert_self _ _)
      have hne_p₂0_x0 : w02 ≠ x₀ := fun h ↦
        hp₂_notF₂ ⟨0, by omega⟩ (by
          change w02 ∈ F₂; rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hne_p₃0_u0 : w03 ≠ u ⟨0, by omega⟩ := fun h ↦
        hp₃_notF₃ ⟨0, by omega⟩ (by change w03 ∈ F₃; rw [h]; exact Finset.mem_insert_self _ _)
      have hne_p₃0_x0 : w03 ≠ x₀ := fun h ↦
        hp₃_notF₃ ⟨0, by omega⟩ (by
          change w03 ∈ F₃; rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hne_p₃0_p₂0 : w03 ≠ w02 := fun h ↦
        hp₃_notF₃ ⟨0, by omega⟩ (by
          change w03 ∈ F₃; rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hne_p₃1_p₂1 : w13 ≠ w12 := fun h ↦
        hp₃_notF₃ ⟨1, by omega⟩ (by
          change w13 ∈ F₃; rw [h]
          exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have hcol_ne : ∀ {a b : V}, col a ≠ col b → a ≠ b := fun h hab ↦ h (congrArg col hab)
      let L : List V := [u ⟨0, by omega⟩, s₁, x₀, s₂, w02, w12, u ⟨2, by omega⟩, w13, w03, s₃]
      have hnodup : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩,
          ⟨?_, ?_⟩, ?_⟩ <;>
          first
          | exact hne12 | exact hne31.symm | exact hne32.symm | exact hx₀_ne.symm
          | exact hne_p₂0_u0.symm | exact hne_p₂0_x0.symm
          | exact hne_p₃0_u0.symm | exact hne_p₃0_x0.symm
          | exact hne_p₃0_p₂0.symm | exact hne_p₃1_p₂1.symm
          | (apply hcol_ne; simp only [hu0, hu2, hcs₁, hcs₂, hcs₃, hx₀_col,
              hp₂_0, hp₂_1, hp₃_0, hp₃_1, ne_eq, Option.some.injEq, Fin.mk.injEq, reduceCtorEq,
              not_false_eq_true, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff])
      have hadjL : ∀ i : Fin L.length,
          G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by simp [L])⟩) := by
        intro ⟨j, hj⟩
        have hj10 : j < 10 := by simpa [L] using hj
        interval_cases j <;>
          simp only [L, List.get_eq_getElem, List.length_cons, List.length_nil,
            List.getElem_cons_zero, List.getElem_cons_succ]
        · exact hadj_u0s₁
        · exact hadj₁x
        · exact hadj₂x.symm
        · exact p₂.adj_start (by omega)
        · exact p₂.adj_step 0 (by omega)
        · exact p₂.adj_end (by omega)
        · exact (p₃.adj_end (by omega)).symm
        · exact (p₃.adj_step 0 (by omega)).symm
        · exact (p₃.adj_start (by omega)).symm
        · exact hadj_u0s₃.symm
      exact hno10_1 (inCycle_of_list L (by omega) (by simp [L]) hnodup hadjL (by simp [L]))
    have hno_m1 : ∀ {s₁ s₂ : V}, s₁ ∈ B → s₂ ∈ B → s₁ ≠ s₂ →
        ∀ (p₁ : WellColoredPath G (leftLayer k col) 2 s₁ (u ⟨2, by omega⟩))
          (pz : WellColoredPath G (leftLayer k col) 2 s₂ (u ⟨2, by omega⟩)),
          p₁.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩ → p₁.vert ⟨1, by omega⟩ ≠ u ⟨1, by omega⟩ →
          pz.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩ →
          p₁.vert ⟨1, by omega⟩ = pz.vert ⟨1, by omega⟩ → False := by
      intro s₁ s₂ hs₁ hs₂ hne12 p₁ pz hp₁0_ne hp₁1_ne hpz0_ne hmerge
      obtain ⟨hadj_u0s₁, hcs₁, hno10_1, _⟩ := hB s₁ hs₁
      obtain ⟨_, hcs₂, _, hrho₂⟩ := hB s₂ hs₂
      let w01 : V := p₁.vert ⟨0, by omega⟩
      let w11 : V := p₁.vert ⟨1, by omega⟩
      let z0 : V := pz.vert ⟨0, by omega⟩
      have hp₁_0 : col w01 = some ⟨0, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₁.color_vert ⟨0, by omega⟩)
      have hp₁_1 : col w11 = some ⟨1, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₁.color_vert ⟨1, by omega⟩)
      have hpz_0 : col z0 = some ⟨0, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (pz.color_vert ⟨0, by omega⟩)
      have hne_p₁0_pz0 : w01 ≠ z0 := fun h ↦
        hno_m0 hs₁ hs₂ hne12 hp₁_0 hp₁0_ne (p₁.adj_start (by omega))
          (h ▸ pz.adj_start (by omega))
      let F₂ : Finset V := {u ⟨0, by omega⟩, u ⟨1, by omega⟩, z0, w01, w11}
      have hF₂ : F₂.card < maxDisjointPaths G (leftLayer k col) 2 s₂ (u ⟨2, by omega⟩) := by
        have h1 : F₂.card ≤ 5 := by
          dsimp only [F₂]
          have := Finset.card_insert_le (u ⟨0, by omega⟩) {u ⟨1, by omega⟩, z0, w01, w11}
          have := Finset.card_insert_le (u ⟨1, by omega⟩) {z0, w01, w11}
          have := Finset.card_insert_le z0 {w01, w11}
          have := Finset.card_le_two (a := w01) (b := w11)
          omega
        omega
      obtain ⟨p₂, hp₂⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF₂
      let w02 : V := p₂.vert ⟨0, by omega⟩
      let w12 : V := p₂.vert ⟨1, by omega⟩
      have hp₂_0 : col w02 = some ⟨0, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₂.color_vert ⟨0, by omega⟩)
      have hp₂_1 : col w12 = some ⟨1, by omega⟩ :=
        col_eq_of_leftLayer_eq_some (by omega) (by omega) (p₂.color_vert ⟨1, by omega⟩)
      have hp₂_notF₂ : ∀ j : Fin 2, p₂.vert j ∉ F₂ := fun j hmem ↦
        Finset.disjoint_left.mp hp₂ ((p₂.mem_internalFinset_iff _).mpr ⟨j, rfl⟩) hmem
      have hne_p₂0_u0 : w02 ≠ u ⟨0, by omega⟩ := fun h ↦
        hp₂_notF₂ ⟨0, by omega⟩ (by change w02 ∈ F₂; rw [h]; exact Finset.mem_insert_self _ _)
      have hne_p₂0_pz0 : w02 ≠ z0 := fun h ↦
        hp₂_notF₂ ⟨0, by omega⟩ (by
          change w02 ∈ F₂; rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hne_p₂0_p₁0 : w02 ≠ w01 := fun h ↦
        hp₂_notF₂ ⟨0, by omega⟩ (by
          change w02 ∈ F₂; rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have hne_p₂1_u1 : w12 ≠ u ⟨1, by omega⟩ := fun h ↦
        hp₂_notF₂ ⟨1, by omega⟩ (by
          change w12 ∈ F₂; rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hne_p₂1_p₁1 : w12 ≠ w11 := fun h ↦
        hp₂_notF₂ ⟨1, by omega⟩ (by
          change w12 ∈ F₂; rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      have hcol_ne : ∀ {a b : V}, col a ≠ col b → a ≠ b := fun h hab ↦ h (congrArg col hab)
      let L : List V :=
        [u ⟨0, by omega⟩, s₁, w01, w11, z0, s₂, w02, w12, u ⟨2, by omega⟩, u ⟨1, by omega⟩]
      have hnodup : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩,
          ⟨?_, ?_⟩, ?_⟩ <;>
          first
          | exact hne12 | exact hp₁0_ne.symm | exact hp₁1_ne | exact hpz0_ne.symm
          | exact hne_p₁0_pz0 | exact hne_p₂0_u0.symm | exact hne_p₂0_pz0.symm
          | exact hne_p₂0_p₁0.symm | exact hne_p₂1_u1 | exact hne_p₂1_p₁1.symm
          | (apply hcol_ne; simp only [hu0, hu1, hu2, hcs₁, hcs₂,
              hp₁_0, hp₁_1, hpz_0, hp₂_0, hp₂_1, ne_eq, Option.some.injEq, Fin.mk.injEq,
              reduceCtorEq, not_false_eq_true, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
              Nat.reduceEqDiff])
      have hadjL : ∀ i : Fin L.length,
          G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by simp [L])⟩) := by
        intro ⟨j, hj⟩
        have hj10 : j < 10 := by simpa [L] using hj
        interval_cases j <;>
          simp only [L, List.get_eq_getElem, List.length_cons, List.length_nil,
            List.getElem_cons_zero, List.getElem_cons_succ]
        · exact hadj_u0s₁
        · exact p₁.adj_start (by omega)
        · exact p₁.adj_step 0 (by omega)
        · change G.Adj w11 z0; rw [show w11 = pz.vert ⟨1, by omega⟩ from hmerge]
          exact (pz.adj_step 0 (by omega)).symm
        · exact (pz.adj_start (by omega)).symm
        · exact p₂.adj_start (by omega)
        · exact p₂.adj_step 0 (by omega)
        · exact p₂.adj_end (by omega)
        · exact (u.toHom.map_rel (cycleGraph_adj_succ (m := 2 * k) (j := 1)
            (by omega) (by omega))).symm
        · exact (u.toHom.map_rel (cycleGraph_adj_succ (m := 2 * k) (j := 0)
            (by omega) (by omega))).symm
      exact hno10_1 (inCycle_of_list L (by omega) (by simp [L]) hnodup hadjL (by simp [L]))
    have hT_ex : ∀ s ∈ B, ∃ T : Finset V,
        5 ≤ T.card ∧ T ⊆ coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩) ∧
        ∀ x ∈ T, ∃ p : WellColoredPath G (leftLayer k col) 2 s (u ⟨2, by omega⟩),
          p.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩ ∧
          p.vert ⟨1, by omega⟩ ≠ u ⟨1, by omega⟩ ∧ p.vert ⟨1, by omega⟩ = x := by
      intro s hs
      obtain ⟨P, hPdisj⟩ := (hasDisjointWellColoredPaths_iff _ _ _ _ _ _).mp
        ((lt_maxDisjointPaths_iff (by omega)).mp (hB s hs).2.2.2)
      let bad0 : Finset (Fin 7) :=
        Finset.univ.filter fun a ↦ (P a).vert ⟨0, by omega⟩ = u ⟨0, by omega⟩
      let bad1 : Finset (Fin 7) :=
        Finset.univ.filter fun a ↦ (P a).vert ⟨1, by omega⟩ = u ⟨1, by omega⟩
      have hbad0 : bad0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hne
        exact ((WellColoredPath.internallyDisjoint_iff (P a) (P b)).mp (hPdisj a b hne))
          ⟨0, by omega⟩ ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hbad1 : bad1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hne
        exact ((WellColoredPath.internallyDisjoint_iff (P a) (P b)).mp (hPdisj a b hne))
          ⟨1, by omega⟩ ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      let goodIdx : Finset (Fin 7) := Finset.univ \ (bad0 ∪ bad1)
      have hgood_card : 5 ≤ goodIdx.card := by
        have h1 : (bad0 ∪ bad1).card ≤ 2 := (Finset.card_union_le bad0 bad1).trans (by omega)
        have h2 : goodIdx.card = 7 - (bad0 ∪ bad1).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        omega
      let T : Finset V := goodIdx.image fun a ↦ (P a).vert ⟨1, by omega⟩
      refine ⟨T, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn (fun a _ b _ hab ↦ by
          by_contra hne
          exact ((WellColoredPath.internallyDisjoint_iff (P a) (P b)).mp (hPdisj a b hne))
            ⟨1, by omega⟩ hab)]
        exact hgood_card
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact (mem_coloredNeighbors_iff).mpr ⟨((P a).adj_end (by omega)).symm,
          col_eq_of_leftLayer_eq_some (by omega) (by omega) ((P a).color_vert ⟨1, by omega⟩)⟩
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hnot := (Finset.mem_sdiff.mp ha).2
        simp only [Finset.mem_union, bad0, bad1, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hnot
        exact ⟨P a, hnot.1, hnot.2, rfl⟩
    let Tfun : V → Finset V := fun s ↦
      if hs : s ∈ B then Classical.choose (hT_ex s hs) else ∅
    have hT_spec : ∀ s (hs : s ∈ B),
        5 ≤ (Tfun s).card ∧ Tfun s ⊆ coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩) ∧
        ∀ x ∈ Tfun s, ∃ p : WellColoredPath G (leftLayer k col) 2 s (u ⟨2, by omega⟩),
          p.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩ ∧
          p.vert ⟨1, by omega⟩ ≠ u ⟨1, by omega⟩ ∧ p.vert ⟨1, by omega⟩ = x := by
      intro s hs
      dsimp only [Tfun]
      simp only [hs, ↓reduceDIte]
      exact Classical.choose_spec (hT_ex s hs)
    have hT_disj : Set.PairwiseDisjoint (B : Set V) Tfun := by
      intro s₁ hs₁ s₂ hs₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨p₁, hp₁0, hp₁1, hp₁x⟩ := (hT_spec s₁ hs₁).2.2 x hx₁
      obtain ⟨p₂, hp₂0, _, hp₂x⟩ := (hT_spec s₂ hs₂).2.2 x hx₂
      exact hno_m1 hs₁ hs₂ hne p₁ p₂ hp₁0 hp₁1 hp₂0 (hp₁x.trans hp₂x.symm)
    have hnat : 5 * B.card ≤ (coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card := by
      calc 5 * B.card
          = ∑ _s ∈ B, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ B, (Tfun s).card := Finset.sum_le_sum fun s hs ↦ (hT_spec s hs).1
        _ = (B.biUnion Tfun).card := (Finset.card_biUnion hT_disj).symm
        _ ≤ (coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun s hs ↦ (hT_spec s hs).2.1)
    have hr : (5 : ℝ) * (B.card : ℝ) ≤
        ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  · have hle2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast (show B.card ≤ 2 by omega)
    have hnn : (0 : ℝ) ≤ ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) :=
      Nat.cast_nonneg _
    linarith

end GenericBounds

/-! ### Lemma 1 (`lem:de-Censor-Hillel-et-al`): Threshold algorithms for `k ∈ {2, 3, 4, 5}` -/

section SmallCycleLemma

variable {V : Type*} [Fintype V]

/-- Threshold multiplication factor `fSmall k i` for `k ∈ {2, 3, 4, 5}`:
* `k = 2`: `f(1) = 1`;
* `k = 3`: `f(1) = 15, f(2) = 1`;
* `k = 4`: `f(1) = 25, f(2) = 3, f(3) = 1`;
* `k = 5`: `f(1) = 35, f(2) = 6, f(3) = 4, f(4) = 1`. -/
def fSmall (k i : ℕ) : ℕ :=
  match k, i with
  | 2, 1 => 1
  | 3, 1 => 15
  | 3, 2 => 1
  | 4, 1 => 25
  | 4, 2 => 3
  | 4, 3 => 1
  | 5, 1 => 35
  | 5, 2 => 6
  | 5, 3 => 4
  | 5, 4 => 1
  | _, _ => 1

/-- Threshold schedule `TSmall k` for `C_{2k}` (`k ∈ {2, 3, 4, 5}`): `T(0) = 1` and
`T(i + 1) = fSmall k (i + 1) * T(i)`. -/
def TSmall (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => fSmall k (i + 1) * TSmall k i

lemma TSmall_zero (k : ℕ) : TSmall k 0 = 1 := by rfl
lemma TSmall_succ (k i : ℕ) : TSmall k (i + 1) = fSmall k (i + 1) * TSmall k i := by rfl

lemma fSmall_five_values :
    fSmall 5 1 = 35 ∧ fSmall 5 2 = 6 ∧ fSmall 5 3 = 4 ∧ fSmall 5 4 = 1 := by
  decide

/-- Left-half bad neighbor set at layer `i` for `C_{2k}` with factor schedule `f`. -/
noncomputable def badSetSmall (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (col : V → Option (Fin (2 * k))) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (f : ℕ → ℕ) (i : ℕ) (hi : i < 2 * k) : Finset V := by
  classical
  exact (G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦
    col s = none ∧ ¬ InCycle G (2 * k) s ∧
      f i < maxDisjointPaths G (leftLayer k col) i s (u ⟨i, hi⟩)

lemma mem_badSetSmall_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {col : V → Option (Fin (2 * k))} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    {f : ℕ → ℕ} {i : ℕ} {hi : i < 2 * k} {s : V} :
    s ∈ badSetSmall G k col u f i hi ↔
      G.Adj (u ⟨0, by omega⟩) s ∧ col s = none ∧ ¬ InCycle G (2 * k) s ∧
        f i < maxDisjointPaths G (leftLayer k col) i s (u ⟨i, hi⟩) := by
  classical
  simp [badSetSmall]

/-- Union of left-half bad neighbor sets `⋃_{i=1}^{k-1} B(i)` for `C_{2k}` with schedule `f`. -/
noncomputable def badUnionSmallLeft (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (col : V → Option (Fin (2 * k))) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (f : ℕ → ℕ) : Finset V := by
  classical
  exact (Finset.Ico 1 k).biUnion fun i ↦
    if h : i < 2 * k then badSetSmall G k col u f i h else ∅

lemma mem_badUnionSmallLeft_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {col : V → Option (Fin (2 * k))} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    {f : ℕ → ℕ} {s : V} :
    s ∈ badUnionSmallLeft G k col u f ↔
      ∃ (i : ℕ) (_ : 1 ≤ i) (hik : i < k), s ∈ badSetSmall G k col u f i (by omega) := by
  classical
  simp only [badUnionSmallLeft, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨hi1, hik⟩, hmem⟩
    have hi2k : i < 2 * k := by omega
    simp only [hi2k, ↓reduceDIte] at hmem
    exact ⟨i, hi1, hik, hmem⟩
  · rintro ⟨i, hi1, hik, hmem⟩
    have hi2k : i < 2 * k := by omega
    exact ⟨i, ⟨hi1, hik⟩, by simp only [hi2k, ↓reduceDIte]; exact hmem⟩

/-- Two-sided union of bad neighbors on both halves of the `2k`-cycle `u`. -/
noncomputable def badUnionSmallBoth (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) [NeZero (2 * k)]
    (col : V → Option (Fin (2 * k))) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (f : ℕ → ℕ) : Finset V := by
  classical
  exact badUnionSmallLeft G k col u f ∪
    badUnionSmallLeft G k (reflectColor (k := k) col) (reflectCycleK u) f

lemma mem_badUnionSmallBoth_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} [NeZero (2 * k)]
    {col : V → Option (Fin (2 * k))} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    {f : ℕ → ℕ} {s : V} :
    s ∈ badUnionSmallBoth G k col u f ↔
      s ∈ badUnionSmallLeft G k col u f ∨
      s ∈ badUnionSmallLeft G k (reflectColor (k := k) col) (reflectCycleK u) f := by
  classical
  simp [badUnionSmallBoth]

/-- Detection guarantee for any neighbor `s` of heavy `u_0` with `col s = none`,
`¬ InCycle G (2 * k) s`, and `s ∉ badUnionSmallBoth G k col u f`. -/
theorem colorBFSDetects_of_not_mem_badUnionSmallBoth [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) {thresh : ℝ}
    {col : V → Option (Fin (2 * k))} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    {f T : ℕ → ℕ} (hT0 : 1 ≤ T 0) (hTstep : ∀ i, 1 ≤ i → i < k → f i * T (i - 1) ≤ T i)
    (hcol : ∀ j : Fin (2 * k), col (u j) = some j)
    (hheavy0 : IsHeavy G thresh (u ⟨0, by omega⟩))
    {s : V} (hs : col s = none) (hadj : G.Adj (u ⟨0, by omega⟩) s)
    (hno : ¬ InCycle G (2 * k) s) (hnotbad : s ∉ badUnionSmallBoth G k col u f) :
    colorBFSDetects G k (heavyNeighbors G thresh s) col T := by
  have hu0W : u ⟨0, by omega⟩ ∈ heavyNeighbors G thresh s :=
    (mem_heavyNeighbors_iff).mpr ⟨hadj.symm, hheavy0⟩
  have hWs : heavyNeighbors G thresh s ⊆ G.neighborFinset s := fun x hx ↦
    (G.mem_neighborFinset s x).mpr ((mem_heavyNeighbors_iff).mp hx).1
  have hnotL : s ∉ badUnionSmallLeft G k col u f := fun h ↦
    hnotbad ((mem_badUnionSmallBoth_iff).mpr (Or.inl h))
  have hnotR : s ∉ badUnionSmallLeft G k (reflectColor (k := k) col) (reflectCycleK u) f :=
    fun h ↦ hnotbad ((mem_badUnionSmallBoth_iff).mpr (Or.inr h))
  have hsR : reflectColor (k := k) col s = none := by
    rw [reflectColor_apply, hs, reflectColorVal_none]
  have hnoL : ∀ (i : ℕ) (hi0 : 0 < i) (hik : i < k),
      (receivedIdsLayer G (heavyNeighbors G thresh s) (leftLayer k col) T i
        (u ⟨i, by omega⟩)).card ≤ T i := by
    intro i hi0 hik
    have hrho : maxDisjointPaths G (leftLayer k col) i s (u ⟨i, by omega⟩) ≤ f i := by
      by_contra hgt
      push Not at hgt
      exact hnotL ((mem_badUnionSmallLeft_iff).mpr
        ⟨i, by omega, hik, (mem_badSetSmall_iff).mpr ⟨hadj, hs, hno, hgt⟩⟩)
    calc (receivedIdsLayer G (heavyNeighbors G thresh s) (leftLayer k col) T i
            (u ⟨i, by omega⟩)).card
        ≤ maxDisjointPaths G (leftLayer k col) i s (u ⟨i, by omega⟩) * T (i - 1) :=
          card_receivedIdsLayer_le_maxDisjointPaths_mul hWs (leftLayer k col) T (by omega)
      _ ≤ f i * T (i - 1) := Nat.mul_le_mul_right _ hrho
      _ ≤ T i := hTstep i (by omega) hik
  have hnoR : ∀ (i : ℕ) (hi0 : 0 < i) (hik : i < k),
      (receivedIdsLayer G (heavyNeighbors G thresh s) (rightLayer k col) T i
        (u ⟨2 * k - i, by omega⟩)).card ≤ T i := by
    intro i hi0 hik
    have hu0_eq : reflectCycleK u ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
      rw [reflectCycleK_apply]; congr 1; ext; simp
    have hui_eq : reflectCycleK u ⟨i, by omega⟩ = u ⟨2 * k - i, by omega⟩ := by
      rw [reflectCycleK_apply]; congr 1; ext
      simp only [Fin.val_neg]
      have hne : i ≠ 0 := by omega
      simp [hne]
    have hrho : maxDisjointPaths G (rightLayer k col) i s (u ⟨2 * k - i, by omega⟩) ≤ f i := by
      by_contra hgt
      push Not at hgt
      apply hnotR
      rw [mem_badUnionSmallLeft_iff]
      refine ⟨i, by omega, hik, ?_⟩
      rw [mem_badSetSmall_iff, hu0_eq, hui_eq, leftLayer_reflectColor]
      exact ⟨hadj, hsR, hno, hgt⟩
    calc (receivedIdsLayer G (heavyNeighbors G thresh s) (rightLayer k col) T i
            (u ⟨2 * k - i, by omega⟩)).card
        ≤ maxDisjointPaths G (rightLayer k col) i s (u ⟨2 * k - i, by omega⟩) * T (i - 1) :=
          card_receivedIdsLayer_le_maxDisjointPaths_mul hWs (rightLayer k col) T (by omega)
      _ ≤ f i * T (i - 1) := Nat.mul_le_mul_right _ hrho
      _ ≤ T i := hTstep i (by omega) hik
  exact ⟨u ⟨k, by omega⟩, colorBFSRejectsAt_of_wellColored_cycle_no_abort hk hT0 u hu0W hcol
    hnoL hnoR⟩

/-- Colored-neighbor left-half bound for `k ∈ {2, 3, 4, 5}` with schedule `fSmall k`:
`|badUnionSmallLeft G k col u (fSmall k)| ≤ (1/4)|N_0(u_1)| + (1/5)|N_1(u_2)| + 3`. -/
theorem badUnionSmallLeft_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) {col : V → Option (Fin (2 * k))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    (hcol : ∀ j : Fin (2 * k), col (u j) = some j) :
    ((badUnionSmallLeft G k col u (fSmall k)).card : ℝ) ≤
      (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) +
      (1 / 5 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) + 3 := by
  classical
  have hlast_empty : badSetSmall G k col u (fSmall k) (k - 1) (by omega) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨_, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
    have hlen : 2 * (k - 1) + 2 = 2 * k := by omega
    have hle := maxDisjointPaths_le_one_of_not_inCycle (G := G) (layer := leftLayer k col)
      (i := k - 1) (by omega) (leftLayer_eq_none_of_col_none hcs)
      ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨k - 1, by omega⟩, hcol _, rfl⟩)
      (by rwa [hlen])
    have hf1 : 1 ≤ fSmall k (k - 1) := by
      interval_cases k <;> decide
    omega
  have hN0_nn : (0 : ℝ) ≤ ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) :=
    Nat.cast_nonneg _
  have hN1_nn : (0 : ℝ) ≤ ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) :=
    Nat.cast_nonneg _
  interval_cases k
  · have hemp : badUnionSmallLeft G 2 col u (fSmall 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
      have hi : i = 1 := by omega
      subst hi
      rw [hlast_empty] at hmem
      exact Finset.notMem_empty s hmem
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith
  · have hsub : badUnionSmallLeft G 3 col u (fSmall 3) ⊆
        badSetSmall G 3 col u (fSmall 3) 1 (by omega) := by
      intro s hs
      obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
      interval_cases i
      · exact hmem
      · rw [hlast_empty] at hmem; exact (Finset.notMem_empty s hmem).elim
    have h1 : 4 * (badSetSmall G 3 col u (fSmall 3) 1 (by omega)).card ≤
        (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card :=
      depth_one_bipartite_bound (k := 3) (m := 2) (by omega) (by omega) (hcol ⟨0, by omega⟩)
        fun s hs ↦ by
          obtain ⟨hadj, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
          exact ⟨hadj, hcs, hno, by simpa [fSmall] using hgt⟩
    have h1R : ((badUnionSmallLeft G 3 col u (fSmall 3)).card : ℝ) ≤
        (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by
      have hle : 4 * (badUnionSmallLeft G 3 col u (fSmall 3)).card ≤
          (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card :=
        (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub)).trans h1
      have hr : (4 : ℝ) * ((badUnionSmallLeft G 3 col u (fSmall 3)).card : ℝ) ≤
          ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by
        exact_mod_cast hle
      linarith
    linarith
  · have hsub : badUnionSmallLeft G 4 col u (fSmall 4) ⊆
        badSetSmall G 4 col u (fSmall 4) 1 (by omega) ∪
          badSetSmall G 4 col u (fSmall 4) 2 (by omega) := by
      intro s hs
      obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
      interval_cases i
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ hmem
      · rw [hlast_empty] at hmem; exact (Finset.notMem_empty s hmem).elim
    have h1 : 4 * (badSetSmall G 4 col u (fSmall 4) 1 (by omega)).card ≤
        (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card :=
      depth_one_bipartite_bound (k := 4) (m := 3) (by omega) (by omega) (hcol ⟨0, by omega⟩)
        fun s hs ↦ by
          obtain ⟨hadj, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
          exact ⟨hadj, hcs, hno, by simpa [fSmall] using hgt⟩
    have h2 : (badSetSmall G 4 col u (fSmall 4) 2 (by omega)).card ≤ 1 :=
      two_sources_bound_card_le_one (i := 2) (by omega)
        ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨0, by omega⟩, hcol _, rfl⟩)
        ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨2, by omega⟩, hcol _, rfl⟩)
        fun s hs ↦ by
          obtain ⟨hadj, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
          exact ⟨hadj, leftLayer_eq_none_of_col_none hcs, hno, by simpa [fSmall] using hgt⟩
    have hu_card : (badUnionSmallLeft G 4 col u (fSmall 4)).card ≤
        (badSetSmall G 4 col u (fSmall 4) 1 (by omega)).card +
        (badSetSmall G 4 col u (fSmall 4) 2 (by omega)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1R : (4 : ℝ) * ((badSetSmall G 4 col u (fSmall 4) 1 (by omega)).card : ℝ) ≤
        ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by exact_mod_cast h1
    have h2R : ((badSetSmall G 4 col u (fSmall 4) 2 (by omega)).card : ℝ) ≤ 1 := by
      exact_mod_cast h2
    have huR : ((badUnionSmallLeft G 4 col u (fSmall 4)).card : ℝ) ≤
        ((badSetSmall G 4 col u (fSmall 4) 1 (by omega)).card : ℝ) +
        ((badSetSmall G 4 col u (fSmall 4) 2 (by omega)).card : ℝ) := by exact_mod_cast hu_card
    linarith
  · have hsub : badUnionSmallLeft G 5 col u (fSmall 5) ⊆
        badSetSmall G 5 col u (fSmall 5) 1 (by omega) ∪
          badSetSmall G 5 col u (fSmall 5) 2 (by omega) ∪
          badSetSmall G 5 col u (fSmall 5) 3 (by omega) := by
      intro s hs
      obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
      interval_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
      · exact Finset.mem_union_right _ hmem
      · rw [hlast_empty] at hmem; exact (Finset.notMem_empty s hmem).elim
    have h1 : 4 * (badSetSmall G 5 col u (fSmall 5) 1 (by omega)).card ≤
        (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card :=
      depth_one_bipartite_bound (k := 5) (m := 4) (by omega) (by omega) (hcol ⟨0, by omega⟩)
        fun s hs ↦ by
          obtain ⟨hadj, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
          exact ⟨hadj, hcs, hno, by simpa [fSmall] using hgt⟩
    have h2 := depth_two_c10_bound (k := 5) (by omega) (hcol ⟨0, by omega⟩)
      (hcol ⟨1, by omega⟩) (hcol ⟨2, by omega⟩)
      (B := badSetSmall G 5 col u (fSmall 5) 2 (by omega)) fun s hs ↦ by
        obtain ⟨hadj, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
        exact ⟨hadj, hcs, hno, by simpa [fSmall] using hgt⟩
    have h3 : (badSetSmall G 5 col u (fSmall 5) 3 (by omega)).card ≤ 1 :=
      two_sources_bound_card_le_one (i := 3) (by omega)
        ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨0, by omega⟩, hcol _, rfl⟩)
        ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨3, by omega⟩, hcol _, rfl⟩)
        fun s hs ↦ by
          obtain ⟨hadj, hcs, hno, hgt⟩ := (mem_badSetSmall_iff).mp hs
          exact ⟨hadj, leftLayer_eq_none_of_col_none hcs, hno, by simpa [fSmall] using hgt⟩
    have hu_card : (badUnionSmallLeft G 5 col u (fSmall 5)).card ≤
        (badSetSmall G 5 col u (fSmall 5) 1 (by omega)).card +
        (badSetSmall G 5 col u (fSmall 5) 2 (by omega)).card +
        (badSetSmall G 5 col u (fSmall 5) 3 (by omega)).card := by
      have hA := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hB := Finset.card_union_le (badSetSmall G 5 col u (fSmall 5) 1 (by omega))
        (badSetSmall G 5 col u (fSmall 5) 2 (by omega))
      omega
    have h1R : (4 : ℝ) * ((badSetSmall G 5 col u (fSmall 5) 1 (by omega)).card : ℝ) ≤
        ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by exact_mod_cast h1
    have h3R : ((badSetSmall G 5 col u (fSmall 5) 3 (by omega)).card : ℝ) ≤ 1 := by
      exact_mod_cast h3
    have huR : ((badUnionSmallLeft G 5 col u (fSmall 5)).card : ℝ) ≤
        ((badSetSmall G 5 col u (fSmall 5) 1 (by omega)).card : ℝ) +
        ((badSetSmall G 5 col u (fSmall 5) 2 (by omega)).card : ℝ) +
        ((badSetSmall G 5 col u (fSmall 5) 3 (by omega)).card : ℝ) := by exact_mod_cast hu_card
    linarith

/-- Conditional expectation bound for `k ∈ {2, 3, 4, 5}`: on average over all `(2k + 1)`-colorings
well-coloring `u`, at least `deg(u_0) / (10 * (2k + 1)) - 8` neighbors `s` of `u_0` receive color
`-1` and avoid `badUnionSmallBoth G k col u (fSmall k)`. -/
theorem sum_goodNeighborsSmall_ge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G}
    (hmaxdeg : ∀ j : Fin (2 * k), G.degree (u j) ≤ G.degree (u ⟨0, by omega⟩)) :
    ((goodColoringsFinset u).card : ℝ) *
        ((G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) - 8) ≤
      ∑ col ∈ goodColoringsFinset u,
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnionSmallBoth G k col u (fSmall k)).card : ℝ) := by
  classical
  have hnone := sum_goodColorings_none_neighbors_ge (k := k) (by omega) u
  have hsub_card : ∀ col ∈ goodColoringsFinset u,
      (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) -
        ((badUnionSmallBoth G k col u (fSmall k)).card : ℝ) ≤
      ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
        badUnionSmallBoth G k col u (fSmall k)).card : ℝ) := by
    intro col _
    have hnat : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card ≤
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnionSmallBoth G k col u (fSmall k)).card +
        (badUnionSmallBoth G k col u (fSmall k)).card := by
      have h1 : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) ⊆
          (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
            badUnionSmallBoth G k col u (fSmall k)) ∪
            badUnionSmallBoth G k col u (fSmall k) := fun x hx ↦ by
        by_cases h : x ∈ badUnionSmallBoth G k col u (fSmall k)
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hr : (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) ≤
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnionSmallBoth G k col u (fSmall k)).card : ℝ) +
        ((badUnionSmallBoth G k col u (fSmall k)).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hbound_c : ∀ (c j : Fin (2 * k)),
      ∑ col ∈ goodColoringsFinset u, ((coloredNeighbors G col c (u j)).card : ℝ) ≤
        ((goodColoringsFinset u).card : ℝ) *
          (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * k + 1 : ℝ)) := by
    intro c j
    have h1 := sum_goodColorings_coloredNeighbors_le u c (u j)
    have hdeg : (G.degree (u j) : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by
      exact_mod_cast hmaxdeg j
    have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
    have hdiv : (G.degree (u j) : ℝ) / (2 * k + 1 : ℝ) ≤
        (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * k + 1 : ℝ) :=
      div_le_div_of_nonneg_right hdeg (le_of_lt hpos)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hgc_nn)
  have hbad_pt : ∀ col ∈ goodColoringsFinset u,
      ((badUnionSmallBoth G k col u (fSmall k)).card : ℝ) ≤
        (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) +
        (1 / 5 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) +
        (1 / 4 : ℝ) * ((coloredNeighbors G col (-⟨0, by omega⟩) (u (-⟨1, by omega⟩))).card : ℝ) +
        (1 / 5 : ℝ) * ((coloredNeighbors G col (-⟨1, by omega⟩) (u (-⟨2, by omega⟩))).card : ℝ) +
        6 := by
    intro col hcol
    have hwc : ∀ j : Fin (2 * k), col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
    have hL := badUnionSmallLeft_card_le hk2 hk5 hwc
    have hR := badUnionSmallLeft_card_le hk2 hk5 (reflectCycleK_wellColored hwc)
    simp only [reflectCycleK_apply, coloredNeighbors_reflectColor] at hR
    have hunion : ((badUnionSmallBoth G k col u (fSmall k)).card : ℝ) ≤
        ((badUnionSmallLeft G k col u (fSmall k)).card : ℝ) +
        ((badUnionSmallLeft G k (reflectColor (k := k) col) (reflectCycleK u)
          (fSmall k)).card : ℝ) := by
      have hsub : badUnionSmallBoth G k col u (fSmall k) ⊆
          badUnionSmallLeft G k col u (fSmall k) ∪
            badUnionSmallLeft G k (reflectColor (k := k) col) (reflectCycleK u) (fSmall k) :=
        fun x hx ↦ Finset.mem_union.mpr ((mem_badUnionSmallBoth_iff).mp hx)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  have hbad_sum :
      ∑ col ∈ goodColoringsFinset u, ((badUnionSmallBoth G k col u (fSmall k)).card : ℝ) ≤
      ((goodColoringsFinset u).card : ℝ) *
        ((9 / 10 : ℝ) * (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * k + 1 : ℝ)) + 6) := by
    have hstep := Finset.sum_le_sum hbad_pt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hstep
    have hc1 := hbound_c ⟨0, by omega⟩ ⟨1, by omega⟩
    have hc2 := hbound_c ⟨1, by omega⟩ ⟨2, by omega⟩
    have hc3 := hbound_c (-⟨0, by omega⟩) (-⟨1, by omega⟩)
    have hc4 := hbound_c (-⟨1, by omega⟩) (-⟨2, by omega⟩)
    linarith
  have hsum_diff :
      (∑ col ∈ goodColoringsFinset u,
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ)) -
      (∑ col ∈ goodColoringsFinset u, ((badUnionSmallBoth G k col u (fSmall k)).card : ℝ)) ≤
      ∑ col ∈ goodColoringsFinset u,
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnionSmallBoth G k col u (fSmall k)).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hsub_card
  have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
  have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hfrac : (2 * (k : ℝ)) / (2 * k + 1 : ℝ) ≤ 1 := by
    rw [div_le_one h2k1_pos]; linarith
  have hkey : ((G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) - 8) ≤
      ((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * k : ℝ)) / (2 * k + 1 : ℝ) -
        ((9 / 10 : ℝ) * (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * k + 1 : ℝ)) + 6) := by
    have hsplit : ((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * k : ℝ)) / (2 * k + 1 : ℝ) =
        (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * k + 1 : ℝ) - (2 * k : ℝ) / (2 * k + 1 : ℝ) :=
      sub_div _ _ _
    have h10 : (G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) =
        (1 / 10 : ℝ) * ((G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * k + 1 : ℝ)) := by
      field_simp
    rw [hsplit, h10]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkey hgc_nn
  linarith

/-- Degree threshold `2000 * n^(1/k)` for `C_{2k}` (`k ∈ {2, 3, 4, 5}`) and `{C_{10}, C_{12}}`
(`k = 6`). -/
noncomputable def threshSmall (k n : ℕ) : ℝ :=
  2000 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))

lemma threshSmall_eq (k n : ℕ) :
    threshSmall k n = 2000 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

/-- Repetition count for the heavy `2k`-cycle threshold-search phase (`k ∈ {2, 3, 4, 5}`). -/
noncomputable def heavyC2kReps (k n : ℕ) : ℕ :=
  Nat.ceil (2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) *
    (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)))

lemma heavyC2kReps_eq (k n : ℕ) :
    heavyC2kReps k n = Nat.ceil (2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) *
      (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ))) := by rfl

/-- Heavy `2k`-cycle threshold-search phase for `k ∈ {2, 3, 4, 5}` using `TSmall k`. -/
noncomputable def heavyC2kPhase [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) [NeZero (2 * k)] : PMF (V → Bool) := by
  classical
  exact repeatLocalAlg (heavyC2kReps k (Fintype.card V))
    (heavySearchTrial G k (threshSmall k (Fintype.card V)) (TSmall k)
      fun s ↦ singleSourceTrial G k s)

/-- Complete threshold-based CONGEST algorithm for `C_{2k}`-freeness (`k ∈ {2, 3, 4, 5}`). -/
noncomputable def algoC2k [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) [NeZero (2 * k)] : PMF (V → Bool) :=
  seqLocalAlg (lightCyclePhase G k (threshSmall k (Fintype.card V))) (heavyC2kPhase G k)

/-- Concrete CONGEST round count of `algoC2k` backed by `layeredBFSProtocol`. -/
noncomputable def algoC2kRounds (k n : ℕ) : ℕ :=
  lightCyclePhaseRounds k n (threshSmall k n) +
  heavyC2kReps k n * (2 * k + 2 * roundStart (TSmall k) k)

lemma heavyC2kPhase_allAccept [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk2 : 2 ≤ k) (hfree : CycleFree G (2 * k)) :
    ((heavyC2kPhase G k).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  classical
  refine repeatLocalAlg_allAccept_eq_one ?_
  exact heavySearchTrial_allAccept hk2 hfree fun s ↦ singleSourceTrial_allAccept hk2 s hfree

lemma heavyC2kPhase_detects [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (hheavy : IsHeavyCycle G (threshSmall k (Fintype.card V)) f) :
    (2 : ℝ) / 3 ≤ ((heavyC2kPhase G k).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  obtain ⟨u, hu0_heavy, hmaxdeg⟩ := exists_maxDeg_cycle_copy (by omega) f hheavy
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hdeg_gt : threshSmall k n < (G.degree (u ⟨0, by omega⟩) : ℝ) := (isHeavy_iff).mp hu0_heavy
  let GoodS : (V → Option (Fin (2 * k))) → Finset V := fun col ↦
    ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
      badUnionSmallBoth G k col u (fSmall k)
  have hmean : ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * ((goodColoringsFinset u).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ) := by
    have hsum := sum_goodNeighborsSmall_ge hk2 hk5 hmaxdeg
    have h2k1_le : (10 * (2 * k + 1 : ℝ)) ≤ 110 := by
      have : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
      linarith
    have h2k1_pos : (0 : ℝ) < 10 * (2 * k + 1 : ℝ) := by positivity
    have hdiv_ge : (G.degree (u ⟨0, by omega⟩) : ℝ) / 110 ≤
        (G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2k1_pos h2k1_le
    have hmu : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
        (G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) - 8 := by
      unfold threshSmall at hdeg_gt
      linarith
    have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hmu hgc_nn).trans (by rw [mul_comm]; exact hsum)
  have hp_le1 : ((2 * k : ℝ)⁻¹) ^ (2 * k) ≤ 1 := by
    have hinv : (2 * k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith)
    exact pow_le_one₀ (by positivity) hinv
  have htrial := heavySearchTrial_detects_ge (G := G) (k := k) (thresh := threshSmall k n)
    (T := TSmall k) (extraDetect := fun s ↦ singleSourceTrial G k s) u GoodS
    (by positivity) hp_le1
    (fun col hcol s hs ↦ by
      have hwc : ∀ j : Fin (2 * k), col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
      obtain ⟨hsf, hnotbad⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨hadjN, hnone⟩ := Finset.mem_filter.mp hsf
      have hadj : G.Adj (u ⟨0, by omega⟩) s := (G.mem_neighborFinset _ _).mp hadjN
      refine ⟨hnone, ?_⟩
      by_cases hcyc : InCycle G (2 * k) s
      · exact Or.inl (singleSourceTrial_detects hk2 hcyc)
      · exact Or.inr (colorBFSDetects_of_not_mem_badUnionSmallBoth hk2
          (by rw [TSmall_zero]) (fun i hi _ ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp [TSmall_succ])
          hwc hu0_heavy hnone hadj hcyc hnotbad))
    hmean
  refine repeatLocalAlg_someReject_ge_two_thirds htrial ?_
  have hid := (rpow_sub_inv_identities hn1 hk2).2
  have hceil : 2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) *
      (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) ≤ (heavyC2kReps k n : ℝ) := Nat.le_ceil _
  have hq_nn : 0 ≤ ((2 * k : ℝ)⁻¹) ^ (2 * k) * ((2 * k + 1 : ℝ)⁻¹) ^ (2 * k) *
      ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (n : ℝ)) := by positivity
  have hmul_eq : (((2 * k : ℝ)⁻¹) ^ (2 * k) * ((2 * k + 1 : ℝ)⁻¹) ^ (2 * k) *
      ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (n : ℝ))) *
      (2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) *
        (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ))) = 2 := by
    rw [← hid, inv_pow, inv_pow]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by linarith
    have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by linarith
    field_simp
  calc (2 : ℝ) = (((2 * k : ℝ)⁻¹) ^ (2 * k) * ((2 * k + 1 : ℝ)⁻¹) ^ (2 * k) *
          ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (n : ℝ))) *
          (2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) *
            (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ))) := hmul_eq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hceil hq_nn

/-- Correctness of `algoC2k` on any finite nonempty graph `G` for `k ∈ {2, 3, 4, 5}`. -/
theorem algoC2k_correct [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} [NeZero (2 * k)] (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    (CycleFamilyFree G ({2 * k} : Set ℕ) →
      ((algoC2k G k).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
    ((∃ m ∈ ({2 * k} : Set ℕ), HasCycle G m) →
      (2 : ℝ) / 3 ≤ ((algoC2k G k).toOuterMeasure {out | ∃ v, out v = false}).toReal) := by
  constructor
  · intro hfree
    have hfree2k : CycleFree G (2 * k) := (cycleFamilyFree_iff G _).mp hfree (2 * k) rfl
    exact seqLocalAlg_allAccept_eq_one
      (lightCyclePhase_allAccept hk2 hfree2k)
      (heavyC2kPhase_allAccept hk2 hfree2k)
  · rintro ⟨m, hm, hcyc⟩
    have hm' : m = 2 * k := Set.mem_singleton_iff.mp hm
    subst hm'
    obtain ⟨f⟩ := (hasCycle_iff G (2 * k)).mp hcyc
    by_cases hlight : IsLightCycle G (threshSmall k (Fintype.card V)) f
    · exact (lightCyclePhase_detects_light hk2 f hlight).trans
        (seqLocalAlg_someReject_ge_left _ _)
    · have hheavy : IsHeavyCycle G (threshSmall k (Fintype.card V)) f := by
        rw [isLightCycle_iff] at hlight
        push Not at hlight
        obtain ⟨i, hi⟩ := hlight
        rw [isLight_iff, not_le] at hi
        exact (isHeavyCycle_iff).mpr ⟨i, (isHeavy_iff).mpr hi⟩
      exact (heavyC2kPhase_detects hk2 hk5 f hheavy).trans
        (seqLocalAlg_someReject_ge_right _ _)

omit [Fintype V] in
/-- Round complexity of `algoC2k`: `O(n^{1 - 1/k})` CONGEST rounds for all `k ∈ {2, 3, 4, 5}`. -/
theorem algoC2kRounds_le {k : ℕ} (hk2 : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoC2kRounds k n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by
  let C1 : ℝ := 8 * (2 * k : ℝ) ^ (2 * k) * (2000 : ℝ) ^ (k - 1)
  let C2 : ℝ := (2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) + 1) *
    ((2 * k + 2 * roundStart (TSmall k) k : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨C1 + C2, by positivity, fun n hn ↦ ?_⟩
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hr_sub : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    refine Real.one_le_rpow (by exact_mod_cast hn) ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (le_of_lt hk_pos)
    linarith
  have hmax_le : ((max 2 (Nat.floor (max 0 (threshSmall k n))) : ℕ) : ℝ) ≤ threshSmall k n := by
    have ht_ge2 : (2 : ℝ) ≤ threshSmall k n := by unfold threshSmall; linarith
    have hfl : (Nat.floor (max 0 (threshSmall k n)) : ℝ) ≤ threshSmall k n := by
      have h0 : 0 ≤ threshSmall k n := by linarith
      rw [max_eq_right h0]
      exact Nat.floor_le h0
    rw [Nat.cast_max]
    exact max_le (by norm_num; exact ht_ge2) hfl
  have hid := (rpow_sub_inv_identities hn hk2).1
  have hL : (lightCyclePhaseRounds k n (threshSmall k n) : ℝ) ≤
      C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    have hnat := lightCyclePhaseRounds_le (k := k) (n := n) (by omega) (threshSmall k n)
    have hR : (lightCyclePhaseRounds k n (threshSmall k n) : ℝ) ≤
        8 * (2 * k : ℝ) ^ (2 * k) *
          ((max 2 (Nat.floor (max 0 (threshSmall k n))) : ℕ) : ℝ) ^ (k - 1) := by
      exact_mod_cast hnat
    have hpow : ((max 2 (Nat.floor (max 0 (threshSmall k n))) : ℕ) : ℝ) ^ (k - 1) ≤
        (2000 : ℝ) ^ (k - 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by
      calc ((max 2 (Nat.floor (max 0 (threshSmall k n))) : ℕ) : ℝ) ^ (k - 1)
          ≤ (threshSmall k n) ^ (k - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le (k - 1)
        _ = (2000 : ℝ) ^ (k - 1) * ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) := by
            unfold threshSmall; rw [mul_pow]
        _ = (2000 : ℝ) ^ (k - 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by rw [hid]
    calc (lightCyclePhaseRounds k n (threshSmall k n) : ℝ)
        ≤ 8 * (2 * k : ℝ) ^ (2 * k) *
            ((2000 : ℝ) ^ (k - 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ))) :=
          hR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by dsimp only [C1]; ring
  have hH : ((heavyC2kReps k n * (2 * k + 2 * roundStart (TSmall k) k) : ℕ) : ℝ) ≤
      C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    have hceil : (heavyC2kReps k n : ℝ) ≤
        2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hceil' : (heavyC2kReps k n : ℝ) ≤
        (2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) + 1) *
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by nlinarith
    rw [Nat.cast_mul]
    calc (heavyC2kReps k n : ℝ) * ((2 * k + 2 * roundStart (TSmall k) k : ℕ) : ℝ)
        ≤ ((2 * ((2 * k : ℝ) ^ (2 * k) * (2 * k + 1 : ℝ) ^ (2 * k)) + 1) *
            (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ))) *
            ((2 * k + 2 * roundStart (TSmall k) k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hceil' (Nat.cast_nonneg _)
      _ = C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ)) := by dsimp only [C2]; ring
  unfold algoC2kRounds
  rw [Nat.cast_add]
  linarith

/-- Neighbors of `u0` that either belong to a `2k`-cycle or cause `color-BFS(k, heavyNeighbors s)`
with threshold schedule `T` to detect a `2k`-cycle under coloring `col`. -/
noncomputable def detectingSmallNeighbors {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) (thresh : ℝ)
    (col : W → Option (Fin (2 * k))) (T : ℕ → ℕ) (u0 : W) : Finset W := by
  classical
  exact (G.neighborFinset u0).filter fun s ↦
    InCycle G (2 * k) s ∨ colorBFSDetects G k (heavyNeighbors G thresh s) col T

lemma mem_detectingSmallNeighbors_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {k : ℕ} {thresh : ℝ}
    {col : W → Option (Fin (2 * k))} {T : ℕ → ℕ} {u0 s : W} :
    s ∈ detectingSmallNeighbors G k thresh col T u0 ↔
      G.Adj u0 s ∧
      (InCycle G (2 * k) s ∨ colorBFSDetects G k (heavyNeighbors G thresh s) col T) := by
  classical
  simp [detectingSmallNeighbors]

omit [Fintype V] in
/-- **Lemma 1** (`lem:de-Censor-Hillel-et-al`, Section 2.2 of `arXiv:2304.02360`):
For every `k ∈ {2, 3, 4, 5}`, there exist constant thresholds `TSmall k` and a positive fraction
`α_k > 0` such that:
1. for every well-colored heavy `2k`-cycle `u` with `u_0` of maximum degree in `u` and
   `deg(u_0) ≥ 160 * (2k + 1)`, averaged over uniform `(2k + 1)`-colorings well-coloring `u`, at
   least an `α_k`-fraction of neighbors `s` of `u_0` receive color `-1` and either lie in a
   `2k`-cycle or detect `u` under `color-BFS(k, heavyNeighbors s)` with thresholds `TSmall k`;
2. the resulting threshold-based algorithm `algoC2k` decides `C_{2k}`-freeness in
   `O(n^{1 - 1/k})` CONGEST rounds. -/
theorem lemma_censor_hillel_et_al {k : ℕ} [NeZero (2 * k)] (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    (∃ α : ℝ, 0 < α ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
        (thresh : ℝ) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G),
        IsHeavy G thresh (u ⟨0, by omega⟩) →
        (∀ j : Fin (2 * k), G.degree (u j) ≤ G.degree (u ⟨0, by omega⟩)) →
        160 * (2 * k + 1) ≤ G.degree (u ⟨0, by omega⟩) →
        ((goodColoringsFinset u).card : ℝ) * (α * (G.degree (u ⟨0, by omega⟩) : ℝ)) ≤
          ∑ col ∈ goodColoringsFinset u,
            ((detectingSmallNeighbors G k thresh col (TSmall k) (u ⟨0, by omega⟩)).card : ℝ)) ∧
    DecidesCycleFamily ({2 * k} : Set ℕ) (fun {_} _ _ _ G _ ↦ algoC2k G k) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoC2kRounds k n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ))) := by
  refine ⟨⟨1 / (20 * (2 * k + 1 : ℝ)), by positivity, ?_⟩,
    (decidesCycleFamily_iff _ _).mpr fun {_} _ _ _ G _ ↦ algoC2k_correct G hk2 hk5,
    algoC2kRounds_le hk2⟩
  intro W _ _ G _ thresh u hu0_heavy hmaxdeg hdeg_large
  classical
  have hsum := sum_goodNeighborsSmall_ge hk2 hk5 hmaxdeg
  have hsub_sum :
      ∑ col ∈ goodColoringsFinset u,
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnionSmallBoth G k col u (fSmall k)).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u,
        ((detectingSmallNeighbors G k thresh col (TSmall k) (u ⟨0, by omega⟩)).card : ℝ) := by
    refine Finset.sum_le_sum fun col hcol ↦ ?_
    have hwc : ∀ j : Fin (2 * k), col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
    have hcard_le :
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnionSmallBoth G k col u (fSmall k)).card ≤
        (detectingSmallNeighbors G k thresh col (TSmall k) (u ⟨0, by omega⟩)).card := by
      refine Finset.card_le_card fun s hs ↦ ?_
      obtain ⟨hsf, hnotbad⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨hadjN, hnone⟩ := Finset.mem_filter.mp hsf
      refine (mem_detectingSmallNeighbors_iff).mpr ⟨(G.mem_neighborFinset _ _).mp hadjN, ?_⟩
      by_cases hcyc : InCycle G (2 * k) s
      · exact Or.inl hcyc
      · exact Or.inr (colorBFSDetects_of_not_mem_badUnionSmallBoth hk2
          (by rw [TSmall_zero]) (fun i hi _ ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp [TSmall_succ])
          hwc hu0_heavy hnone ((G.mem_neighborFinset _ _).mp hadjN) hcyc hnotbad)
    exact_mod_cast hcard_le
  have hdegR : (160 * (2 * k + 1 : ℝ)) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by
    exact_mod_cast hdeg_large
  have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have h8 : (8 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) / (20 * (2 * k + 1 : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * (2 * k + 1 : ℝ))]
    linarith
  have hgap : (1 / (20 * (2 * k + 1 : ℝ))) * (G.degree (u ⟨0, by omega⟩) : ℝ) ≤
      (G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) - 8 := by
    have heq : (G.degree (u ⟨0, by omega⟩) : ℝ) / (10 * (2 * k + 1 : ℝ)) =
        (G.degree (u ⟨0, by omega⟩) : ℝ) / (20 * (2 * k + 1 : ℝ)) +
        (1 / (20 * (2 * k + 1 : ℝ))) * (G.degree (u ⟨0, by omega⟩) : ℝ) := by
      field_simp; ring
    linarith
  have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left hgap hgc_nn).trans (hsum.trans hsub_sum)

end SmallCycleLemma

end

end Papers.arxiv_2304_02360
