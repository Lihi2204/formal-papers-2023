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

public import Papers.arxiv_2304_02360.C12C14
public import Papers.arxiv_2304_02360.ThresholdAlgo
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting `{C_{12}, C_{14}}`-Freeness in `O(n^{1 - 1/7})` CONGEST Rounds (Theorem 2)

This module completes Section 4 (specifically Section 4.5 and Theorem 2, `theo:small-families`) of
Fraigniaud, Luce, and Todinca (`arXiv:2304.02360`), proving that `{C_{12}, C_{14}}`-freeness can
be decided with one-sided error `≤ 1/3` in `O(n^{1 - 1/7})` rounds of the CONGEST model.

## Main definitions

* `Papers.arxiv_2304_02360.thresh1214`: degree threshold `13000 * n^(1/7)`.
* `Papers.arxiv_2304_02360.heavyC14Phase` and `Papers.arxiv_2304_02360.heavyC12Phase`:
  thresholded `color-BFS` search phases for heavy `14`-cycles (using `T1214`) and heavy
  `12`-cycles assuming `C_{14}`-freeness (using constant threshold `1`, Section 4.5).
* `Papers.arxiv_2304_02360.algoC12C14` and `Papers.arxiv_2304_02360.algoC12C14Rounds`:
  complete four-phase CONGEST algorithm and its concrete round count backed by
  `layeredBFSProtocol`.

## Main results

* `Papers.arxiv_2304_02360.colorBFSDetects_of_goodNeighbor14`: non-bad neighbors of `u_0`
  detect a well-colored heavy `14`-cycle under `T1214`.
* `Papers.arxiv_2304_02360.colorBFSDetects_c12_of_c14_free`: Section 4.5 deterministic
  detection of a well-colored heavy `12`-cycle under threshold `1` assuming `CycleFree G 14`.
* `Papers.arxiv_2304_02360.theo_small_families_12_14`: **Theorem 2** (`theo:small-families`,
  `{C_{12}, C_{14}}` part) — `algoC12C14` decides `{12, 14}`-freeness in `O(n^{1 - 1/7})` CONGEST
  rounds.
-/

namespace Papers.arxiv_2304_02360

public section

/-! ### Heavy `14`-cycle detection and conditional expectation -/

section HeavyC14

variable {V : Type*} [Fintype V]

/-- Color-neighborhood reflection identity: neighbors of color `c` under `reflectColor col` are
precisely neighbors of color `-c` under `col`. -/
lemma coloredNeighbors_reflectColor {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (col : V → Option (Fin (2 * k))) (c : Fin (2 * k)) (w : V) :
    coloredNeighbors G (reflectColor (k := k) col) c w = coloredNeighbors G col (-c) w := by
  ext x
  simp only [mem_coloredNeighbors_iff, reflectColor_apply]
  constructor
  · rintro ⟨hadj, hrc⟩
    refine ⟨hadj, ?_⟩
    have hinv := congrArg (reflectColorVal (k := k)) hrc
    rw [reflectColorVal_involutive k] at hinv
    have hneg : reflectColorVal (k := k) (some c) = some (-c) := by
      have h := reflectColorVal_some_neg (k := k) (-c)
      rwa [neg_neg] at h
    exact hinv.trans hneg
  · rintro ⟨hadj, hxc⟩
    exact ⟨hadj, by rw [hxc]; exact reflectColorVal_some_neg (k := k) c⟩

/-- If `s` is a neighbor of `u_0` with `col s = none`, `u_0` is heavy, `s` lies in neither a
`12`-cycle nor a `14`-cycle, and `s ∉ badUnion14Both G col u`, then `color-BFS(7, heavyNeighbors s)`
with threshold schedule `T1214` detects the well-colored `14`-cycle `u`. -/
theorem colorBFSDetects_of_goodNeighbor14 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {thresh : ℝ} {col : V → Option (Fin 14)}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hheavy0 : IsHeavy G thresh (u ⟨0, by omega⟩))
    {s : V} (hs : col s = none) (hadj : G.Adj (u ⟨0, by omega⟩) s)
    (hno12 : ¬ InCycle G 12 s) (hno14 : ¬ InCycle G 14 s)
    (hnotbad : s ∉ badUnion14Both G col u) :
    colorBFSDetects G 7 (heavyNeighbors G thresh s) col T1214 := by
  have hu0W : u ⟨0, by omega⟩ ∈ heavyNeighbors G thresh s :=
    (mem_heavyNeighbors_iff).mpr ⟨hadj.symm, hheavy0⟩
  have hWs : heavyNeighbors G thresh s ⊆ G.neighborFinset s := fun x hx ↦
    (G.mem_neighborFinset s x).mpr ((mem_heavyNeighbors_iff).mp hx).1
  have hnotL : s ∉ badUnion14Left G col u := fun h ↦
    hnotbad ((mem_badUnion14Both_iff).mpr (Or.inl h))
  have hnotR : s ∉ badUnion14Left G (reflectColor (k := 7) col) (reflectCycle14 u) := fun h ↦
    hnotbad ((mem_badUnion14Both_iff).mpr (Or.inr h))
  have hsR : reflectColor (k := 7) col s = none := by
    rw [reflectColor_apply, hs, reflectColorVal_none]
  have hnoL : ∀ (i : ℕ) (hi0 : 0 < i) (hi7 : i < 7),
      (receivedIdsLayer G (heavyNeighbors G thresh s) (leftLayer 7 col) T1214 i
        (u ⟨i, by omega⟩)).card ≤ T1214 i := by
    intro i hi0 hi7
    have hnot_i : s ∉ badSet14 G col u f1214 i (by omega) := by
      intro hmem
      apply hnotL
      rw [mem_badUnion14Left_iff]
      interval_cases i
      · exact Or.inl hmem
      · exact Or.inr (Or.inl hmem)
      · exact Or.inr (Or.inr (Or.inl hmem))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem))))
    have hrho : maxDisjointPaths G (leftLayer 7 col) i s (u ⟨i, by omega⟩) ≤ f1214 i := by
      by_contra hgt
      push Not at hgt
      exact hnot_i ((mem_badSet14_iff).mpr ⟨hadj, hs, hno12, hno14, hgt⟩)
    calc (receivedIdsLayer G (heavyNeighbors G thresh s) (leftLayer 7 col) T1214 i
            (u ⟨i, by omega⟩)).card
        ≤ maxDisjointPaths G (leftLayer 7 col) i s (u ⟨i, by omega⟩) * T1214 (i - 1) :=
          card_receivedIdsLayer_le_maxDisjointPaths_mul hWs (leftLayer 7 col) T1214 (by omega)
      _ ≤ f1214 i * T1214 (i - 1) := Nat.mul_le_mul_right _ hrho
      _ = T1214 i := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          simp [T1214_succ]
  have hnoR : ∀ (i : ℕ) (hi0 : 0 < i) (hi7 : i < 7),
      (receivedIdsLayer G (heavyNeighbors G thresh s) (rightLayer 7 col) T1214 i
        (u ⟨2 * 7 - i, by omega⟩)).card ≤ T1214 i := by
    intro i hi0 hi7
    have hnot_i : s ∉ badSet14 G (reflectColor (k := 7) col) (reflectCycle14 u) f1214 i
        (by omega) := by
      intro hmem
      apply hnotR
      rw [mem_badUnion14Left_iff]
      interval_cases i
      · exact Or.inl hmem
      · exact Or.inr (Or.inl hmem)
      · exact Or.inr (Or.inr (Or.inl hmem))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem))))
    have hu0_eq : reflectCycle14 u ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
      rw [reflectCycle14_apply]; congr 1; ext; simp
    have hui_eq : reflectCycle14 u ⟨i, by omega⟩ = u ⟨2 * 7 - i, by omega⟩ := by
      rw [reflectCycle14_apply]
      congr 1
      ext
      simp only [Fin.val_neg]
      have hne : i ≠ 0 := by omega
      simp [hne]
    have hrho : maxDisjointPaths G (rightLayer 7 col) i s (u ⟨2 * 7 - i, by omega⟩) ≤
        f1214 i := by
      by_contra hgt
      push Not at hgt
      apply hnot_i
      rw [mem_badSet14_iff, hu0_eq, hui_eq, leftLayer_reflectColor]
      exact ⟨hadj, hsR, hno12, hno14, hgt⟩
    calc (receivedIdsLayer G (heavyNeighbors G thresh s) (rightLayer 7 col) T1214 i
            (u ⟨2 * 7 - i, by omega⟩)).card
        ≤ maxDisjointPaths G (rightLayer 7 col) i s (u ⟨2 * 7 - i, by omega⟩) * T1214 (i - 1) :=
          card_receivedIdsLayer_le_maxDisjointPaths_mul hWs (rightLayer 7 col) T1214 (by omega)
      _ ≤ f1214 i * T1214 (i - 1) := Nat.mul_le_mul_right _ hrho
      _ = T1214 i := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          simp [T1214_succ]
  exact ⟨u ⟨7, by omega⟩, colorBFSRejectsAt_of_wellColored_cycle_no_abort (k := 7) (by omega)
    (by rw [T1214_zero]) u hu0W hcol hnoL hnoR⟩

/-- Sum of non-bad color-`-1` neighbors of `u_0` over all well-colorings of `u`: on average at
least `deg(u_0) / 540 - 12` neighbors of `u_0` receive color `-1` and avoid `badUnion14Both`. -/
theorem sum_goodNeighbors14_ge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hmaxdeg : ∀ j : Fin 14, G.degree (u j) ≤ G.degree (u ⟨0, by omega⟩)) :
    ((goodColoringsFinset (k := 7) u).card : ℝ) *
        ((G.degree (u ⟨0, by omega⟩) : ℝ) / 540 - 12) ≤
      ∑ col ∈ goodColoringsFinset (k := 7) u,
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnion14Both G col u).card : ℝ) := by
  classical
  have hnone := sum_goodColorings_none_neighbors_ge (k := 7) (by omega) u
  have hsub_card : ∀ col ∈ goodColoringsFinset (k := 7) u,
      (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) -
        ((badUnion14Both G col u).card : ℝ) ≤
      ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
        badUnion14Both G col u).card : ℝ) := by
    intro col _
    have hnat : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card ≤
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnion14Both G col u).card + (badUnion14Both G col u).card := by
      have h1 : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) ⊆
          (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
            badUnion14Both G col u) ∪ badUnion14Both G col u := fun x hx ↦ by
        by_cases h : x ∈ badUnion14Both G col u
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hr : (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) ≤
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnion14Both G col u).card : ℝ) + ((badUnion14Both G col u).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hbound_c : ∀ (c : Fin 14) (j : Fin 14),
      ∑ col ∈ goodColoringsFinset (k := 7) u, ((coloredNeighbors G col c (u j)).card : ℝ) ≤
        ((goodColoringsFinset (k := 7) u).card : ℝ) *
          (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / 15) := by
    intro c j
    have h1 := sum_goodColorings_coloredNeighbors_le (k := 7) u c (u j)
    have hdeg : (G.degree (u j) : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by
      exact_mod_cast hmaxdeg j
    have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset (k := 7) u).card : ℝ) := Nat.cast_nonneg _
    have h15 : (2 * (7 : ℕ) + 1 : ℝ) = 15 := by norm_num
    rw [h15] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hgc_nn)
    linarith
  have hbad_pt : ∀ col ∈ goodColoringsFinset (k := 7) u,
      ((badUnion14Both G col u).card : ℝ) ≤
        (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) +
        (1 / 9 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) +
        (1 / 8 : ℝ) * ((coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card : ℝ) +
        (1 / 4 : ℝ) * ((coloredNeighbors G col (-⟨0, by omega⟩) (u (-⟨1, by omega⟩))).card : ℝ) +
        (1 / 9 : ℝ) * ((coloredNeighbors G col (-⟨1, by omega⟩) (u (-⟨2, by omega⟩))).card : ℝ) +
        (1 / 8 : ℝ) * ((coloredNeighbors G col (-⟨2, by omega⟩) (u (-⟨3, by omega⟩))).card : ℝ) +
        10 := by
    intro col hcol
    have hwc : ∀ j : Fin 14, col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
    have hL := prop_res_1214_colored hwc
    have hR := prop_res_1214_colored (reflectCycle14_wellColored hwc)
    simp only [reflectCycle14_apply, coloredNeighbors_reflectColor] at hR
    have hunion : ((badUnion14Both G col u).card : ℝ) ≤
        ((badUnion14Left G col u).card : ℝ) +
        ((badUnion14Left G (reflectColor (k := 7) col) (reflectCycle14 u)).card : ℝ) := by
      have hsub : badUnion14Both G col u ⊆
          badUnion14Left G col u ∪
            badUnion14Left G (reflectColor (k := 7) col) (reflectCycle14 u) :=
        fun x hx ↦ Finset.mem_union.mpr ((mem_badUnion14Both_iff).mp hx)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  have hbad_sum : ∑ col ∈ goodColoringsFinset (k := 7) u, ((badUnion14Both G col u).card : ℝ) ≤
      ((goodColoringsFinset (k := 7) u).card : ℝ) *
        ((35 / 36 : ℝ) * (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / 15) + 10) := by
    have hstep := Finset.sum_le_sum hbad_pt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hstep
    have hc1 := hbound_c ⟨0, by omega⟩ ⟨1, by omega⟩
    have hc2 := hbound_c ⟨1, by omega⟩ ⟨2, by omega⟩
    have hc3 := hbound_c ⟨2, by omega⟩ ⟨3, by omega⟩
    have hc4 := hbound_c (-⟨0, by omega⟩) (-⟨1, by omega⟩)
    have hc5 := hbound_c (-⟨1, by omega⟩) (-⟨2, by omega⟩)
    have hc6 := hbound_c (-⟨2, by omega⟩) (-⟨3, by omega⟩)
    linarith
  have hsum_diff :
      (∑ col ∈ goodColoringsFinset (k := 7) u,
        (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ)) -
      (∑ col ∈ goodColoringsFinset (k := 7) u, ((badUnion14Both G col u).card : ℝ)) ≤
      ∑ col ∈ goodColoringsFinset (k := 7) u,
        ((((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
          badUnion14Both G col u).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hsub_card
  have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset (k := 7) u).card : ℝ) := Nat.cast_nonneg _
  have h14 : (2 * (7 : ℕ) : ℝ) = 14 := by norm_num
  rw [h14] at hnone
  nlinarith

end HeavyC14

/-! ### Section 4.5: Heavy `12`-cycle detection under `C_{14}`-freeness -/

section HeavyC12

variable {V : Type*} [Fintype V]

/-- Left-half non-abortion for heavy `12`-cycles assuming `CycleFree G 14`: with constant
threshold `1`, every intermediate cycle node `u_i` (`1 ≤ i < 6`) receives at most `1` identifier
(namely `u_0`), because any second identifier yields a well-colored detour forming a `14`-cycle
via `inCycle_detour_and_cycle`. -/
private lemma c12_left_no_abort [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {col : V → Option (Fin 12)}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) G}
    (hfree14 : CycleFree G 14)
    (hcol : ∀ j : Fin 12, col (u j) = some j)
    {s : V} (hs : col s = none) (hWs : W ⊆ G.neighborFinset s)
    (hu0W : u ⟨0, by omega⟩ ∈ W) :
    ∀ (i : ℕ) (_ : 0 < i) (hi6 : i < 6),
      (receivedIdsLayer G W (leftLayer 6 col) (fun _ ↦ 1) i (u ⟨i, by omega⟩)).card ≤ 1 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi0 hi6
    by_contra hgt
    push Not at hgt
    have hu0_mem : u ⟨0, by omega⟩ ∈
        receivedIdsLayer G W (leftLayer 6 col) (fun _ ↦ 1) i (u ⟨i, by omega⟩) := by
      let c : Fin (i + 1) → V := fun j ↦ u ⟨j.val, by omega⟩
      refine mem_receivedIdsLayer_of_nonAborted_chain c hu0W ?_ ?_ ?_
      · intro j
        exact (leftLayer_eq_some_iff (by omega)).mpr ⟨⟨j.val, by omega⟩, hcol _, rfl⟩
      · intro j hj
        exact u.toHom.map_rel (cycleGraph_adj_succ (by omega) (by omega))
      · intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          rw [receivedIdsLayer_zero]
          split_ifs <;> simp
        · exact ih j hj (by omega) (by omega)
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Finset.exists_mem_ne hgt (u ⟨0, by omega⟩)
    obtain ⟨c, hc0, hci, hw₀W, hc_col, hc_adj, _⟩ :=
      exists_nonAborted_chain_of_mem_receivedIdsLayer hw₀_mem
    have hadj_sw : G.Adj s w₀ := (G.mem_neighborFinset s w₀).mp (hWs hw₀W)
    have hadj_su0 : G.Adj s (u ⟨0, by omega⟩) := (G.mem_neighborFinset s _).mp (hWs hu0W)
    let p : WellColoredPath G (leftLayer 6 col) i s (u ⟨i, by omega⟩) :=
      { vert := fun j ↦ c ⟨j.val, by omega⟩
        color_vert := fun j ↦ hc_col ⟨j.val, by omega⟩
        adj_start := fun _ ↦ by simpa [hc0] using hadj_sw
        adj_step := fun j hj ↦ hc_adj j (by omega)
        adj_end := fun _ ↦ by
          have h := hc_adj (i - 1) (by omega)
          have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (i + 1)) = ⟨i, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx, hci] at h
          exact h }
    have hp0 : p.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩ := by
      simpa [p, hc0] using hw₀_ne
    have h14 : InCycle G 14 s :=
      inCycle_detour_and_cycle (k := 6) (by omega) (by omega) hi6 u hcol hs hadj_su0 p hp0
    exact not_hasCycle_of_cycleFree hfree14 (by
      obtain ⟨f, _⟩ := (inCycle_iff G 14 s).mp h14
      exact (hasCycle_iff G 14).mpr ⟨f⟩)

/-- **Section 4.5 (`arXiv:2304.02360`)**: Assuming `CycleFree G 14`, every color-`-1` neighbor `s`
of a heavy vertex `u_0` on a well-colored `12`-cycle `u` deterministically detects `u` via
`color-BFS(6, heavyNeighbors G thresh s)` with constant threshold `1`. -/
theorem colorBFSDetects_c12_of_c14_free [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {thresh : ℝ} {col : V → Option (Fin 12)}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) G}
    (hfree14 : CycleFree G 14)
    (hcol : ∀ j : Fin 12, col (u j) = some j)
    (hheavy0 : IsHeavy G thresh (u ⟨0, by omega⟩))
    {s : V} (hs : col s = none) (hadj : G.Adj (u ⟨0, by omega⟩) s) :
    colorBFSDetects G 6 (heavyNeighbors G thresh s) col (fun _ ↦ 1) := by
  have hu0W : u ⟨0, by omega⟩ ∈ heavyNeighbors G thresh s :=
    (mem_heavyNeighbors_iff).mpr ⟨hadj.symm, hheavy0⟩
  have hWs : heavyNeighbors G thresh s ⊆ G.neighborFinset s := fun x hx ↦
    (G.mem_neighborFinset s x).mpr ((mem_heavyNeighbors_iff).mp hx).1
  have hnoL := c12_left_no_abort hfree14 hcol hs hWs hu0W
  let uR : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) G :=
    u.comp (cycleGraphReflect 12).toCopy
  have huR_apply : ∀ j : Fin 12, uR j = u (-j) := fun j ↦
    congrArg u (cycleGraphReflect_apply j)
  have huR_col : ∀ j : Fin 12, reflectColor (k := 6) col (uR j) = some j := fun j ↦ by
    rw [reflectColor_apply, huR_apply, hcol (-j)]
    exact reflectColorVal_some_neg (k := 6) j
  have hsR : reflectColor (k := 6) col s = none := by
    rw [reflectColor_apply, hs, reflectColorVal_none]
  have huR0 : uR ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
    rw [huR_apply]; congr 1
  have hnoR_raw := c12_left_no_abort hfree14 huR_col hsR hWs (by rwa [huR0])
  have hnoR : ∀ (i : ℕ) (hi0 : 0 < i) (hi6 : i < 6),
      (receivedIdsLayer G (heavyNeighbors G thresh s) (rightLayer 6 col) (fun _ ↦ 1) i
        (u ⟨2 * 6 - i, by omega⟩)).card ≤ 1 := by
    intro i hi0 hi6
    have hui : uR ⟨i, by omega⟩ = u ⟨2 * 6 - i, by omega⟩ := by
      rw [huR_apply]; congr 1; ext
      simp only [Fin.val_neg]
      have hne : i ≠ 0 := by omega
      simp [hne]
    have h := hnoR_raw i hi0 hi6
    rwa [leftLayer_reflectColor, hui] at h
  exact ⟨u ⟨6, by omega⟩, colorBFSRejectsAt_of_wellColored_cycle_no_abort (k := 6) (by omega) le_rfl
    u hu0W hcol hnoL hnoR⟩

end HeavyC12

/-! ### Complete four-phase algorithm and Theorem 2 (`theo:small-families`) -/

section TheoremTwo

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Degree threshold `13000 * n^(1/7)` for deciding `{C_{12}, C_{14}}`-freeness. -/
noncomputable def thresh1214 (n : ℕ) : ℝ :=
  13000 * (n : ℝ) ^ ((1 : ℝ) / 7)

/-- Repetition count for the heavy `14`-cycle threshold-search phase. -/
noncomputable def heavyC14Reps (n : ℕ) : ℕ :=
  Nat.ceil (2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7))

/-- Repetition count for the heavy `12`-cycle threshold-search phase (Section 4.5). -/
noncomputable def heavyC12Reps (n : ℕ) : ℕ :=
  Nat.ceil (2 * ((13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7))

/-- Heavy `14`-cycle detection phase: `heavyC14Reps n` independent trials sampling `(col, s)`,
running single-source `color-BFS` for `C_{12}` and `C_{14}` from `s`, and running `color-BFS(7)`
from the heavy neighbors of `s` with threshold schedule `T1214`. -/
noncomputable def heavyC14Phase (G : SimpleGraph V) [DecidableRel G.Adj] : PMF (V → Bool) := by
  classical
  exact repeatLocalAlg (heavyC14Reps (Fintype.card V))
    (heavySearchTrial G 7 (thresh1214 (Fintype.card V)) T1214
      fun s ↦ seqLocalAlg (singleSourceTrial G 6 s) (singleSourceTrial G 7 s))

/-- Heavy `12`-cycle detection phase (Section 4.5): `heavyC12Reps n` independent trials sampling
`(col, s)` and running `color-BFS(6)` from the heavy neighbors of `s` with threshold `1`. -/
noncomputable def heavyC12Phase (G : SimpleGraph V) [DecidableRel G.Adj] : PMF (V → Bool) := by
  classical
  exact repeatLocalAlg (heavyC12Reps (Fintype.card V))
    (heavySearchTrial G 6 (thresh1214 (Fintype.card V)) (fun _ ↦ 1)
      fun _ ↦ PMF.pure (fun _ ↦ true))

/-- Complete four-phase CONGEST algorithm for `{C_{12}, C_{14}}`-freeness (Theorem 2). -/
noncomputable def algoC12C14 (G : SimpleGraph V) [DecidableRel G.Adj] : PMF (V → Bool) :=
  seqLocalAlgList
    [ lightCyclePhase G 7 (thresh1214 (Fintype.card V)),
      heavyC14Phase G,
      lightCyclePhase G 6 (thresh1214 (Fintype.card V)),
      heavyC12Phase G ]

/-- Concrete CONGEST round count of `algoC12C14` backed by `layeredBFSProtocol`:
light `C_{14}` phase + heavy `C_{14}` phase + light `C_{12}` phase + heavy `C_{12}` phase. -/
noncomputable def algoC12C14Rounds (n : ℕ) : ℕ :=
  lightCyclePhaseRounds 7 n (thresh1214 n) +
  heavyC14Reps n * (2 * 6 + 2 * 7 + 2 * roundStart T1214 7) +
  lightCyclePhaseRounds 6 n (thresh1214 n) +
  heavyC12Reps n * (2 * roundStart (fun _ ↦ 1) 6)

private lemma heavyC14Phase_allAccept {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree12 : CycleFree G 12) (hfree14 : CycleFree G 14) :
    ((heavyC14Phase G).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  classical
  refine repeatLocalAlg_allAccept_eq_one ?_
  refine heavySearchTrial_allAccept (by omega) hfree14 fun s ↦ ?_
  exact seqLocalAlg_allAccept_eq_one
    (singleSourceTrial_allAccept (by omega) s hfree12)
    (singleSourceTrial_allAccept (by omega) s hfree14)

private lemma heavyC12Phase_allAccept {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree12 : CycleFree G 12) :
    ((heavyC12Phase G).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  classical
  refine repeatLocalAlg_allAccept_eq_one ?_
  refine heavySearchTrial_allAccept (by omega) hfree12 fun _ ↦ ?_
  rw [pmf_allAccept_eq_apply_true, PMF.pure_apply_self, ENNReal.toReal_one]

private lemma heavyC14Phase_detects {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G)
    (hheavy : IsHeavyCycle G (thresh1214 (Fintype.card V)) f) :
    (2 : ℝ) / 3 ≤ ((heavyC14Phase G).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  obtain ⟨u, hu0_heavy, hmaxdeg⟩ := exists_maxDeg_cycle_copy (k := 7) (by omega) f hheavy
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hdeg_gt : thresh1214 n < (G.degree (u ⟨0, by omega⟩) : ℝ) := (isHeavy_iff).mp hu0_heavy
  let GoodS : (V → Option (Fin 14)) → Finset V := fun col ↦
    ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \ badUnion14Both G col u
  have hmean : ((n : ℝ) ^ ((1 : ℝ) / 7)) * ((goodColoringsFinset u).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ) := by
    have hsum := sum_goodNeighbors14_ge hmaxdeg
    have hmu : (n : ℝ) ^ ((1 : ℝ) / 7) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) / 540 - 12 := by
      unfold thresh1214 at hdeg_gt
      linarith
    have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hmu hgc_nn).trans (by rw [mul_comm]; exact hsum)
  have hp_le1 : ((14 : ℝ)⁻¹) ^ 14 ≤ 1 := by norm_num
  have h12_ge : ((14 : ℝ)⁻¹) ^ 14 ≤ ((12 : ℝ)⁻¹) ^ 12 := by norm_num
  have htrial := heavySearchTrial_detects_ge (G := G) (k := 7) (thresh := thresh1214 n)
    (T := T1214) (extraDetect := fun s ↦ seqLocalAlg (singleSourceTrial G 6 s)
      (singleSourceTrial G 7 s)) u GoodS (by positivity) hp_le1
    (fun col hcol s hs ↦ by
      have hwc : ∀ j : Fin 14, col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
      obtain ⟨hsf, hnotbad⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨hadjN, hnone⟩ := Finset.mem_filter.mp hsf
      have hadj : G.Adj (u ⟨0, by omega⟩) s := (G.mem_neighborFinset _ _).mp hadjN
      refine ⟨hnone, ?_⟩
      by_cases h12 : InCycle G 12 s
      · left
        have hdet := singleSourceTrial_detects (G := G) (k := 6) (by omega) h12
        have hcast : ((2 * (6 : ℕ) : ℝ)⁻¹) ^ (2 * 6) = ((12 : ℝ)⁻¹) ^ 12 := by norm_num
        rw [hcast] at hdet
        exact h12_ge.trans (hdet.trans (seqLocalAlg_someReject_ge_left _ _))
      · by_cases h14 : InCycle G 14 s
        · left
          have hdet := singleSourceTrial_detects (G := G) (k := 7) (by omega) h14
          have hcast : ((2 * (7 : ℕ) : ℝ)⁻¹) ^ (2 * 7) = ((14 : ℝ)⁻¹) ^ 14 := by norm_num
          rw [hcast] at hdet
          exact hdet.trans (seqLocalAlg_someReject_ge_right _ _)
        · right
          exact colorBFSDetects_of_goodNeighbor14 hwc hu0_heavy hnone hadj h12 h14 hnotbad)
    hmean
  refine repeatLocalAlg_someReject_ge_two_thirds htrial ?_
  have h15 : (2 * (7 : ℕ) + 1 : ℝ) = 15 := by norm_num
  rw [h15]
  have hid := (rpow_sub_inv_identities hn1 (k := 7) (by omega)).2
  have hceil : 2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) ≤
      (heavyC14Reps n : ℝ) := Nat.le_ceil _
  have hq_nn : 0 ≤ ((14 : ℝ)⁻¹) ^ 14 * ((15 : ℝ)⁻¹) ^ 14 * ((n : ℝ) ^ ((1 : ℝ) / 7) / (n : ℝ)) := by
    positivity
  have hmul_eq : (((14 : ℝ)⁻¹) ^ 14 * ((15 : ℝ)⁻¹) ^ 14 *
      ((n : ℝ) ^ ((1 : ℝ) / 7) / (n : ℝ))) *
      (2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) = 2 := by
    have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    rw [h7] at hid
    rw [← hid, inv_pow, inv_pow]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 7) := Real.rpow_pos_of_pos hn_pos _
    field_simp
  calc (2 : ℝ) = (((14 : ℝ)⁻¹) ^ 14 * ((15 : ℝ)⁻¹) ^ 14 *
          ((n : ℝ) ^ ((1 : ℝ) / 7) / (n : ℝ))) *
          (2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) :=
        hmul_eq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hceil hq_nn

private lemma heavyC12Phase_detects {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree14 : CycleFree G 14)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) G)
    (hheavy : IsHeavyCycle G (thresh1214 (Fintype.card V)) f) :
    (2 : ℝ) / 3 ≤ ((heavyC12Phase G).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  obtain ⟨u, hu0_heavy, _⟩ := exists_maxDeg_cycle_copy (k := 6) (by omega) f hheavy
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hdeg_gt : thresh1214 n < (G.degree (u ⟨0, by omega⟩) : ℝ) := (isHeavy_iff).mp hu0_heavy
  let GoodS : (V → Option (Fin 12)) → Finset V := fun col ↦
    (G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none
  have hmean : ((n : ℝ) ^ ((1 : ℝ) / 7)) * ((goodColoringsFinset u).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ) := by
    have hnone := sum_goodColorings_none_neighbors_ge (k := 6) (by omega) u
    have h12 : (2 * (6 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12] at hnone
    have hmu : (n : ℝ) ^ ((1 : ℝ) / 7) ≤ ((G.degree (u ⟨0, by omega⟩) : ℝ) - 12) / 13 := by
      unfold thresh1214 at hdeg_gt
      linarith
    have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hmu hgc_nn).trans (by
      rw [mul_comm]
      have h13 : (12 + 1 : ℝ) = 13 := by norm_num
      rwa [h13] at hnone)
  have htrial := heavySearchTrial_detects_ge (G := G) (k := 6) (thresh := thresh1214 n)
    (T := fun _ ↦ 1) (extraDetect := fun _ ↦ PMF.pure (fun _ ↦ true)) u GoodS
    zero_le_one le_rfl
    (fun col hcol s hs ↦ by
      have hwc : ∀ j : Fin 12, col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
      obtain ⟨hadjN, hnone⟩ := Finset.mem_filter.mp hs
      have hadj : G.Adj (u ⟨0, by omega⟩) s := (G.mem_neighborFinset _ _).mp hadjN
      exact ⟨hnone, Or.inr (colorBFSDetects_c12_of_c14_free hfree14 hwc hu0_heavy hnone hadj)⟩)
    hmean
  refine repeatLocalAlg_someReject_ge_two_thirds htrial ?_
  have h13 : (2 * (6 : ℕ) + 1 : ℝ) = 13 := by norm_num
  rw [h13, one_mul]
  have hid := (rpow_sub_inv_identities hn1 (k := 7) (by omega)).2
  have hceil : 2 * ((13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) ≤
      (heavyC12Reps n : ℝ) := Nat.le_ceil _
  have hq_nn : 0 ≤ ((13 : ℝ)⁻¹) ^ 12 * ((n : ℝ) ^ ((1 : ℝ) / 7) / (n : ℝ)) := by positivity
  have hmul_eq : (((13 : ℝ)⁻¹) ^ 12 * ((n : ℝ) ^ ((1 : ℝ) / 7) / (n : ℝ))) *
      (2 * ((13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) = 2 := by
    have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    rw [h7] at hid
    rw [← hid, inv_pow]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 7) := Real.rpow_pos_of_pos hn_pos _
    field_simp
  calc (2 : ℝ) = (((13 : ℝ)⁻¹) ^ 12 * ((n : ℝ) ^ ((1 : ℝ) / 7) / (n : ℝ))) *
          (2 * ((13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) := hmul_eq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hceil hq_nn

/-- Correctness of `algoC12C14` on any finite nonempty graph `G`: accepts `{12, 14}`-free graphs
with probability `1` and rejects graphs containing `C_{12}` or `C_{14}` with probability `≥ 2/3`. -/
theorem algoC12C14_correct (G : SimpleGraph V) [DecidableRel G.Adj] :
    (CycleFamilyFree G ({12, 14} : Set ℕ) →
      ((algoC12C14 G).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
    ((∃ m ∈ ({12, 14} : Set ℕ), HasCycle G m) →
      (2 : ℝ) / 3 ≤ ((algoC12C14 G).toOuterMeasure {out | ∃ v, out v = false}).toReal) := by
  constructor
  · intro hfree
    have hfree12 : CycleFree G 12 := (cycleFamilyFree_iff G _).mp hfree 12 (by simp)
    have hfree14 : CycleFree G 14 := (cycleFamilyFree_iff G _).mp hfree 14 (by simp)
    refine seqLocalAlgList_allAccept_eq_one ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact lightCyclePhase_allAccept (by omega) hfree14
    · exact heavyC14Phase_allAccept hfree12 hfree14
    · exact lightCyclePhase_allAccept (by omega) hfree12
    · exact heavyC12Phase_allAccept hfree12
  · intro hex
    by_cases h14 : HasCycle G 14
    · obtain ⟨f⟩ := (hasCycle_iff G 14).mp h14
      by_cases hlight : IsLightCycle G (thresh1214 (Fintype.card V)) f
      · exact (lightCyclePhase_detects_light (k := 7) (by omega) f hlight).trans
          (seqLocalAlgList_someReject_ge (by simp))
      · have hheavy : IsHeavyCycle G (thresh1214 (Fintype.card V)) f := by
          rw [isLightCycle_iff] at hlight
          push Not at hlight
          obtain ⟨i, hi⟩ := hlight
          rw [isLight_iff, not_le] at hi
          exact (isHeavyCycle_iff).mpr ⟨i, (isHeavy_iff).mpr hi⟩
        exact (heavyC14Phase_detects f hheavy).trans
          (seqLocalAlgList_someReject_ge (by simp))
    · have hfree14 : CycleFree G 14 := (cycleFree_iff_not_hasCycle G 14).mpr h14
      have h12 : HasCycle G 12 := by
        obtain ⟨m, hm, hcyc⟩ := hex
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl
        · exact hcyc
        · exact absurd hcyc h14
      obtain ⟨f⟩ := (hasCycle_iff G 12).mp h12
      by_cases hlight : IsLightCycle G (thresh1214 (Fintype.card V)) f
      · exact (lightCyclePhase_detects_light (k := 6) (by omega) f hlight).trans
          (seqLocalAlgList_someReject_ge (by simp))
      · have hheavy : IsHeavyCycle G (thresh1214 (Fintype.card V)) f := by
          rw [isLightCycle_iff] at hlight
          push Not at hlight
          obtain ⟨i, hi⟩ := hlight
          rw [isLight_iff, not_le] at hi
          exact (isHeavyCycle_iff).mpr ⟨i, (isHeavy_iff).mpr hi⟩
        exact (heavyC12Phase_detects hfree14 f hheavy).trans
          (seqLocalAlgList_someReject_ge (by simp))

omit [Fintype V] [Nonempty V] in
/-- `algoC12C14` satisfies `DecidesCycleFamily {12, 14}`. -/
theorem algoC12C14_decides :
    DecidesCycleFamily ({12, 14} : Set ℕ) (fun {_} _ _ _ G _ ↦ algoC12C14 G) :=
  (decidesCycleFamily_iff _ _).mpr fun {_} _ _ _ G _ ↦ algoC12C14_correct G

omit [Fintype V] [Nonempty V] in
/-- Round complexity bound for `algoC12C14`: `O(n^{1 - 1/7})` CONGEST rounds for all `n ≥ 1`. -/
theorem algoC12C14Rounds_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoC12C14Rounds n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
  let C1 : ℝ := 8 * (14 : ℝ) ^ 14 * (13000 : ℝ) ^ 6
  let C2 : ℝ := (2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) + 1) *
    ((2 * 6 + 2 * 7 + 2 * roundStart T1214 7 : ℕ) : ℝ)
  let C3 : ℝ := 8 * (12 : ℝ) ^ 12 * (13000 : ℝ) ^ 5
  let C4 : ℝ := (2 * (13 : ℝ) ^ 12 + 1) * ((2 * roundStart (fun _ ↦ 1) 6 : ℕ) : ℝ)
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hr67 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hmax_le : ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ≤ thresh1214 n := by
    have ht_ge2 : (2 : ℝ) ≤ thresh1214 n := by unfold thresh1214; linarith
    have hfl : (Nat.floor (max 0 (thresh1214 n)) : ℝ) ≤ thresh1214 n := by
      have h0 : 0 ≤ thresh1214 n := by linarith
      rw [max_eq_right h0]
      exact Nat.floor_le h0
    rw [Nat.cast_max]
    exact max_le (by norm_num; exact ht_ge2) hfl
  have hid7 := (rpow_sub_inv_identities hn (k := 7) (by omega)).1
  have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7] at hid7
  have hL14 : (lightCyclePhaseRounds 7 n (thresh1214 n) : ℝ) ≤
      C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
    have hnat := lightCyclePhaseRounds_le (k := 7) (n := n) (by omega) (thresh1214 n)
    have hR : (lightCyclePhaseRounds 7 n (thresh1214 n) : ℝ) ≤
        8 * (14 : ℝ) ^ 14 * ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ^ 6 := by
      exact_mod_cast hnat
    have hpow : ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ^ 6 ≤
        (13000 : ℝ) ^ 6 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
      calc ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ^ 6
          ≤ (thresh1214 n) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 6
        _ = (13000 : ℝ) ^ 6 * ((n : ℝ) ^ ((1 : ℝ) / 7)) ^ 6 := by
            unfold thresh1214; rw [mul_pow]
        _ = (13000 : ℝ) ^ 6 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by rw [hid7]
    calc (lightCyclePhaseRounds 7 n (thresh1214 n) : ℝ)
        ≤ 8 * (14 : ℝ) ^ 14 * ((13000 : ℝ) ^ 6 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) :=
          hR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by dsimp only [C1]; ring
  have hL12 : (lightCyclePhaseRounds 6 n (thresh1214 n) : ℝ) ≤
      C3 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
    have hnat := lightCyclePhaseRounds_le (k := 6) (n := n) (by omega) (thresh1214 n)
    have hR : (lightCyclePhaseRounds 6 n (thresh1214 n) : ℝ) ≤
        8 * (12 : ℝ) ^ 12 * ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ^ 5 := by
      exact_mod_cast hnat
    have hpow5 : ((n : ℝ) ^ ((1 : ℝ) / 7)) ^ 5 ≤ ((n : ℝ) ^ ((1 : ℝ) / 7)) ^ 6 :=
      pow_le_pow_right₀ hr1 (by omega)
    have hpow : ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ^ 5 ≤
        (13000 : ℝ) ^ 5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
      calc ((max 2 (Nat.floor (max 0 (thresh1214 n))) : ℕ) : ℝ) ^ 5
          ≤ (thresh1214 n) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 5
        _ = (13000 : ℝ) ^ 5 * ((n : ℝ) ^ ((1 : ℝ) / 7)) ^ 5 := by
            unfold thresh1214; rw [mul_pow]
        _ ≤ (13000 : ℝ) ^ 5 * ((n : ℝ) ^ ((1 : ℝ) / 7)) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow5 (by positivity)
        _ = (13000 : ℝ) ^ 5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by rw [hid7]
    calc (lightCyclePhaseRounds 6 n (thresh1214 n) : ℝ)
        ≤ 8 * (12 : ℝ) ^ 12 * ((13000 : ℝ) ^ 5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) :=
          hR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C3 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by dsimp only [C3]; ring
  have hH14 : ((heavyC14Reps n * (2 * 6 + 2 * 7 + 2 * roundStart T1214 7) : ℕ) : ℝ) ≤
      C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
    have hceil : (heavyC14Reps n : ℝ) ≤
        2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hceil' : (heavyC14Reps n : ℝ) ≤
        (2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) + 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
      nlinarith
    rw [Nat.cast_mul]
    calc (heavyC14Reps n : ℝ) * ((2 * 6 + 2 * 7 + 2 * roundStart T1214 7 : ℕ) : ℝ)
        ≤ ((2 * ((14 : ℝ) ^ 14 * (15 : ℝ) ^ 14) + 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) *
            ((2 * 6 + 2 * 7 + 2 * roundStart T1214 7 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hceil' (Nat.cast_nonneg _)
      _ = C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by dsimp only [C2]; ring
  have hH12 : ((heavyC12Reps n * (2 * roundStart (fun _ ↦ 1) 6) : ℕ) : ℝ) ≤
      C4 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
    have hceil : (heavyC12Reps n : ℝ) ≤
        2 * ((13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hceil' : (heavyC12Reps n : ℝ) ≤
        (2 * (13 : ℝ) ^ 12 + 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by
      nlinarith
    rw [Nat.cast_mul]
    calc (heavyC12Reps n : ℝ) * ((2 * roundStart (fun _ ↦ 1) 6 : ℕ) : ℝ)
        ≤ ((2 * (13 : ℝ) ^ 12 + 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) *
            ((2 * roundStart (fun _ ↦ 1) 6 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hceil' (Nat.cast_nonneg _)
      _ = C4 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7) := by dsimp only [C4]; ring
  unfold algoC12C14Rounds
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  linarith

omit [Fintype V] [Nonempty V] in
/-- **Theorem 2** (`theo:small-families`, `{C_{12}, C_{14}}` part, Section 4 of `arXiv:2304.02360`):
There is a randomized one-sided-error CONGEST threshold algorithm (`algoC12C14`) deciding
`{C_{12}, C_{14}}`-freeness on every finite nonempty graph in `O(n^{1 - 1/7})` CONGEST rounds. -/
theorem theo_small_families_12_14 :
    DecidesCycleFamily ({12, 14} : Set ℕ) (fun {_} _ _ _ G _ ↦ algoC12C14 G) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoC12C14Rounds n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) :=
  ⟨algoC12C14_decides, algoC12C14Rounds_le⟩

end TheoremTwo

end

end Papers.arxiv_2304_02360
