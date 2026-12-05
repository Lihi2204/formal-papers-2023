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

public import Papers.arxiv_2304_02360.SmallCycles
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix E (`{C_{10}, C_{12}}`-Freeness) and Unified Theorem 2 (`theo:small-families`)

This module formalizes Appendix E (`app:C10C12`) of Fraigniaud, Luce, and Todinca
(`arXiv:2304.02360`), showing that `{C_{10}, C_{12}}`-freeness can be decided in `O(n^{1 - 1/6})`
CONGEST rounds by first deciding `C_{10}`-freeness and then running thresholded `color-BFS` for
`C_{12}` with `T_6(i) = T_5(i)` (`1 ≤ i ≤ 4`) and `T_6(5) = T_6(4)`. It also packages the unified
**Theorem 2** (`theo:small-families`) combining `{C_{10}, C_{12}}` and `{C_{12}, C_{14}}`.

## Main definitions

* `Papers.arxiv_2304_02360.fC10C12`, `Papers.arxiv_2304_02360.TC10C12`: threshold factor and
  schedule for heavy `C_{12}` assuming `CycleFree G 10`.
* `Papers.arxiv_2304_02360.algoC10C12`, `Papers.arxiv_2304_02360.algoC10C12Rounds`:
  four-phase threshold-based CONGEST algorithm and round count for `{C_{10}, C_{12}}`-freeness.

## Main results

* `Papers.arxiv_2304_02360.app_C10C12`: **Appendix E** (`{C_{10}, C_{12}}`-freeness in
  `O(n^{1 - 1/6})` CONGEST rounds).
* `Papers.arxiv_2304_02360.theo_small_families`: **Theorem 2** (`theo:small-families`).
-/

namespace Papers.arxiv_2304_02360

public section

variable {V : Type*} [Fintype V]

/-- Threshold multiplication factor `fC10C12` for heavy `C_{12}` assuming `CycleFree G 10`
(Appendix E): `T_6(i) = T_5(i)` for `1 ≤ i ≤ 4`, and `T_6(5) = T_6(4)` (`f(5) = 1`). -/
def fC10C12 (i : ℕ) : ℕ :=
  if i = 5 then 1 else fSmall 5 i

/-- Threshold schedule `TC10C12` for heavy `C_{12}` assuming `CycleFree G 10`. -/
def TC10C12 : ℕ → ℕ
  | 0 => 1
  | i + 1 => fC10C12 (i + 1) * TC10C12 i

lemma TC10C12_zero : TC10C12 0 = 1 := by rfl
lemma TC10C12_succ (i : ℕ) : TC10C12 (i + 1) = fC10C12 (i + 1) * TC10C12 i := by rfl

/-- Left-half bad-neighbor bound for heavy `C_{12}` assuming `CycleFree G 10`: identical
`i = 1..4` bounds follow from `CycleFree G 10`, and `i = 5` is empty by `inCycle_two_disjoint_paths`
(`2 * 5 + 2 = 12`). -/
theorem badUnionC12UnderC10Free_left_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree10 : CycleFree G 10) {col : V → Option (Fin 12)}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) G}
    (hcol : ∀ j : Fin 12, col (u j) = some j) :
    ((badUnionSmallLeft G 6 col u fC10C12).card : ℝ) ≤
      (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) +
      (1 / 5 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) + 3 := by
  classical
  have hno10 : ∀ v : V, ¬ InCycle G 10 v := fun v hv ↦ by
    obtain ⟨f, _⟩ := (inCycle_iff G 10 v).mp hv
    exact not_hasCycle_of_cycleFree hfree10 ((hasCycle_iff G 10).mpr ⟨f⟩)
  have h4_empty : badSetSmall G 6 col u fC10C12 4 (by omega) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨_, hcs, _, hgt⟩ := (mem_badSetSmall_iff).mp hs
    have hle := maxDisjointPaths_le_one_of_not_inCycle (G := G) (layer := leftLayer 6 col)
      (i := 4) (by omega) (leftLayer_eq_none_of_col_none hcs)
      ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨4, by omega⟩, hcol _, rfl⟩) (hno10 s)
    have hf : fC10C12 4 = 1 := by simp [fC10C12, fSmall_five_values.2.2.2]
    omega
  have h5_empty : badSetSmall G 6 col u fC10C12 5 (by omega) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨_, hcs, hno12, hgt⟩ := (mem_badSetSmall_iff).mp hs
    have hle := maxDisjointPaths_le_one_of_not_inCycle (G := G) (layer := leftLayer 6 col)
      (i := 5) (by omega) (leftLayer_eq_none_of_col_none hcs)
      ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨5, by omega⟩, hcol _, rfl⟩) hno12
    have hf : fC10C12 5 = 1 := by simp [fC10C12]
    omega
  have hsub : badUnionSmallLeft G 6 col u fC10C12 ⊆
      badSetSmall G 6 col u fC10C12 1 (by omega) ∪
        badSetSmall G 6 col u fC10C12 2 (by omega) ∪
        badSetSmall G 6 col u fC10C12 3 (by omega) := by
    intro s hs
    obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
    interval_cases i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · exact Finset.mem_union_right _ hmem
    · rw [h4_empty] at hmem; exact (Finset.notMem_empty s hmem).elim
    · rw [h5_empty] at hmem; exact (Finset.notMem_empty s hmem).elim
  have h1 : 4 * (badSetSmall G 6 col u fC10C12 1 (by omega)).card ≤
      (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card :=
    depth_one_bipartite_bound (k := 6) (m := 4) (by omega) (by omega) (hcol ⟨0, by omega⟩)
      fun s hs ↦ by
        obtain ⟨hadj, hcs, _, hgt⟩ := (mem_badSetSmall_iff).mp hs
        have hf1 : fC10C12 1 = 35 := by simp [fC10C12, fSmall_five_values.1]
        rw [hf1] at hgt
        exact ⟨hadj, hcs, hno10 s, hgt⟩
  have h2 := depth_two_c10_bound (k := 6) (by omega) (hcol ⟨0, by omega⟩)
    (hcol ⟨1, by omega⟩) (hcol ⟨2, by omega⟩)
    (B := badSetSmall G 6 col u fC10C12 2 (by omega)) fun s hs ↦ by
      obtain ⟨hadj, hcs, _, hgt⟩ := (mem_badSetSmall_iff).mp hs
      have hf2 : fC10C12 2 = 6 := by simp [fC10C12, fSmall_five_values.2.1]
      rw [hf2] at hgt
      exact ⟨hadj, hcs, hno10 s, hgt⟩
  have h3 : (badSetSmall G 6 col u fC10C12 3 (by omega)).card ≤ 1 :=
    two_sources_bound_card_le_one (i := 3) (by omega)
      ((leftLayer_eq_some_iff (k := 6) (by omega)).mpr ⟨⟨0, by omega⟩, hcol _, rfl⟩)
      ((leftLayer_eq_some_iff (k := 6) (by omega)).mpr ⟨⟨3, by omega⟩, hcol _, rfl⟩)
      fun s hs ↦ by
        obtain ⟨hadj, hcs, _, hgt⟩ := (mem_badSetSmall_iff).mp hs
        have hf3 : fC10C12 3 = 4 := by simp [fC10C12, fSmall_five_values.2.2.1]
        rw [hf3] at hgt
        exact ⟨hadj, leftLayer_eq_none_of_col_none hcs, hno10 s, hgt⟩
  have hu_card : (badUnionSmallLeft G 6 col u fC10C12).card ≤
      (badSetSmall G 6 col u fC10C12 1 (by omega)).card +
      (badSetSmall G 6 col u fC10C12 2 (by omega)).card +
      (badSetSmall G 6 col u fC10C12 3 (by omega)).card := by
    have hA := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hB := Finset.card_union_le (badSetSmall G 6 col u fC10C12 1 (by omega))
      (badSetSmall G 6 col u fC10C12 2 (by omega))
    omega
  have h1R : (4 : ℝ) * ((badSetSmall G 6 col u fC10C12 1 (by omega)).card : ℝ) ≤
      ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by exact_mod_cast h1
  have h3R : ((badSetSmall G 6 col u fC10C12 3 (by omega)).card : ℝ) ≤ 1 := by exact_mod_cast h3
  have huR : ((badUnionSmallLeft G 6 col u fC10C12).card : ℝ) ≤
      ((badSetSmall G 6 col u fC10C12 1 (by omega)).card : ℝ) +
      ((badSetSmall G 6 col u fC10C12 2 (by omega)).card : ℝ) +
      ((badSetSmall G 6 col u fC10C12 3 (by omega)).card : ℝ) := by exact_mod_cast hu_card
  linarith

/-- Heavy `12`-cycle threshold-search phase assuming `CycleFree G 10` (Appendix E). -/
noncomputable def heavyC12UnderC10FreePhase [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    PMF (V → Bool) := by
  classical
  exact repeatLocalAlg (heavyC2kReps 6 (Fintype.card V))
    (heavySearchTrial G 6 (threshSmall 6 (Fintype.card V)) TC10C12
      fun s ↦ singleSourceTrial G 6 s)

/-- Complete four-phase CONGEST algorithm deciding `{C_{10}, C_{12}}`-freeness (Appendix E). -/
noncomputable def algoC10C12 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    PMF (V → Bool) :=
  seqLocalAlgList
    [ lightCyclePhase G 5 (threshSmall 5 (Fintype.card V)),
      heavyC2kPhase G 5,
      lightCyclePhase G 6 (threshSmall 6 (Fintype.card V)),
      heavyC12UnderC10FreePhase G ]

/-- Concrete CONGEST round count of `algoC10C12` backed by `layeredBFSProtocol`. -/
noncomputable def algoC10C12Rounds (n : ℕ) : ℕ :=
  algoC2kRounds 5 n +
  lightCyclePhaseRounds 6 n (threshSmall 6 n) +
  heavyC2kReps 6 n * (2 * 6 + 2 * roundStart TC10C12 6)

private lemma heavyC12UnderC10FreePhase_detects [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree10 : CycleFree G 10)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 12) G)
    (hheavy : IsHeavyCycle G (threshSmall 6 (Fintype.card V)) f) :
    (2 : ℝ) / 3 ≤
      ((heavyC12UnderC10FreePhase G).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  obtain ⟨u, hu0_heavy, hmaxdeg⟩ := exists_maxDeg_cycle_copy (k := 6) (by omega) f hheavy
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hdeg_gt : threshSmall 6 n < (G.degree (u ⟨0, by omega⟩) : ℝ) := (isHeavy_iff).mp hu0_heavy
  let GoodS : (V → Option (Fin 12)) → Finset V := fun col ↦
    ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
      badUnionSmallBoth G 6 col u fC10C12
  have hmean : ((n : ℝ) ^ ((1 : ℝ) / 6)) * ((goodColoringsFinset (k := 6) u).card : ℝ) ≤
      ∑ col ∈ goodColoringsFinset (k := 6) u, ((GoodS col).card : ℝ) := by
    have hnone := sum_goodColorings_none_neighbors_ge (k := 6) (by omega) u
    have h12 : (2 * (6 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12] at hnone
    have h13 : (12 + 1 : ℝ) = 13 := by norm_num
    rw [h13] at hnone
    have hbound_c : ∀ (c j : Fin 12),
        ∑ col ∈ goodColoringsFinset (k := 6) u, ((coloredNeighbors G col c (u j)).card : ℝ) ≤
          ((goodColoringsFinset (k := 6) u).card : ℝ) *
            (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / 13) := by
      intro c j
      have h1 := sum_goodColorings_coloredNeighbors_le (k := 6) u c (u j)
      have h13' : (2 * (6 : ℕ) + 1 : ℝ) = 13 := by norm_num
      rw [h13'] at h1
      have hdeg : (G.degree (u j) : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by
        exact_mod_cast hmaxdeg j
      have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset (k := 6) u).card : ℝ) := Nat.cast_nonneg _
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hgc_nn)
      linarith
    have hbad_pt : ∀ col ∈ goodColoringsFinset (k := 6) u,
        ((badUnionSmallBoth G 6 col u fC10C12).card : ℝ) ≤
          (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) +
          (1 / 5 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) +
          (1 / 4 : ℝ) *
            ((coloredNeighbors G col (-⟨0, by omega⟩) (u (-⟨1, by omega⟩))).card : ℝ) +
          (1 / 5 : ℝ) *
            ((coloredNeighbors G col (-⟨1, by omega⟩) (u (-⟨2, by omega⟩))).card : ℝ) + 6 := by
      intro col hcol
      have hwc : ∀ j : Fin 12, col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
      have hL := badUnionC12UnderC10Free_left_le hfree10 hwc
      have hR := badUnionC12UnderC10Free_left_le hfree10 (reflectCycleK_wellColored (k := 6) hwc)
      have hR1 : reflectCycleK (k := 6) u ⟨1, by omega⟩ = u (-⟨1, by omega⟩) :=
        reflectCycleK_apply (k := 6) u ⟨1, by omega⟩
      have hR2 : reflectCycleK (k := 6) u ⟨2, by omega⟩ = u (-⟨2, by omega⟩) :=
        reflectCycleK_apply (k := 6) u ⟨2, by omega⟩
      rw [hR1, hR2, coloredNeighbors_reflectColor (k := 6),
        coloredNeighbors_reflectColor (k := 6)] at hR
      have hunion : ((badUnionSmallBoth G 6 col u fC10C12).card : ℝ) ≤
          ((badUnionSmallLeft G 6 col u fC10C12).card : ℝ) +
          ((badUnionSmallLeft G 6 (reflectColor (k := 6) col) (reflectCycleK (k := 6) u)
            fC10C12).card : ℝ) := by
        have hsub : badUnionSmallBoth G 6 col u fC10C12 ⊆
            badUnionSmallLeft G 6 col u fC10C12 ∪
              badUnionSmallLeft G 6 (reflectColor (k := 6) col) (reflectCycleK (k := 6) u)
                fC10C12 :=
          fun x hx ↦ Finset.mem_union.mpr ((mem_badUnionSmallBoth_iff).mp hx)
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    have hbad_sum : ∑ col ∈ goodColoringsFinset (k := 6) u,
          ((badUnionSmallBoth G 6 col u fC10C12).card : ℝ) ≤
        ((goodColoringsFinset (k := 6) u).card : ℝ) *
          ((9 / 10 : ℝ) * (1 + (G.degree (u ⟨0, by omega⟩) : ℝ) / 13) + 6) := by
      have hstep := Finset.sum_le_sum hbad_pt
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hstep
      have hc1 := hbound_c ⟨0, by omega⟩ ⟨1, by omega⟩
      have hc2 := hbound_c ⟨1, by omega⟩ ⟨2, by omega⟩
      have hc3 := hbound_c (-⟨0, by omega⟩) (-⟨1, by omega⟩)
      have hc4 := hbound_c (-⟨1, by omega⟩) (-⟨2, by omega⟩)
      linarith
    have hsum_diff :
        (∑ col ∈ goodColoringsFinset (k := 6) u,
          (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ)) -
        (∑ col ∈ goodColoringsFinset (k := 6) u,
          ((badUnionSmallBoth G 6 col u fC10C12).card : ℝ)) ≤
        ∑ col ∈ goodColoringsFinset (k := 6) u, ((GoodS col).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun col _ ↦ ?_
      have hnat : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card ≤
          (GoodS col).card + (badUnionSmallBoth G 6 col u fC10C12).card := by
        have h1 : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) ⊆
            GoodS col ∪ badUnionSmallBoth G 6 col u fC10C12 := fun x hx ↦ by
          by_cases h : x ∈ badUnionSmallBoth G 6 col u fC10C12
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have hr : (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) ≤
          ((GoodS col).card : ℝ) + ((badUnionSmallBoth G 6 col u fC10C12).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset (k := 6) u).card : ℝ) := Nat.cast_nonneg _
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [threshSmall_eq, h6] at hdeg_gt
    nlinarith
  have hp_le1 : ((12 : ℝ)⁻¹) ^ 12 ≤ 1 := by norm_num
  have htrial := heavySearchTrial_detects_ge (G := G) (k := 6) (thresh := threshSmall 6 n)
    (T := TC10C12) (extraDetect := fun s ↦ singleSourceTrial G 6 s) u GoodS
    (by positivity) hp_le1
    (fun col hcol s hs ↦ by
      have hwc : ∀ j : Fin 12, col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
      obtain ⟨hsf, hnotbad⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨hadjN, hnone⟩ := Finset.mem_filter.mp hsf
      have hadj : G.Adj (u ⟨0, by omega⟩) s := (G.mem_neighborFinset _ _).mp hadjN
      refine ⟨hnone, ?_⟩
      by_cases hcyc : InCycle G 12 s
      · left
        have hdet := singleSourceTrial_detects (G := G) (k := 6) (by omega) hcyc
        have hcast : ((2 * (6 : ℕ) : ℝ)⁻¹) ^ (2 * 6) = ((12 : ℝ)⁻¹) ^ 12 := by norm_num
        rwa [hcast] at hdet
      · exact Or.inr (colorBFSDetects_of_not_mem_badUnionSmallBoth (k := 6) (by omega)
          (by rw [TC10C12_zero]) (fun i hi _ ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp [TC10C12_succ])
          hwc hu0_heavy hnone hadj hcyc hnotbad))
    hmean
  refine repeatLocalAlg_someReject_ge_two_thirds htrial ?_
  have h13 : (2 * (6 : ℕ) + 1 : ℝ) = 13 := by norm_num
  rw [h13]
  have hid := (rpow_sub_inv_identities hn1 (k := 6) (by omega)).2
  have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [h6] at hid
  have hceil : 2 * ((2 * (6 : ℕ) : ℝ) ^ (2 * 6) * (2 * (6 : ℕ) + 1 : ℝ) ^ (2 * 6)) *
      (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((6 : ℕ) : ℝ)) ≤ (heavyC2kReps 6 n : ℝ) := by
    rw [heavyC2kReps_eq]; exact Nat.le_ceil _
  have hceil' : 2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) ≤
      (heavyC2kReps 6 n : ℝ) := by
    have heq : (2 * (6 : ℕ) : ℝ) ^ (2 * 6) * (2 * (6 : ℕ) + 1 : ℝ) ^ (2 * 6) =
        (12 : ℝ) ^ 12 * (13 : ℝ) ^ 12 := by norm_num
    rw [heq, h6] at hceil
    exact hceil
  have hq_nn : 0 ≤ ((12 : ℝ)⁻¹) ^ 12 * ((13 : ℝ)⁻¹) ^ 12 *
      ((n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ)) := by positivity
  have hmul_eq : (((12 : ℝ)⁻¹) ^ 12 * ((13 : ℝ)⁻¹) ^ 12 *
      ((n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ))) *
      (2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6)) = 2 := by
    rw [← hid, inv_pow, inv_pow]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn_pos _
    field_simp
  calc (2 : ℝ) = (((12 : ℝ)⁻¹) ^ 12 * ((13 : ℝ)⁻¹) ^ 12 *
          ((n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ))) *
          (2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6)) :=
        hmul_eq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hceil' hq_nn

/-- Correctness of `algoC10C12` on any finite nonempty graph `G`. -/
theorem algoC10C12_correct [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (CycleFamilyFree G ({10, 12} : Set ℕ) →
      ((algoC10C12 G).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
    ((∃ m ∈ ({10, 12} : Set ℕ), HasCycle G m) →
      (2 : ℝ) / 3 ≤ ((algoC10C12 G).toOuterMeasure {out | ∃ v, out v = false}).toReal) := by
  constructor
  · intro hfree
    have hfree10 : CycleFree G 10 := (cycleFamilyFree_iff G _).mp hfree 10 (by simp)
    have hfree12 : CycleFree G 12 := (cycleFamilyFree_iff G _).mp hfree 12 (by simp)
    refine seqLocalAlgList_allAccept_eq_one ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact lightCyclePhase_allAccept (k := 5) (by omega) hfree10
    · exact heavyC2kPhase_allAccept (k := 5) (by omega) hfree10
    · exact lightCyclePhase_allAccept (k := 6) (by omega) hfree12
    · classical
      refine repeatLocalAlg_allAccept_eq_one ?_
      exact heavySearchTrial_allAccept (k := 6) (by omega) hfree12 fun s ↦
        singleSourceTrial_allAccept (k := 6) (by omega) s hfree12
  · intro hex
    by_cases h10 : HasCycle G 10
    · obtain ⟨f⟩ := (hasCycle_iff G 10).mp h10
      by_cases hlight : IsLightCycle G (threshSmall 5 (Fintype.card V)) f
      · exact (lightCyclePhase_detects_light (k := 5) (by omega) f hlight).trans
          (seqLocalAlgList_someReject_ge (by simp))
      · have hheavy : IsHeavyCycle G (threshSmall 5 (Fintype.card V)) f := by
          rw [isLightCycle_iff] at hlight
          push Not at hlight
          obtain ⟨i, hi⟩ := hlight
          rw [isLight_iff, not_le] at hi
          exact (isHeavyCycle_iff).mpr ⟨i, (isHeavy_iff).mpr hi⟩
        exact (heavyC2kPhase_detects (k := 5) (by omega) (by omega) f hheavy).trans
          (seqLocalAlgList_someReject_ge (by simp))
    · have hfree10 : CycleFree G 10 := (cycleFree_iff_not_hasCycle G 10).mpr h10
      have h12 : HasCycle G 12 := by
        obtain ⟨m, hm, hcyc⟩ := hex
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl
        · exact absurd hcyc h10
        · exact hcyc
      obtain ⟨f⟩ := (hasCycle_iff G 12).mp h12
      by_cases hlight : IsLightCycle G (threshSmall 6 (Fintype.card V)) f
      · exact (lightCyclePhase_detects_light (k := 6) (by omega) f hlight).trans
          (seqLocalAlgList_someReject_ge (by simp))
      · have hheavy : IsHeavyCycle G (threshSmall 6 (Fintype.card V)) f := by
          rw [isLightCycle_iff] at hlight
          push Not at hlight
          obtain ⟨i, hi⟩ := hlight
          rw [isLight_iff, not_le] at hi
          exact (isHeavyCycle_iff).mpr ⟨i, (isHeavy_iff).mpr hi⟩
        exact (heavyC12UnderC10FreePhase_detects hfree10 f hheavy).trans
          (seqLocalAlgList_someReject_ge (by simp))

omit [Fintype V] in
/-- Round complexity bound for `algoC10C12`: `O(n^{1 - 1/6})` CONGEST rounds for all `n ≥ 1`. -/
theorem algoC10C12Rounds_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoC10C12Rounds n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by
  obtain ⟨C5, hC5_pos, hC5⟩ := algoC2kRounds_le (k := 5) (by omega)
  let C1 : ℝ := 8 * (12 : ℝ) ^ 12 * (2000 : ℝ) ^ 5
  let C2 : ℝ := (2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) + 1) *
    ((2 * 6 + 2 * roundStart TC10C12 6 : ℕ) : ℝ)
  refine ⟨C5 + C1 + C2, by positivity, fun n hn ↦ ?_⟩
  have h5_le_6 : (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((5 : ℕ) : ℝ)) ≤
      (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hpart5 : (algoC2kRounds 5 n : ℝ) ≤ C5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) :=
    (hC5 n hn).trans (mul_le_mul_of_nonneg_left h5_le_6 (le_of_lt hC5_pos))
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hr56 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  have hmax_le : ((max 2 (Nat.floor (max 0 (threshSmall 6 n))) : ℕ) : ℝ) ≤ threshSmall 6 n := by
    have ht_ge2 : (2 : ℝ) ≤ threshSmall 6 n := by rw [threshSmall_eq, h6]; linarith
    have hfl : (Nat.floor (max 0 (threshSmall 6 n)) : ℝ) ≤ threshSmall 6 n := by
      have h0 : 0 ≤ threshSmall 6 n := by linarith
      rw [max_eq_right h0]
      exact Nat.floor_le h0
    rw [Nat.cast_max]
    exact max_le (by norm_num; exact ht_ge2) hfl
  have hid6 := (rpow_sub_inv_identities hn (k := 6) (by omega)).1
  rw [h6] at hid6
  have hL6 : (lightCyclePhaseRounds 6 n (threshSmall 6 n) : ℝ) ≤
      C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by
    have hnat := lightCyclePhaseRounds_le (k := 6) (n := n) (by omega) (threshSmall 6 n)
    have hR : (lightCyclePhaseRounds 6 n (threshSmall 6 n) : ℝ) ≤
        8 * (12 : ℝ) ^ 12 * ((max 2 (Nat.floor (max 0 (threshSmall 6 n))) : ℕ) : ℝ) ^ 5 := by
      exact_mod_cast hnat
    have hpow : ((max 2 (Nat.floor (max 0 (threshSmall 6 n))) : ℕ) : ℝ) ^ 5 ≤
        (2000 : ℝ) ^ 5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by
      calc ((max 2 (Nat.floor (max 0 (threshSmall 6 n))) : ℕ) : ℝ) ^ 5
          ≤ (threshSmall 6 n) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 5
        _ = (2000 : ℝ) ^ 5 * ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 5 := by
            rw [threshSmall_eq, h6, mul_pow]
        _ = (2000 : ℝ) ^ 5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by rw [hid6]
    calc (lightCyclePhaseRounds 6 n (threshSmall 6 n) : ℝ)
        ≤ 8 * (12 : ℝ) ^ 12 * ((2000 : ℝ) ^ 5 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6)) :=
          hR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by dsimp only [C1]; ring
  have hH6 : ((heavyC2kReps 6 n * (2 * 6 + 2 * roundStart TC10C12 6) : ℕ) : ℝ) ≤
      C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by
    have hceil : (heavyC2kReps 6 n : ℝ) ≤
        2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) + 1 := by
      have h0 : (heavyC2kReps 6 n : ℝ) <
          2 * ((2 * (6 : ℕ) : ℝ) ^ (2 * 6) * (2 * (6 : ℕ) + 1 : ℝ) ^ (2 * 6)) *
            (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((6 : ℕ) : ℝ)) + 1 := by
        rw [heavyC2kReps_eq]
        exact Nat.ceil_lt_add_one (by positivity)
      have heq : (2 * (6 : ℕ) : ℝ) ^ (2 * 6) * (2 * (6 : ℕ) + 1 : ℝ) ^ (2 * 6) =
          (12 : ℝ) ^ 12 * (13 : ℝ) ^ 12 := by norm_num
      rw [heq, h6] at h0
      exact le_of_lt h0
    have hceil' : (heavyC2kReps 6 n : ℝ) ≤
        (2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) + 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by
      nlinarith
    rw [Nat.cast_mul]
    calc (heavyC2kReps 6 n : ℝ) * ((2 * 6 + 2 * roundStart TC10C12 6 : ℕ) : ℝ)
        ≤ ((2 * ((12 : ℝ) ^ 12 * (13 : ℝ) ^ 12) + 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6)) *
            ((2 * 6 + 2 * roundStart TC10C12 6 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hceil' (Nat.cast_nonneg _)
      _ = C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6) := by dsimp only [C2]; ring
  unfold algoC10C12Rounds
  rw [Nat.cast_add, Nat.cast_add]
  linarith

omit [Fintype V] in
/-- **Appendix E** (`app:C10C12`, `arXiv:2304.02360`): `{C_{10}, C_{12}}`-freeness can be decided
with one-sided error `≤ 1/3` in `O(n^{1 - 1/6})` rounds of the CONGEST model. -/
theorem app_C10C12 :
    DecidesCycleFamily ({10, 12} : Set ℕ) (fun {_} _ _ _ G _ ↦ algoC10C12 G) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoC10C12Rounds n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6)) :=
  ⟨(decidesCycleFamily_iff _ _).mpr fun {_} _ _ _ G _ ↦ algoC10C12_correct G, algoC10C12Rounds_le⟩

omit [Fintype V] in
/-- **Theorem 2** (`theo:small-families`, Section 1 & Section 4 / Appendix E of `arXiv:2304.02360`):
Both `{C_{10}, C_{12}}`-freeness and `{C_{12}, C_{14}}`-freeness can be decided in the CONGEST
model in `O(n^{1 - 1/6})` and `O(n^{1 - 1/7})` rounds, respectively. -/
theorem theo_small_families :
    (DecidesCycleFamily ({10, 12} : Set ℕ) (fun {_} _ _ _ G _ ↦ algoC10C12 G) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (algoC10C12Rounds n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 6)) ∧
    (DecidesCycleFamily ({12, 14} : Set ℕ) (fun {_} _ _ _ G _ ↦ algoC12C14 G) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (algoC12C14Rounds n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 7)) :=
  ⟨app_C10C12, theo_small_families_12_14⟩

end

end Papers.arxiv_2304_02360
