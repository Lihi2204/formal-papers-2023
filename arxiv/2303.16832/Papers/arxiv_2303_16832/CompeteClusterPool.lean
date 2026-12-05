module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.CompeteSeqIndex

import CslibFrontier.Probability.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clustering-Pool Concentration Bounds for `Compete(S)`

This module establishes the high-probability geometric/combinatorial clustering-pool properties
on `geomShiftTruncPMF` under `LargeDiamRegime`:
* `coarseDistW_whp`: all vertex pairs `(x₀, y)` satisfy `distW ≤ (C1 + 1) * D` w.h.p.
* `fineGoodScales_card_ge` and `finePoolGood_whp`: at least `0.77` of fine scales are good per
  vertex, and at every good scale at least `K_fine / 2` independent fine clusterings satisfy both
  `HasClusterGap` at radius `rFine j` and `geomClusterMaxDist ≤ 100000 * lamAlpha * 2 ^ j` w.h.p.
* `bgPoolGood_whp`: every vertex and every cyclic `K_win`-window of background clusterings hits
  `HasClusterGap` at radius `rBg` w.h.p.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section ClusteringPoolConcentration

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ := by
  have hle : μ.toOuterMeasure E ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
    exact tsum_le_tsum fun a ↦ Set.indicator_le_self E (⇑μ) a
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private lemma pmf_toOuterMeasure_toReal_eq_sum_ite {α : Type*} [Fintype α]
    (μ : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    (μ.toOuterMeasure E).toReal = ∑ a : α, (μ a).toReal * if a ∈ E then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ne_top_of_le_ne_top (μ.apply_ne_top a)
      (Set.indicator_le_self E (⇑μ) a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ E <;> simp [ha]

private lemma walk_dist_getVert_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (p : G.Walk u v) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction p with
  | nil =>
    intro i j hij hj
    simp only [SimpleGraph.Walk.length_nil] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp
  | @cons a b c hab p' ih =>
    intro i j hij hj
    simp only [SimpleGraph.Walk.length_cons] at hj
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
          Nat.sub_zero]
        have h1 : G.dist a b ≤ 1 :=
          SimpleGraph.dist_le (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
        have h2 : G.dist b (p'.getVert j') ≤ j' := by
          simpa using ih (Nat.zero_le j') (by omega)
        have htri : G.dist a (p'.getVert j') ≤ G.dist a b + G.dist b (p'.getVert j') :=
          hconn.dist_triangle
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact ih (by omega) (by omega)

/-- Under `LargeDiamRegime`, a single coarse shift draw `g ~ geomShiftTruncPMF M βCoarse TCoarse`
satisfies `∀ x₀ y : V, distW G (p.vertexWeight G M g) x₀ y ≤ (p.C1 + 1) * D` with failure
probability at most `n ^ (-(c + 8))`. -/
theorem coarseDistW_whp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (hD : G.diam = D) :
    let p := mkCompeteParams n D α c sBound
    ((geomShiftTruncPMF M p.βCoarse p.TCoarse).toOuterMeasure
      {g | ¬ ∀ x₀ y : V,
        distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤ (p.C1 + 1) * (D : ℝ)}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 8)) := by
  classical
  intro p
  let μ := geomShiftTruncPMF M p.βCoarse p.TCoarse
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hCBg_le : p.CBg ≤ (D : ℝ) ^ (0.01 : ℝ) := (largeDiam_CBg_ΔPipe_ROuter_le (α := α) h).1
  have hC1_nn : 0 ≤ p.C1 := by rw [CompeteParams.C1_eq]; positivity
  have hCBg_nn : 0 ≤ p.CBg := by rw [CompeteParams.CBg_eq]; positivity
  have hw0 : ∀ g : M → Fin (p.TCoarse + 1), ∀ v : V,
      0 ≤ p.vertexWeight G M (fun w ↦ (g w).1) v := fun g v ↦ by
    rw [CompeteParams.vertexWeight_eq]; split_ifs <;> assumption
  have hw_le_CBg : ∀ g : M → Fin (p.TCoarse + 1), ∀ v : V,
      p.vertexWeight G M (fun w ↦ (g w).1) v ≤ p.CBg := fun g v ↦ by
    rw [CompeteParams.vertexWeight_eq]; split_ifs
    · rw [CompeteParams.CBg_eq]
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (p.TBgWin + p.TStepMax))
        (Nat.cast_nonneg (α := ℝ) p.rBg)]
    · exact le_rfl
  have hstride_le : ((4 * p.TCoarse + 4 * p.ROuter + 7 : ℕ) : ℝ) ≤ (D : ℝ) ^ (0.51 : ℝ) :=
    (largeDiam_TCoarse_le (α := α) h).2
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    have h2 : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hu6000]
    have h4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
      have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
      nlinarith only [this, h2]
    exact h4.trans hu4
  -- Per-pair failure probability bound `≤ n ^ (-(c + 10))`:
  have hpair : ∀ x₀ y : V,
      (μ.toOuterMeasure
        {g | ¬ distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤
          (p.C1 + 1) * (D : ℝ)}).toReal ≤ (n : ℝ) ^ (-((c : ℝ) + 10)) := by
    intro x₀ y
    have : Nonempty V := ⟨x₀⟩
    have hd_le_D : G.dist x₀ y ≤ D := by
      rw [← hD]
      have hed := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
      have h1 : G.edist x₀ y ≤ G.ediam := G.edist_le_ediam
      rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hed] at h1
      have hfin : G.edist x₀ y ≠ ⊤ := ne_top_of_le_ne_top hed G.edist_le_ediam
      rw [← ENat.natCast_toNat hfin] at h1
      exact ENat.natCast_le_natCast.mp h1
    by_cases hshort : (G.dist x₀ y : ℝ) ≤ (D : ℝ) ^ (0.9 : ℝ)
    · -- Short pair: deterministic bound `distW ≤ CBg * d ≤ D ^ 0.91 ≤ (C1 + 1) * D`!
      have hdet : ∀ g : M → Fin (p.TCoarse + 1),
          distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤ (p.C1 + 1) * (D : ℝ) := by
        intro g
        have h1 := distW_le_mul_dist hconn (hw0 g) (hw_le_CBg g) x₀ y
        have h2 : p.CBg * (G.dist x₀ y : ℝ) ≤ (D : ℝ) ^ (0.91 : ℝ) := by
          have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.9 : ℝ) = (D : ℝ) ^ (0.91 : ℝ) := by
            rw [← Real.rpow_add hDpos]; norm_num
          exact (mul_le_mul hCBg_le hshort (Nat.cast_nonneg _)
            (by positivity)).trans (le_of_eq hmul)
        have h91 : (D : ℝ) ^ (0.91 : ℝ) ≤ (D : ℝ) := by
          calc (D : ℝ) ^ (0.91 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
            _ = (D : ℝ) := Real.rpow_one _
        nlinarith only [h1, h2, h91, hC1_nn, hDpos]
      have hempty : {g : M → Fin (p.TCoarse + 1) |
          ¬ distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤
            (p.C1 + 1) * (D : ℝ)} = ∅ := by
        ext g; simp [hdet g]
      rw [hempty]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · -- Long pair (`D ^ 0.9 < d ≤ D`): split shortest path into `S_stride` disjoint-ball classes!
      have hd_gt : (D : ℝ) ^ (0.9 : ℝ) < (G.dist x₀ y : ℝ) := lt_of_not_ge hshort
      obtain ⟨wpath, hwlen⟩ := hconn.exists_walk_length_eq_dist x₀ y
      let d := G.dist x₀ y
      let S : ℕ := 4 * p.TCoarse + 4 * p.ROuter + 7
      have hS_pos : 0 < S := by dsimp [S]; omega
      have hgeodesic : ∀ i j, i ≤ d → j ≤ d →
          G.dist (wpath.getVert i) (wpath.getVert j) = max i j - min i j := by
        intro i j hi hj
        have hsym : ∀ a b, a ≤ b → b ≤ d → G.dist (wpath.getVert a) (wpath.getVert b) = b - a := by
          intro a b hab hbd
          have h1 : G.dist x₀ (wpath.getVert a) ≤ a := by
            have := walk_dist_getVert_le hconn wpath (Nat.zero_le a) (by omega)
            simpa using this
          have h2 : G.dist (wpath.getVert a) (wpath.getVert b) ≤ b - a :=
            walk_dist_getVert_le hconn wpath hab (by omega)
          have h3 : G.dist (wpath.getVert b) y ≤ d - b := by
            have := walk_dist_getVert_le hconn wpath (i := b) (j := wpath.length)
              (by omega) le_rfl
            rw [SimpleGraph.Walk.getVert_length, hwlen] at this
            exact this
          have htri1 : G.dist x₀ y ≤ G.dist x₀ (wpath.getVert a) + G.dist (wpath.getVert a) y :=
            hconn.dist_triangle
          have htri2 : G.dist (wpath.getVert a) y ≤
              G.dist (wpath.getVert a) (wpath.getVert b) + G.dist (wpath.getVert b) y :=
            hconn.dist_triangle
          change d ≤ _ at htri1
          omega
        rcases le_total i j with hij | hji
        · rw [max_eq_right hij, min_eq_left hij]; exact hsym i j hij hj
        · rw [SimpleGraph.dist_comm, max_eq_left hji, min_eq_right hji]; exact hsym j i hji hi
      -- Residue classes `r : Fin S`: `m r = (d + S - 1 - r) / S` counts `{k | r + k * S < d}`.
      let m (r : Fin S) : ℕ := (d - r.1 + S - 1) / S
      have hm_lt : ∀ (r : Fin S) (k : Fin (m r)), r.1 + k.1 * S < d := fun r k ↦ by
        have hk : k.1 < (d - r.1 + S - 1) / S := k.2
        have hmul : k.1 * S + S ≤ (d - r.1 + S - 1) := by
          rw [← Nat.add_one_mul]
          have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hk)
          exact this.trans (Nat.div_mul_le_self _ S)
        have hdr : r.1 < d := by
          have hSr : (S : ℝ) ≤ (D : ℝ) ^ (0.51 : ℝ) := hstride_le
          have h51 : (D : ℝ) ^ (0.51 : ℝ) ≤ (D : ℝ) ^ (0.9 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          have hrS : (r.1 : ℝ) < (S : ℝ) := by exact_mod_cast r.2
          exact_mod_cast (hrS.trans_le (hSr.trans h51)).trans hd_gt
        omega
      have hm_ge : ∀ r : Fin S, (D : ℝ) ^ (0.38 : ℝ) ≤ (m r : ℝ) := fun r ↦ by
        have h1 : d / S - 1 ≤ m r := by
          have hrS : r.1 < S := r.2
          have h3 : (d / S - 1) * S ≤ d - r.1 + S - 1 := by
            by_cases h0 : 1 ≤ d / S
            · have := Nat.div_mul_le_self d S
              rw [Nat.sub_mul, one_mul]
              omega
            · have : d / S - 1 = 0 := by omega
              simp [this]
          exact (Nat.le_div_iff_mul_le hS_pos).mpr h3
        have h1R : (d : ℝ) / (S : ℝ) - 2 ≤ (m r : ℝ) := by
          have hmod : (d : ℝ) ≤ ((d / S : ℕ) : ℝ) * (S : ℝ) + (S : ℝ) := by
            have hda := Nat.div_add_mod d S
            have hlt := Nat.mod_lt d hS_pos
            rw [mul_comm] at hda
            have : d ≤ (d / S) * S + S := by omega
            exact_mod_cast this
          have hdiv : (d : ℝ) / (S : ℝ) - 1 ≤ ((d / S : ℕ) : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
            linarith only [hmod]
          have hnat : ((d / S : ℕ) : ℝ) - 1 ≤ (m r : ℝ) := by
            have hcast : ((d / S - 1 : ℕ) : ℝ) ≤ (m r : ℝ) := by exact_mod_cast h1
            by_cases h0 : 1 ≤ d / S
            · rw [Nat.cast_sub h0, Nat.cast_one] at hcast; exact hcast
            · have h0' : d / S = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
              simp only [h0', Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) (m r)]
          linarith only [hdiv, hnat]
        have hquo : (D : ℝ) ^ (0.39 : ℝ) ≤ (d : ℝ) / (S : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : (D : ℝ) ^ (0.39 : ℝ) * (D : ℝ) ^ (0.51 : ℝ) = (D : ℝ) ^ (0.9 : ℝ) := by
            rw [← Real.rpow_add hDpos]; norm_num
          have hle : (D : ℝ) ^ (0.39 : ℝ) * (S : ℝ) ≤ (D : ℝ) ^ (0.9 : ℝ) :=
            (mul_le_mul_of_nonneg_left hstride_le (by positivity)).trans (le_of_eq hmul)
          linarith only [hle, hd_gt]
        have hdiff : (D : ℝ) ^ (0.38 : ℝ) + 2 ≤ (D : ℝ) ^ (0.39 : ℝ) := by
          have hmul : (D : ℝ) ^ (0.38 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) = (D : ℝ) ^ (0.39 : ℝ) := by
            rw [← Real.rpow_add hDpos]; norm_num
          have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.38 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
          nlinarith only [hmul, hD001, hge1]
        linarith only [h1R, hquo, hdiff]
      let pts (r : Fin S) (k : Fin (m r)) : V := wpath.getVert (r.1 + k.1 * S)
      let badR (r : Fin S) : Set (M → Fin (p.TCoarse + 1)) :=
        {g | 2 * ((m r : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) ≤
          ∑ k : Fin (m r), if ¬ HasClusterGap G M (fun w ↦ (g w).1) (pts r k) p.ROuter then
            (1 : ℝ) else 0}
      have hbadR_le : ∀ r : Fin S,
          (μ.toOuterMeasure (badR r)).toReal ≤ (n : ℝ) ^ (-((c : ℝ) + 12)) := by
        intro r
        have hch := coarse_boundary_subseq_chernoff hconn hM (β := p.βCoarse)
          (p_bad := (D : ℝ) ^ (-(0.1 : ℝ))) (δ := 1) (by norm_num) (by norm_num)
          (T := p.TCoarse) (r := p.ROuter) (pts r)
          (fun k₁ k₂ hne ↦ by
            have h1 := hm_lt r k₁
            have h2 := hm_lt r k₂
            rw [hgeodesic _ _ (le_of_lt h1) (le_of_lt h2)]
            have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have hle : r.1 + k₁.1 * S ≤ r.1 + k₂.1 * S := by nlinarith
              rw [max_eq_right hle, min_eq_left hle]
              have hsub_eq : r.1 + k₂.1 * S - (r.1 + k₁.1 * S) = (k₂.1 - k₁.1) * S := by
                rw [Nat.add_sub_add_left, ← Nat.sub_mul]
              have hS_step : S ≤ (k₂.1 - k₁.1) * S := by
                have : 1 ≤ k₂.1 - k₁.1 := by omega
                nlinarith
              rw [hsub_eq]
              exact lt_of_lt_of_le (by dsimp [S]; omega) hS_step
            · have hle : r.1 + k₂.1 * S ≤ r.1 + k₁.1 * S := by nlinarith
              rw [max_eq_left hle, min_eq_right hle]
              have hsub_eq : r.1 + k₁.1 * S - (r.1 + k₂.1 * S) = (k₁.1 - k₂.1) * S := by
                rw [Nat.add_sub_add_left, ← Nat.sub_mul]
              have hS_step : S ≤ (k₁.1 - k₂.1) * S := by
                have : 1 ≤ k₁.1 - k₂.1 := by omega
                nlinarith
              rw [hsub_eq]
              exact lt_of_lt_of_le (by dsimp [S]; omega) hS_step)
          (fun k ↦ largeDiam_coarse_bad_prob_le hM h (by omega) (pts r k))
        have h2eq : (1 + 1 : ℝ) * ((m r : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) =
            2 * ((m r : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) := by ring
        rw [h2eq] at hch
        refine hch.trans ?_
        have hmr := hm_ge r
        have hprod : (D : ℝ) ^ (0.28 : ℝ) ≤ (m r : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ)) := by
          have hmul : (D : ℝ) ^ (0.38 : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ)) = (D : ℝ) ^ (0.28 : ℝ) := by
            rw [← Real.rpow_add hDpos]; norm_num
          exact (le_of_eq hmul.symm).trans (mul_le_mul_of_nonneg_right hmr (by positivity))
        have hu1 : (uBase n c : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
          (le_self_pow₀ hu1 (by omega)).trans hu4
        have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
          rw [mkCompeteParams_cIn, mkCompeteParams_L, uBase_eq]; push_cast; ring
        have h3_le : 3 * (((c : ℝ) + 12) * ((Nat.clog 2 n + 2 : ℕ) : ℝ)) ≤
          (D : ℝ) ^ (0.28 : ℝ) := by
          have h01_28 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.28 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          have hc_eq : (p.cIn : ℝ) = (c : ℝ) + 12 := by
            rw [mkCompeteParams_cIn]; push_cast; ring
          have hpL_eq : (p.L : ℝ) = ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
            rw [mkCompeteParams_L]
          nlinarith only [hL_u, hu1, h01_28, hc_eq, hpL_eq,
            Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n + 2)]
        calc Real.exp (-(1 ^ 2 / 3) * ((m r : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))))
            ≤ Real.exp (-((c : ℝ) + 12) * ((Nat.clog 2 n + 2 : ℕ) : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_; linarith only [hprod, h3_le]
          _ ≤ (n : ℝ) ^ (-((c : ℝ) + 12)) :=
              exp_neg_mul_L_le_rpow hn (k := (c : ℝ) + 12) (by positivity)
      -- If no residue class `r` is in `badR r`, then `walkWeight wpath ≤ (C1 + 1) * D`!
      have hsub : {g | ¬ distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤
            (p.C1 + 1) * (D : ℝ)} ⊆ ⋃ r ∈ (Finset.univ : Finset (Fin S)), badR r := by
        intro g hnot
        by_contra hno
        simp only [Set.mem_iUnion, Finset.mem_univ, not_exists] at hno
        apply hnot
        have hle_w := distW_le_walkWeight hconn (hw0 g) wpath
        rw [walkWeight_eq_sum_getVert, hwlen] at hle_w
        -- Bound `∑ i < d, vertexWeight (wpath.getVert i)` via residue decomposition:
        let ind (i : ℕ) : ℝ :=
          if ¬ HasClusterGap G M (fun w ↦ (g w).1) (wpath.getVert i) p.ROuter then 1 else 0
        have hwt_pt : ∀ i ∈ Finset.range d,
            p.vertexWeight G M (fun w ↦ (g w).1) (wpath.getVert i) ≤ p.C1 + p.CBg * ind i := by
          intro i _
          rw [CompeteParams.vertexWeight_eq]
          dsimp only [ind]
          by_cases hg : HasClusterGap G M (fun w ↦ (g w).1) (wpath.getVert i) p.ROuter
          · simp [hg]
          · simp [hg]; linarith only [hC1_nn]
        have hsum_ind : (∑ i ∈ Finset.range d, ind i) =
            ∑ r : Fin S, ∑ k : Fin (m r), ind (r.1 + k.1 * S) := by
          let f : (Σ r : Fin S, Fin (m r)) → ℕ := fun p ↦ p.1.1 + p.2.1 * S
          have hbij : Finset.sum Finset.univ (fun x : Σ r : Fin S, Fin (m r) ↦ ind (f x)) =
              ∑ i ∈ Finset.range d, ind i := by
            refine Finset.sum_bij (fun x _ ↦ f x)
              (fun x _ ↦ Finset.mem_range.mpr (hm_lt x.1 x.2))
              (fun x₁ _ x₂ _ heq ↦ by
                have hmod : x₁.1.1 = x₂.1.1 := by
                  have h1 := congrArg (· % S) heq
                  simp only [f, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x₁.1.2,
                    Nat.mod_eq_of_lt x₂.1.2] at h1
                  exact h1
                have hr : x₁.1 = x₂.1 := Fin.ext hmod
                have hdiv : x₁.2.1 = x₂.2.1 := by
                  have h1 := congrArg (· / S) heq
                  simp only [f] at h1
                  rw [Nat.add_mul_div_right _ _ hS_pos, Nat.add_mul_div_right _ _ hS_pos,
                    Nat.div_eq_of_lt x₁.1.2, Nat.div_eq_of_lt x₂.1.2, zero_add, zero_add] at h1
                  exact h1
                cases x₁; cases x₂; simp only at hr hdiv; subst hr; congr 1; exact Fin.ext hdiv)
              (fun i hi ↦ by
                have hid : i < d := Finset.mem_range.mp hi
                let r : Fin S := ⟨i % S, Nat.mod_lt i hS_pos⟩
                have hk : i / S < m r := by
                  dsimp only [m, r]
                  have h1 : i / S * S + i % S = i := by rw [mul_comm]; exact Nat.div_add_mod i S
                  have h2 : (i / S + 1) * S ≤ d - i % S + S - 1 := by
                    rw [Nat.add_one_mul]; omega
                  have h3 := (Nat.le_div_iff_mul_le hS_pos).mpr h2
                  omega
                refine ⟨⟨r, ⟨i / S, hk⟩⟩, Finset.mem_univ _, ?_⟩
                dsimp only [f, r]; rw [mul_comm]; exact (Nat.mod_add_div i S))
              (fun _ _ ↦ rfl)
          rw [← hbij, Fintype.sum_sigma]
        have hsum_m : (∑ r : Fin S, (m r : ℝ)) = (d : ℝ) := by
          have hnat : (∑ r : Fin S, m r) = d := by
            let f : (Σ r : Fin S, Fin (m r)) → ℕ := fun p ↦ p.1.1 + p.2.1 * S
            have hbij : (∑ _x : Σ r : Fin S, Fin (m r), (1 : ℕ)) =
                ∑ _i ∈ Finset.range d, (1 : ℕ) := by
              refine Finset.sum_bij (fun x _ ↦ f x)
                (fun x _ ↦ Finset.mem_range.mpr (hm_lt x.1 x.2))
                (fun x₁ _ x₂ _ heq ↦ by
                  have hmod : x₁.1.1 = x₂.1.1 := by
                    have h1 := congrArg (· % S) heq
                    simp only [f, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x₁.1.2,
                      Nat.mod_eq_of_lt x₂.1.2] at h1
                    exact h1
                  have hr : x₁.1 = x₂.1 := Fin.ext hmod
                  have hdiv : x₁.2.1 = x₂.2.1 := by
                    have h1 := congrArg (· / S) heq
                    simp only [f] at h1
                    rw [Nat.add_mul_div_right _ _ hS_pos, Nat.add_mul_div_right _ _ hS_pos,
                      Nat.div_eq_of_lt x₁.1.2, Nat.div_eq_of_lt x₂.1.2, zero_add, zero_add] at h1
                    exact h1
                  cases x₁; cases x₂; simp only at hr hdiv; subst hr; congr 1; exact Fin.ext hdiv)
                (fun i hi ↦ by
                  have hid : i < d := Finset.mem_range.mp hi
                  let r : Fin S := ⟨i % S, Nat.mod_lt i hS_pos⟩
                  have hk : i / S < m r := by
                    dsimp only [m, r]
                    have h1 : i / S * S + i % S = i := by rw [mul_comm]; exact Nat.div_add_mod i S
                    have h2 : (i / S + 1) * S ≤ d - i % S + S - 1 := by
                      rw [Nat.add_one_mul]; omega
                    have h3 := (Nat.le_div_iff_mul_le hS_pos).mpr h2
                    omega
                  refine ⟨⟨r, ⟨i / S, hk⟩⟩, Finset.mem_univ _, ?_⟩
                  dsimp only [f, r]; rw [mul_comm]; exact (Nat.mod_add_div i S))
                (fun _ _ ↦ rfl)
            rw [Fintype.sum_sigma] at hbij
            simpa using hbij
          exact_mod_cast hnat
        have hbad_tot : (∑ i ∈ Finset.range d, ind i) ≤ 2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ)) := by
          rw [hsum_ind]
          calc ∑ r : Fin S, ∑ k : Fin (m r), ind (r.1 + k.1 * S)
              ≤ ∑ r : Fin S, 2 * ((m r : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) :=
                Finset.sum_le_sum fun r _ ↦ le_of_lt (lt_of_not_ge (hno r trivial))
            _ = ∑ r : Fin S, (2 * (m r : ℝ)) * (D : ℝ) ^ (-(0.1 : ℝ)) :=
                Finset.sum_congr rfl fun r _ ↦ by ring
            _ = (∑ r : Fin S, 2 * (m r : ℝ)) * (D : ℝ) ^ (-(0.1 : ℝ)) := (Finset.sum_mul ..).symm
            _ = 2 * (∑ r : Fin S, (m r : ℝ)) * (D : ℝ) ^ (-(0.1 : ℝ)) := by rw [← Finset.mul_sum]
            _ = 2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ)) := by rw [hsum_m]
        have hwt_sum : (∑ i ∈ Finset.range d,
            p.vertexWeight G M (fun w ↦ (g w).1) (wpath.getVert i)) ≤
            (d : ℝ) * p.C1 + p.CBg * (2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) := by
          calc ∑ i ∈ Finset.range d, p.vertexWeight G M (fun w ↦ (g w).1) (wpath.getVert i)
              ≤ ∑ i ∈ Finset.range d, (p.C1 + p.CBg * ind i) := Finset.sum_le_sum hwt_pt
            _ = (d : ℝ) * p.C1 + p.CBg * ∑ i ∈ Finset.range d, ind i := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← Finset.mul_sum]
            _ ≤ (d : ℝ) * p.C1 + p.CBg * (2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) := by
                gcongr
        have hd_leR : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd_le_D
        have hbg_term : p.CBg * (2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) ≤ (D : ℝ) := by
          have h1 : p.CBg * (2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) ≤
              2 * (D : ℝ) * (D : ℝ) ^ (-(0.09 : ℝ)) := by
            have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ)) =
              (D : ℝ) ^ (-(0.09 : ℝ)) := by
              rw [← Real.rpow_add hDpos]; norm_num
            calc p.CBg * (2 * (d : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ)))
                ≤ (D : ℝ) ^ (0.01 : ℝ) * (2 * (D : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) := by gcongr
              _ = 2 * (D : ℝ) * ((D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (-(0.1 : ℝ))) := by ring
              _ = 2 * (D : ℝ) * (D : ℝ) ^ (-(0.09 : ℝ)) := by rw [hmul]
          have h2 : 2 * (D : ℝ) ^ (-(0.09 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (le_of_lt hDpos), mul_inv_le_iff₀ (by positivity), one_mul]
            have h1' : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.09 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
            linarith only [hD001, h1']
          nlinarith only [h1, h2, hDpos]
        have hC1_term : (d : ℝ) * p.C1 ≤ p.C1 * (D : ℝ) := by
          nlinarith only [hd_leR, hC1_nn]
        linarith only [hle_w, hwt_sum, hbg_term, hC1_term]
      -- Union bound over `r : Fin S` (`S ≤ D ^ 0.51 ≤ n`):
      have hne_r : ∀ r : Fin S, μ.toOuterMeasure (badR r) ≠ ⊤ := fun r ↦
        pmf_toOuterMeasure_ne_top μ _
      have hsum_ne : (∑ r : Fin S, μ.toOuterMeasure (badR r)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun r _ ↦ hne_r r
      have hle_sum : (μ.toOuterMeasure
          {g | ¬ distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤
            (p.C1 + 1) * (D : ℝ)}).toReal ≤
          ∑ r : Fin S, (μ.toOuterMeasure (badR r)).toReal := by
        calc (μ.toOuterMeasure _).toReal
            ≤ (μ.toOuterMeasure (⋃ r ∈ (Finset.univ : Finset (Fin S)), badR r)).toReal :=
              ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _)
                (MeasureTheory.OuterMeasure.mono _ hsub)
          _ ≤ (∑ r : Fin S, μ.toOuterMeasure (badR r)).toReal :=
              ENNReal.toReal_mono hsum_ne (MeasureTheory.measure_biUnion_finset_le _ _)
          _ = ∑ r : Fin S, (μ.toOuterMeasure (badR r)).toReal :=
              ENNReal.toReal_sum fun r _ ↦ hne_r r
      have hS_le_n : (S : ℝ) ≤ (n : ℝ) := by
        have h51 : (D : ℝ) ^ (0.51 : ℝ) ≤ (D : ℝ) := by
          calc (D : ℝ) ^ (0.51 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
            _ = (D : ℝ) := Real.rpow_one _
        exact hstride_le.trans (h51.trans hD_le_n)
      calc (μ.toOuterMeasure _).toReal
          ≤ ∑ r : Fin S, (μ.toOuterMeasure (badR r)).toReal := hle_sum
        _ ≤ ∑ _r : Fin S, (n : ℝ) ^ (-((c : ℝ) + 12)) :=
            Finset.sum_le_sum fun r _ ↦ hbadR_le r
        _ = (S : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 12)) := by simp [nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 12)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hS_le_n (by positivity)
        _ = (n : ℝ) ^ (-((c : ℝ) + 11)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (-((c : ℝ) + 10)) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- Union bound over all `n ^ 2` pairs `(x₀, y) : V × V`:
  let BadPair (xy : V × V) : Set (M → Fin (p.TCoarse + 1)) :=
    {g | ¬ distW G (p.vertexWeight G M (fun w ↦ (g w).1)) xy.1 xy.2 ≤ (p.C1 + 1) * (D : ℝ)}
  have hsub_all :
      {g | ¬ ∀ x₀ y : V,
        distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤ (p.C1 + 1) * (D : ℝ)} ⊆
      ⋃ xy ∈ (Finset.univ : Finset (V × V)), BadPair xy := by
    intro g hnot
    push Not at hnot
    rcases hnot with ⟨x₀, y, hgt⟩
    exact Set.mem_biUnion (Finset.mem_univ (x₀, y)) (not_le.mpr hgt)
  have hne_p : ∀ xy : V × V, μ.toOuterMeasure (BadPair xy) ≠ ⊤ := fun xy ↦
    pmf_toOuterMeasure_ne_top μ _
  have hsum_ne : (∑ xy : V × V, μ.toOuterMeasure (BadPair xy)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun xy _ ↦ hne_p xy
  calc (μ.toOuterMeasure _).toReal
      ≤ (μ.toOuterMeasure (⋃ xy ∈ (Finset.univ : Finset (V × V)), BadPair xy)).toReal :=
        ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _)
          (MeasureTheory.OuterMeasure.mono _ hsub_all)
    _ ≤ (∑ xy : V × V, μ.toOuterMeasure (BadPair xy)).toReal :=
        ENNReal.toReal_mono hsum_ne (MeasureTheory.measure_biUnion_finset_le _ _)
    _ = ∑ xy : V × V, (μ.toOuterMeasure (BadPair xy)).toReal :=
        ENNReal.toReal_sum fun xy _ ↦ hne_p xy
    _ ≤ ∑ _xy : V × V, (n : ℝ) ^ (-((c : ℝ) + 10)) :=
        Finset.sum_le_sum fun xy _ ↦ hpair xy.1 xy.2
    _ = ((Fintype.card (V × V) : ℕ) : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 10)) := by
        simp [nsmul_eq_mul]
    _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 10)) := by
        rw [Fintype.card_prod, hcardV, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        push_cast; ring
    _ = (n : ℝ) ^ (-((c : ℝ) + 8)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- Good fine scales for a vertex `v` under `thm_cprop_geom_of_mis`: those `j ∈ scaleRange D`
whose expected cluster distance is at most `24610 * lamAlpha * 2 ^ j`. -/
noncomputable def fineGoodScales {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (p : CompeteParams) (v : V) : Finset ℕ := by
  classical
  exact (scaleRange p.D).filter fun j ↦
    (∑ g : M → Fin (p.TFine j + 1),
      (geomShiftTruncPMF M (CompeteParams.βFine j) (p.TFine j) g).toReal *
        geomClusterMaxDist G M (p.TFine j) v g) ≤
      24610 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j

theorem fineGoodScales_subset {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (p : CompeteParams) (v : V) :
    fineGoodScales G M p v ⊆ scaleRange p.D := by
  classical
  exact Finset.filter_subset _ _

/-- Under `LargeDiamRegime` and `G.indepNum ≤ α`, at least `0.77` of scales in `scaleRange D`
belong to `fineGoodScales G M p v`. -/
theorem fineGoodScales_card_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (hD : G.diam = D) (hα : G.indepNum ≤ α) (v : V) :
    let p := mkCompeteParams n D α c sBound
    (0.77 : ℝ) * ((scaleRange D).card : ℝ) ≤ ((fineGoodScales G M p v).card : ℝ) := by
  classical
  intro p
  have hD1024 := largeDiam_D_ge_1024 h
  have htails := largeDiam_fine_gap_and_tails (α := α) hM h (by omega)
  have hcprop := thm_cprop_geom_of_mis hconn (hD ▸ hD1024) hM p.TFine
    (fun j hj ↦ htails.1 j (hD ▸ hj))
    (fun j hj ↦ htails.2.1 j (hD ▸ hj))
    (fun j hj ↦ htails.2.2.1 j (hD ▸ hj)) v
  rw [hD] at hcprop
  have hlog_le : Real.logb (D : ℝ) (G.indepNum : ℝ) ≤ (p.lamAlpha : ℝ) := by
    have hind_le_n : G.indepNum ≤ n := by
      obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      rw [← hS.card_eq, ← hcardV]
      exact Finset.card_le_univ S
    have hind_le_eff : G.indepNum ≤ p.αEff := by
      rw [mkCompeteParams_αEff]; exact le_min hα hind_le_n
    have hD_gt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
    have h1 : Real.logb (D : ℝ) (G.indepNum : ℝ) ≤ Real.logb (D : ℝ) (p.αEff : ℝ) := by
      by_cases h0 : G.indepNum = 0
      · simp only [h0, Nat.cast_zero, Real.logb_zero]
        by_cases h0' : p.αEff = 0
        · simp [h0']
        · exact Real.logb_nonneg hD_gt1 (by exact_mod_cast Nat.pos_of_ne_zero h0')
      · exact Real.logb_le_logb_of_le hD_gt1 (by exact_mod_cast Nat.pos_of_ne_zero h0)
          (by exact_mod_cast hind_le_eff)
    have h2 : Real.logb (D : ℝ) (p.αEff : ℝ) ≤ (p.lamAlpha : ℝ) := by
      have hceil : Real.logb (D : ℝ) (p.αEff : ℝ) ≤
          (Nat.ceil (Real.logb (D : ℝ) (p.αEff : ℝ)) : ℝ) := Nat.le_ceil _
      have hmax : (Nat.ceil (Real.logb (D : ℝ) (p.αEff : ℝ)) : ℝ) ≤ (p.lamAlpha : ℝ) := by
        rw [mkCompeteParams_lamAlpha, mkCompeteParams_αEff]
        exact_mod_cast le_max_right 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)))
      exact hceil.trans hmax
    exact h1.trans h2
  have hsub :
      (scaleRange D).filter (fun j : ℕ ↦
        (∑ g : M → Fin (p.TFine j + 1),
          (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (p.TFine j) g).toReal *
            geomClusterMaxDist G M (p.TFine j) v g) ≤
          24610 * Real.logb (D : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))) ⊆
      fineGoodScales G M p v := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hle⟩
    refine Finset.mem_filter.mpr ⟨by rw [mkCompeteParams_D]; exact hjS, ?_⟩
    rw [CompeteParams.βFine_eq]
    have hdiv : 24610 * Real.logb (D : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) =
        24610 * Real.logb (D : ℝ) (G.indepNum : ℝ) * (2 : ℝ) ^ j := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_inv_eq_mul]
    rw [hdiv] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (by positivity))
  have hcard_le :
      (((scaleRange D).filter (fun j : ℕ ↦
        (∑ g : M → Fin (p.TFine j + 1),
          (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (p.TFine j) g).toReal *
            geomClusterMaxDist G M (p.TFine j) v g) ≤
          24610 * Real.logb (D : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))))).card : ℝ) ≤
      ((fineGoodScales G M p v).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hSpos : (0 : ℝ) < ((scaleRange D).card : ℝ) := by
    exact_mod_cast (scaleRange_nonempty_of_largeDiam h).card_pos
  have hmul := (le_div_iff₀ hSpos).mp hcprop
  linarith only [hmul, hcard_le]

/-- Under `LargeDiamRegime`, for any vertex `v` and good scale `j ∈ fineGoodScales G M p v`,
at least `p.K_fine / 2` out of `p.K_fine` independent fine clusterings simultaneously satisfy
`HasClusterGap ... (rFine j)` and `geomClusterMaxDist ≤ 100000 * p.lamAlpha * 2 ^ j`, with
failure probability at most `n ^ (-(c + 10))`. -/
theorem finePoolGood_whp {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (v : V) {j : ℕ}
    (hj : j ∈ fineGoodScales G M (mkCompeteParams n D α c sBound) v) :
    let p := mkCompeteParams n D α c sBound
    ((Cslib.Probability.PMF.pi fun _ : Fin p.K_fine ↦
        geomShiftTruncPMF M (CompeteParams.βFine j) (p.TFine j)).toOuterMeasure
      (by classical
        exact {gs | ((Finset.univ.filter fun k : Fin p.K_fine ↦
          HasClusterGap G M (fun w ↦ (gs k w).1) v (CompeteParams.rFine j) ∧
          geomClusterMaxDist G M (p.TFine j) v (gs k) ≤
            100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ) < (p.K_fine : ℝ) / 2})).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 10)) := by
  classical
  intro p
  rcases Finset.mem_filter.mp hj with ⟨hjS, hExp⟩
  rw [mkCompeteParams_D] at hjS
  let μ := geomShiftTruncPMF M (CompeteParams.βFine j) (p.TFine j)
  let Good (g : M → Fin (p.TFine j + 1)) : Prop :=
    HasClusterGap G M (fun w ↦ (g w).1) v (CompeteParams.rFine j) ∧
    geomClusterMaxDist G M (p.TFine j) v g ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j
  -- Markov's inequality: `ℙ(geomClusterMaxDist > 100000 * lamAlpha * 2 ^ j) ≤ 0.25`.
  have hmarkov : (μ.toOuterMeasure {g | ¬ geomClusterMaxDist G M (p.TFine j) v g ≤
      100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j}).toReal ≤ (0.25 : ℝ) := by
    let thr : ℝ := 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j
    have hlam1 : (1 : ℝ) ≤ (p.lamAlpha : ℝ) := by
      rw [mkCompeteParams_lamAlpha]; exact_mod_cast le_max_left 1 _
    have hthr_pos : 0 < thr := by dsimp [thr]; positivity
    have hsum_le : thr * (μ.toOuterMeasure {g | ¬ geomClusterMaxDist G M (p.TFine j) v g ≤
      thr}).toReal ≤
        ∑ g : M → Fin (p.TFine j + 1), (μ g).toReal * geomClusterMaxDist G M (p.TFine j) v g := by
      rw [pmf_toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have hnn : 0 ≤ geomClusterMaxDist G M (p.TFine j) v g :=
        geomClusterMaxDist_nonneg G M (p.TFine j) v g
      by_cases hgt : ¬ geomClusterMaxDist G M (p.TFine j) v g ≤ thr
      · have hmem : g ∈ {g | ¬ geomClusterMaxDist G M (p.TFine j) v g ≤ thr} := hgt
        simp only [hmem, ↓reduceIte, mul_one]
        have hlt : thr < geomClusterMaxDist G M (p.TFine j) v g := lt_of_not_ge hgt
        nlinarith only [hlt, ENNReal.toReal_nonneg (a := μ g)]
      · have hnm : g ∉ {g | ¬ geomClusterMaxDist G M (p.TFine j) v g ≤ thr} := hgt
        simp only [hnm, ↓reduceIte, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg hnn
    have h1 : thr * (μ.toOuterMeasure {g | ¬ geomClusterMaxDist G M (p.TFine j) v g ≤ thr}).toReal ≤
        0.25 * thr := by
      have h2 : 24610 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j ≤ 0.25 * thr := by
        dsimp only [thr]; nlinarith only [hlam1, show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
      exact hsum_le.trans (hExp.trans h2)
    nlinarith only [h1, hthr_pos]
  -- Gap probability ≥ 0.85 from `largeDiam_fine_gap_and_tails`:
  have hgap : (0.85 : ℝ) ≤ (μ.toOuterMeasure
      {g | HasClusterGap G M (fun w ↦ (g w).1) v (CompeteParams.rFine j)}).toReal :=
    (largeDiam_fine_gap_and_tails (α := α) hM h (by omega)).2.2.2 j hjS v
  -- Combine into `ℙ(Good) ≥ 0.60`:
  have hgood_ge : (0.60 : ℝ) ≤ (μ.toOuterMeasure {g | Good g}).toReal := by
    let E1 : Set (M → Fin (p.TFine j + 1)) :=
      {g | HasClusterGap G M (fun w ↦ (g w).1) v (CompeteParams.rFine j)}
    let E2 : Set (M → Fin (p.TFine j + 1)) :=
      {g | geomClusterMaxDist G M (p.TFine j) v g ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j}
    have hcompl : ∀ E : Set (M → Fin (p.TFine j + 1)),
        (μ.toOuterMeasure E).toReal + (μ.toOuterMeasure Eᶜ).toReal = 1 := fun E ↦ by
      have hadd : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        have hpt : ∀ g, E.indicator (⇑μ) g + Eᶜ.indicator (⇑μ) g = μ g := fun g ↦ by
          by_cases hg : g ∈ E <;> simp [hg]
        simp_rw [hpt]; exact μ.tsum_coe
      have htr := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ E)
        (pmf_toOuterMeasure_ne_top μ Eᶜ), ENNReal.toReal_one] at htr
      exact htr
    have hsub_c : ({g | Good g} : Set _)ᶜ ⊆ E1ᶜ ∪ E2ᶜ := by
      intro g hnot
      by_cases h1 : g ∈ E1
      · right; intro h2; exact hnot ⟨h1, h2⟩
      · left; exact h1
    have hunion : (μ.toOuterMeasure ({g | Good g} : Set _)ᶜ).toReal ≤
        (μ.toOuterMeasure E1ᶜ).toReal + (μ.toOuterMeasure E2ᶜ).toReal := by
      have hle : μ.toOuterMeasure ({g | Good g} : Set _)ᶜ ≤
          μ.toOuterMeasure E1ᶜ + μ.toOuterMeasure E2ᶜ := by
        refine (MeasureTheory.OuterMeasure.mono _ hsub_c).trans ?_
        change μ.toOuterMeasure (E1ᶜ ∪ E2ᶜ) ≤ μ.toOuterMeasure E1ᶜ + μ.toOuterMeasure E2ᶜ
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        refine tsum_le_tsum fun g ↦ ?_
        by_cases h1 : g ∈ E1ᶜ <;> by_cases h2 : g ∈ E2ᶜ <;> simp [h1, h2]
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top μ _,
          pmf_toOuterMeasure_ne_top μ _⟩) hle
      rwa [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ _)
        (pmf_toOuterMeasure_ne_top μ _)] at htr
    have hE1c := hcompl E1
    have hGc := hcompl {g | Good g}
    have hE2c : E2ᶜ = {g | ¬ geomClusterMaxDist G M (p.TFine j) v g ≤
        100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j} := rfl
    rw [hE2c] at hunion
    linarith only [hgap, hmarkov, hE1c, hGc, hunion]
  -- Apply Hoeffding (`pi_sum_le_mean_sub_card_mul`) with `γ = 0.1`:
  let score (_ : Fin p.K_fine) (g : M → Fin (p.TFine j + 1)) : ℝ := if Good g then 1 else 0
  have hmean_k : ∀ k : Fin p.K_fine,
      (0.60 : ℝ) ≤ ∑ g : M → Fin (p.TFine j + 1), (μ g).toReal * score k g := fun k ↦ by
    have h1 : (∑ g : M → Fin (p.TFine j + 1), (μ g).toReal * score k g) =
        (μ.toOuterMeasure {g | Good g}).toReal := by
      rw [pmf_toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun g _ ↦ by by_cases hg : Good g <;> simp [score, hg]
    rw [h1]; exact hgood_ge
  have hmean_tot : (0.60 : ℝ) * (p.K_fine : ℝ) ≤
      ∑ k : Fin p.K_fine, ∑ g : M → Fin (p.TFine j + 1), (μ g).toReal * score k g := by
    calc (0.60 : ℝ) * (p.K_fine : ℝ)
        = ∑ _k : Fin p.K_fine, (0.60 : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin p.K_fine, ∑ g : M → Fin (p.TFine j + 1), (μ g).toReal * score k g :=
          Finset.sum_le_sum fun k _ ↦ hmean_k k
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin p.K_fine ↦ μ) score
    (fun _ g _ ↦ by dsimp only [score]; split_ifs <;> simp)
    (γ := (0.1 : ℝ)) (by norm_num)
  have hsub :
      {gs : Fin p.K_fine → M → Fin (p.TFine j + 1) |
        ((Finset.univ.filter fun k : Fin p.K_fine ↦ Good (gs k)).card : ℝ) <
          (p.K_fine : ℝ) / 2} ⊆
      {gs | ∑ k : Fin p.K_fine, score k (gs k) ≤
        (∑ k : Fin p.K_fine, ∑ g : M → Fin (p.TFine j + 1), (μ g).toReal * score k g) -
          (Fintype.card (Fin p.K_fine) : ℝ) * (0.1 : ℝ)} := by
    intro gs hlt
    change ((Finset.univ.filter fun k : Fin p.K_fine ↦ Good (gs k)).card : ℝ) <
      (p.K_fine : ℝ) / 2 at hlt
    change ∑ k : Fin p.K_fine, score k (gs k) ≤ _
    have hsum_eq : (∑ k : Fin p.K_fine, score k (gs k)) =
        ((Finset.univ.filter fun k : Fin p.K_fine ↦ Good (gs k)).card : ℝ) := by
      simp [score]
    rw [hsum_eq, Fintype.card_fin]
    linarith only [hlt, hmean_tot]
  have hmono :
      ((Cslib.Probability.PMF.pi fun _ : Fin p.K_fine ↦ μ).toOuterMeasure
        {gs | ((Finset.univ.filter fun k : Fin p.K_fine ↦ Good (gs k)).card : ℝ) <
          (p.K_fine : ℝ) / 2}).toReal ≤
      Real.exp (-2 * (Fintype.card (Fin p.K_fine) : ℝ) * (0.1 : ℝ) ^ 2) :=
    (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)).trans hhoeff
  refine hmono.trans ?_
  rw [Fintype.card_fin]
  have hKf_lo : (D : ℝ) ^ (0.2 : ℝ) ≤ (p.K_fine : ℝ) := by
    rw [mkCompeteParams_K_fine]; exact Nat.le_ceil _
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    rw [mkCompeteParams_cIn, mkCompeteParams_L, uBase_eq]; push_cast; ring
  have h2_le : ((c : ℝ) + 10) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) ≤
      2 * (p.K_fine : ℝ) * (0.1 : ℝ) ^ 2 := by
    have hu1 : (uBase n c : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
      (le_self_pow₀ (by linarith only [hu6000]) (by omega)).trans hu4
    have h01_2 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hc_eq : (p.cIn : ℝ) = (c : ℝ) + 12 := by
      rw [mkCompeteParams_cIn]; push_cast; ring
    have hpL_eq : (p.L : ℝ) = ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [mkCompeteParams_L]
    nlinarith only [hL_u, hu1, h01_2, hKf_lo, hc_eq, hpL_eq,
      Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n + 2)]
  calc Real.exp (-2 * (p.K_fine : ℝ) * (0.1 : ℝ) ^ 2)
      ≤ Real.exp (-((c : ℝ) + 10) * ((Nat.clog 2 n + 2 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_; linarith only [h2_le]
    _ ≤ (n : ℝ) ^ (-((c : ℝ) + 10)) :=
        exp_neg_mul_L_le_rpow h.hn (k := (c : ℝ) + 10) (by positivity)

/-- Under `LargeDiamRegime`, across `p.K_bg` independent background shift draws, every vertex `v`
and every cyclic `p.K_win`-window hits `HasClusterGap ... p.rBg` with failure probability at most
`n ^ (-(c + 8))`. -/
theorem bgPoolGood_whp {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (hKbg : 0 < (mkCompeteParams n D α c sBound).K_bg) :
    let p := mkCompeteParams n D α c sBound
    ((Cslib.Probability.PMF.pi fun _ : Fin p.K_bg ↦
        geomShiftTruncPMF M p.βBg p.TBg).toOuterMeasure
      {gs | ¬ ∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
        HasClusterGap G M (fun w ↦ (gs ⟨(start.1 + off.1) % p.K_bg,
          Nat.mod_lt _ hKbg⟩ w).1) v p.rBg}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 8)) := by
  classical
  intro p
  let μ := geomShiftTruncPMF M p.βBg p.TBg
  let μPi := Cslib.Probability.PMF.pi fun _ : Fin p.K_bg ↦ μ
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    rw [mkCompeteParams_cIn, mkCompeteParams_L, uBase_eq]; push_cast; ring
  have hKwin_le_Kbg : p.K_win ≤ p.K_bg := by
    have hKbg_lo : (D : ℝ) ^ (0.2 : ℝ) ≤ (p.K_bg : ℝ) := by
      rw [mkCompeteParams_K_bg]; exact Nat.le_ceil _
    have hKwin_u : (p.K_win : ℝ) ≤ (uBase n c : ℝ) := by
      have hpKw : (p.K_win : ℝ) = 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
        rw [mkCompeteParams_K_win, mkCompeteParams_cIn, mkCompeteParams_L]; push_cast; ring
      have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by
        rw [mkCompeteParams_L]; exact_mod_cast Nat.le_add_left 2 (Nat.clog 2 n)
      have hc0 : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
      nlinarith only [hpKw, hL_u, hpL, hc0]
    have hu1 : (uBase n c : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
      (le_self_pow₀ (by linarith only [hu6000]) (by omega)).trans hu4
    have h01_2 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    exact_mod_cast (hKwin_u.trans hu1).trans (h01_2.trans hKbg_lo)
  have hKbg_le_n : (p.K_bg : ℝ) ≤ (n : ℝ) := by
    have hlt : (p.K_bg : ℝ) < (D : ℝ) ^ (0.2 : ℝ) + 1 := by
      rw [mkCompeteParams_K_bg]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (D : ℝ) ^ (0.2 : ℝ) + 1 ≤ (D : ℝ) := by
      have h02 : (D : ℝ) ^ (0.2 : ℝ) ≤ (D : ℝ) / 2 := by
        have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
        have hmul : (D : ℝ) ^ (0.2 : ℝ) * (D : ℝ) ^ (0.8 : ℝ) = (D : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        have h2' : (2 : ℝ) ≤ (D : ℝ) ^ (0.8 : ℝ) := by
          have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.8 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          have hu1 : (uBase n c : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
            (le_self_pow₀ (by linarith only [hu6000]) (by omega)).trans hu4
          linarith only [hu6000, hu1, h1]
        nlinarith only [hmul, h2', Real.rpow_pos_of_pos hDpos (0.2 : ℝ)]
      have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
      linarith only [h02, hD2]
    linarith only [hlt, h2, hD_le_n]
  -- Fixed `(v, start)` failure probability `≤ (0.15) ^ K_win ≤ n ^ (-(c + 10))`:
  let BadWin (vs : V × Fin p.K_bg) : Set (Fin p.K_bg → M → Fin (p.TBg + 1)) :=
    {gs | ∀ off : Fin p.K_win,
      ¬ HasClusterGap G M (fun w ↦ (gs ⟨(vs.2.1 + off.1) % p.K_bg,
        Nat.mod_lt _ hKbg⟩ w).1) vs.1 p.rBg}
  have hsingle : ∀ vs : V × Fin p.K_bg,
      (μPi.toOuterMeasure (BadWin vs)).toReal ≤ (n : ℝ) ^ (-((c : ℝ) + 10)) := by
    intro ⟨v, start⟩
    let idx (off : Fin p.K_win) : Fin p.K_bg :=
      ⟨(start.1 + off.1) % p.K_bg, Nat.mod_lt _ hKbg⟩
    have hinj : Function.Injective idx := by
      intro a b hab
      have hmod : (start.1 + a.1) % p.K_bg = (start.1 + b.1) % p.K_bg :=
        congrArg Fin.val hab
      have ha : a.1 < p.K_bg := lt_of_lt_of_le a.2 hKwin_le_Kbg
      have hb : b.1 < p.K_bg := lt_of_lt_of_le b.2 hKwin_le_Kbg
      have hdiv : ∀ x < p.K_bg, (start.1 + x) % p.K_bg =
          if start.1 + x < p.K_bg then start.1 + x else start.1 + x - p.K_bg := fun x hx ↦ by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hlt2 : start.1 + x - p.K_bg < p.K_bg := by have := start.2; omega
          conv_lhs => rw [show start.1 + x = (start.1 + x - p.K_bg) + p.K_bg by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hdiv a.1 ha, hdiv b.1 hb] at hmod
      have hval : a.1 = b.1 := by split_ifs at hmod <;> omega
      exact Fin.ext hval
    let S_idx : Finset (Fin p.K_bg) := Finset.univ.image idx
    have hcard_S : S_idx.card = p.K_win := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let BadOne : Set (M → Fin (p.TBg + 1)) :=
      {g | ¬ HasClusterGap G M (fun w ↦ (g w).1) v p.rBg}
    -- Exact product mass of `BadWin (v, start)` over `Fin p.K_bg`:
    have hmass_enn : μPi.toOuterMeasure (BadWin (v, start)) =
        (μ.toOuterMeasure BadOne) ^ p.K_win := by
      rw [PMF.toOuterMeasure_apply]
      have hind_eq : ∀ gs : Fin p.K_bg → M → Fin (p.TBg + 1),
          (BadWin (v, start)).indicator (⇑μPi) gs =
            ∏ k : Fin p.K_bg, if k ∈ S_idx then BadOne.indicator (⇑μ) (gs k) else μ (gs k) := by
        intro gs
        by_cases hgs : gs ∈ BadWin (v, start)
        · rw [Set.indicator_of_mem hgs]
          dsimp only [μPi]; rw [Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk : k ∈ S_idx
          · rcases Finset.mem_image.mp hk with ⟨off, _, rfl⟩
            have hmem : gs (idx off) ∈ BadOne := hgs off
            simp [hk, Set.indicator_of_mem hmem]
          · simp [hk]
        · rw [Set.indicator_of_notMem hgs]
          have hex : ∃ off : Fin p.K_win, gs (idx off) ∉ BadOne := by
            by_contra hall; push Not at hall; exact hgs hall
          rcases hex with ⟨off, hoff⟩
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ (idx off)) ?_
          have hmem : idx off ∈ S_idx := Finset.mem_image_of_mem idx (Finset.mem_univ off)
          simp [hmem, Set.indicator_of_notMem hoff]
      simp_rw [hind_eq]
      rw [← ennreal_prod_tsum (fun (k : Fin p.K_bg) (g : M → Fin (p.TBg + 1)) ↦
        if k ∈ S_idx then BadOne.indicator (⇑μ) g else μ g)]
      have hterm : ∀ k : Fin p.K_bg,
          (∑' g : M → Fin (p.TBg + 1),
            if k ∈ S_idx then BadOne.indicator (⇑μ) g else μ g) =
          if k ∈ S_idx then μ.toOuterMeasure BadOne else 1 := fun k ↦ by
        by_cases hk : k ∈ S_idx
        · simp only [hk, ↓reduceIte]; exact (PMF.toOuterMeasure_apply μ BadOne).symm
        · simp only [hk, ↓reduceIte]; exact μ.tsum_coe
      simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.filter fun k : Fin p.K_bg ↦ k ∈ S_idx) = S_idx := by
        ext k; simp
      rw [hfilt, hcard_S]
    have hbad1_le : (μ.toOuterMeasure BadOne).toReal ≤ (0.15 : ℝ) := by
      have hgap := largeDiam_bg_hasGap_prob_ge (α := α) hM h (by omega) v
      have hadd : μ.toOuterMeasure {g | HasClusterGap G M (fun w ↦ (g w).1) v p.rBg} +
          μ.toOuterMeasure BadOne = 1 := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        have hpt : ∀ g,
          ({g | HasClusterGap G M (fun w ↦ (g w).1) v p.rBg} : Set _).indicator (⇑μ) g +
            BadOne.indicator (⇑μ) g = μ g := fun g ↦ by
          by_cases hg : HasClusterGap G M (fun w ↦ (g w).1) v p.rBg
          · simp [BadOne, hg]
          · simp [BadOne, hg]
        simp_rw [hpt]; exact μ.tsum_coe
      have htr := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ _)
        (pmf_toOuterMeasure_ne_top μ _), ENNReal.toReal_one] at htr
      linarith only [hgap, htr]
    rw [hmass_enn, ENNReal.toReal_pow]
    have h015 : (0.15 : ℝ) ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hsq : Real.exp (-1 : ℝ) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith only [hhalf, hsq]
    calc ((μ.toOuterMeasure BadOne).toReal) ^ p.K_win
        ≤ (Real.exp (-1)) ^ p.K_win :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg (hbad1_le.trans h015) _
      _ = Real.exp (-(p.K_win : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((c : ℝ) + 10) * ((Nat.clog 2 n + 2 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hpKw : (p.K_win : ℝ) =
              20 * (((c + 12 : ℕ) : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
            rw [mkCompeteParams_K_win]; push_cast; ring
          rw [hpKw]; push_cast
          nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n + 2),
            Nat.cast_nonneg (α := ℝ) c]
      _ ≤ (n : ℝ) ^ (-((c : ℝ) + 10)) :=
          exp_neg_mul_L_le_rpow hn (k := (c : ℝ) + 10) (by positivity)
  -- Union bound over all `n * K_bg ≤ n ^ 2` pairs `(v, start)`:
  have hsub :
      {gs | ¬ ∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
        HasClusterGap G M (fun w ↦ (gs ⟨(start.1 + off.1) % p.K_bg,
          Nat.mod_lt _ hKbg⟩ w).1) v p.rBg} ⊆
      ⋃ vs ∈ (Finset.univ : Finset (V × Fin p.K_bg)), BadWin vs := by
    intro gs hnot
    push Not at hnot
    rcases hnot with ⟨v, start, hall⟩
    exact Set.mem_biUnion (Finset.mem_univ (v, start)) hall
  have hne_vs : ∀ vs : V × Fin p.K_bg, μPi.toOuterMeasure (BadWin vs) ≠ ⊤ := fun vs ↦
    pmf_toOuterMeasure_ne_top μPi _
  have hsum_ne : (∑ vs : V × Fin p.K_bg, μPi.toOuterMeasure (BadWin vs)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun vs _ ↦ hne_vs vs
  calc (μPi.toOuterMeasure _).toReal
      ≤ (μPi.toOuterMeasure (⋃ vs ∈ (Finset.univ : Finset (V × Fin p.K_bg)), BadWin vs)).toReal :=
        ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μPi _)
          (MeasureTheory.OuterMeasure.mono _ hsub)
    _ ≤ (∑ vs : V × Fin p.K_bg, μPi.toOuterMeasure (BadWin vs)).toReal :=
        ENNReal.toReal_mono hsum_ne (MeasureTheory.measure_biUnion_finset_le _ _)
    _ = ∑ vs : V × Fin p.K_bg, (μPi.toOuterMeasure (BadWin vs)).toReal :=
        ENNReal.toReal_sum fun vs _ ↦ hne_vs vs
    _ ≤ ∑ _vs : V × Fin p.K_bg, (n : ℝ) ^ (-((c : ℝ) + 10)) :=
        Finset.sum_le_sum fun vs _ ↦ hsingle vs
    _ = ((Fintype.card (V × Fin p.K_bg) : ℕ) : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 10)) := by
        simp [nsmul_eq_mul]
    _ = (n : ℝ) * (p.K_bg : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 10)) := by
        rw [Fintype.card_prod, hcardV, Fintype.card_fin]; push_cast; ring
    _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 10)) := by
        have h2 : (n : ℝ) * (p.K_bg : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          exact mul_le_mul_of_nonneg_left hKbg_le_n (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (n : ℝ) ^ (-((c : ℝ) + 8)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring

end ClusteringPoolConcentration

end Papers.arxiv_2303_16832
