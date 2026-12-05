/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.CMPredAndHierarchies
public import Papers.lipics_ccc_2023_26.CMPredCore
public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.Hierarchies
public import Papers.lipics_ccc_2023_26.HierarchyCore

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Data-Structure Hierarchy (Corollary 10)

This module formalizes Corollary 10 of Emanuele Viola's CCC 2023 paper
"New Sampling Lower Bounds via the Separator":
- `corollary_10` and `corollary_10_large_m` (explicit data-structure hierarchy with zero redundancy
  at `O(q)` probes vs. `r ≥ m / w^{O(q)}` redundancy at `q` probes),
together with unconditional non-vacuity witnesses.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-- Explicit data-structure hierarchy function `f : {0,1}^m → ({0,1}^{2r₀ + 1})^m` (Corollary 10).
The first `2r₀` bits of query `j` output `encodeCMOutRow` of column `j` of `CMPred(Π)` (when
`j < m'`), and the last bit echoes `x j`, making `f` injective. -/
private def hierarchyMap {m m' r₀ k : ℕ} (_hdiv : (2 ^ k) ^ r₀ ∣ m') (_hm' : m' ≤ m)
    (hN : piTotalBits r₀ m' k ≤ m) (x : Fin m → Bool) :
    Fin m → Fin (2 * r₀ + 1) → Bool :=
  fun j t =>
    if ht : t.1 < 2 * r₀ then
      if hj : j.1 < m' then
        let bits : Fin (piTotalBits r₀ m' k) → Bool :=
          fun idx => x ⟨idx.1, lt_of_lt_of_le idx.2 hN⟩
        encodeCMOutRow (fun i =>
          cmPred (piMatrixOfChoice (Nat.one_le_pow k 2 (by norm_num))
            (bitsToPiChoice r₀ m' k bits)) i ⟨j.1, hj⟩) ⟨t.1, ht⟩
      else false
    else x j

private theorem hierarchyMap_injective {m m' r₀ k : ℕ} (hdiv : (2 ^ k) ^ r₀ ∣ m')
    (hm' : m' ≤ m) (hN : piTotalBits r₀ m' k ≤ m) :
    Function.Injective (hierarchyMap hdiv hm' hN) := by
  intro x₁ x₂ heq
  funext j
  have h := congrFun (congrFun heq j) ⟨2 * r₀, by omega⟩
  simpa [hierarchyMap] using h

private theorem hierarchyMap_with_consts (c C : ℕ) (hc_pos : 1 ≤ c) (_hC_pos : 1 ≤ C)
    (h8 : ∀ {m w q : ℕ}, 2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
      ∀ (hw : 1 ≤ w) (_hdiv : w ^ (c * (q + 1)) ∣ m)
        (f : DepthQForest m w (Fin (c * (q + 1)) → CMOut) q),
        1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
          dist (f.outputPMF.map transposeCMOut) (cmPredPMF (c * (q + 1)) m w hw))
    {m q w : ℕ} (hw2 : 2 ≤ w) (hlogm : Real.logb 2 m ≤ (w : ℝ)) :
    ∃ (f : (Fin m → Bool) → (Fin m → Fin ((2 * c + 1) * (q + 1)) → Bool)),
      (∃ D₀ : DataStructure m 0 m (Fin ((2 * c + 1) * (q + 1)) → Bool) w ((3 * c + 1) * (q + 1)),
        D₀.Solves f) ∧
      (∀ (r : ℕ) (D : DataStructure m r m (Fin ((2 * c + 1) * (q + 1)) → Bool) w q),
        D.Solves f →
          (m : ℝ) / (w : ℝ) ^ ((4 * max c C + 1) * (q + 1)) - 1 ≤ (r : ℝ)) := by
  let Cmax : ℕ := max c C
  let r₀ : ℕ := c * (q + 1)
  have h2r_le : 2 * r₀ + 1 ≤ (2 * c + 1) * (q + 1) := by
    have hq1 : 1 ≤ q + 1 := Nat.succ_pos q
    have hmul : (2 * c + 1) * (q + 1) = 2 * r₀ + (q + 1) := by dsimp [r₀]; ring
    omega
  let k : ℕ := max 4 (Nat.clog 2 w)
  let w' : ℕ := 2 ^ k
  have hk4 : 4 ≤ k := le_max_left _ _
  have hww' : w ≤ w' :=
    (Nat.le_pow_clog (by norm_num) w).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hw'2 : 2 ≤ w' := le_trans hw2 hww'
  have hw'1 : 1 ≤ w' := by omega
  have hw'pos : 0 < w' := by omega
  have hw'_le_pow4 : w' ≤ w ^ 4 := by
    by_cases hclog : Nat.clog 2 w ≤ 4
    · have hk_eq : k = 4 := max_eq_left hclog
      have h16 : w' = 16 := by dsimp [w']; rw [hk_eq]; norm_num
      have hw4 : 16 ≤ w ^ 4 :=
        le_trans (by norm_num) (Nat.pow_le_pow_left hw2 4)
      omega
    · push Not at hclog
      have hk_eq : k = Nat.clog 2 w := max_eq_right hclog.le
      have hk_pos : 1 ≤ k := by omega
      have hnot : ¬ w ≤ 2 ^ (k - 1) := fun h => by
        have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h
        omega
      have hlt_pow : 2 ^ (k - 1) < w := Nat.lt_of_not_ge hnot
      have hlt : w' < 2 * w := by
        have hpow : w' = 2 * 2 ^ (k - 1) := by
          dsimp [w']; rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        omega
      have hsq : 2 * w ≤ w ^ 2 := by nlinarith
      have h4 : w ^ 2 ≤ w ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  have hw1 : 1 ≤ w := by omega
  let m' : ℕ := (m / w' ^ r₀) * w' ^ r₀
  have hm'_le_m : m' ≤ m := Nat.div_mul_le_self _ _
  have hdiv' : w' ^ r₀ ∣ m' := dvd_mul_left _ _
  have hN_le_m' : piTotalBits r₀ m' k ≤ m' := piTotalBits_le r₀ m' k hk4
  have hN_le_m : piTotalBits r₀ m' k ≤ m := hN_le_m'.trans hm'_le_m
  let f : (Fin m → Bool) → (Fin m → Fin ((2 * c + 1) * (q + 1)) → Bool) :=
    fun x j t =>
      if ht1 : t.1 < 2 * r₀ + 1 then hierarchyMap hdiv' hm'_le_m hN_le_m x j ⟨t.1, ht1⟩
      else false
  refine ⟨f, ?_, ?_⟩
  · -- Upper bound: zero-redundancy data structure making `≤ (3 * c + 1) * (q + 1)` probes
    let encode₀ : (Fin m → Bool) → (Fin (m + 0) → Bool) := fun x idx => x ⟨idx.1, idx.2⟩
    let evalCol0 : Fin m → (ℕ → Word w) → Fin ((2 * c + 1) * (q + 1)) → Bool :=
      fun j x t =>
        if ht1 : t.1 < 2 * r₀ + 1 then
          if ht : t.1 < 2 * r₀ then
            if hj : j.1 < m' then
              let bits := fun idx : Fin (piTotalBits r₀ m' k) => readBitFromWords w hw1 x idx.1
              encodeCMOutRow (fun i =>
                let hdiv_i := dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt i.2)) hdiv'
                let hb := Nat.div_lt_of_lt_mul (by
                  rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact hj)
                cmPredRowFromBits r₀ m' k i ⟨j.1, hj⟩ hb bits) ⟨t.1, ht⟩
            else false
          else readBitFromWords w hw1 x j.1
        else false
    let jword : Fin m → Fin ((m + 0 + w - 1) / w) := fun j =>
      ⟨j.1 / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.2 (by
        simpa [Nat.add_zero, Nat.mul_comm] using le_mul_ceil_div m w hw1))⟩
    let clipAddr : ℕ → Option (Fin ((m + 0 + w - 1) / w)) :=
      fun a => if h : a < (m + 0 + w - 1) / w then some ⟨a, h⟩ else none
    let D₀ : DataStructure m 0 m (Fin ((2 * c + 1) * (q + 1)) → Bool) w ((3 * c + 1) * (q + 1)) :=
      { encode := encode₀
        queryForest :=
          { trees := fun j =>
              if hj : j.1 < m' then
                dtreeReadList
                  (jword j :: (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩).filterMap clipAddr)
                  (fun x => evalCol0 j (extendFin (fun _ => false) x)) (fun _ _ => false)
              else
                dtreeReadList [jword j]
                  (fun x => evalCol0 j (extendFin (fun _ => false) x)) (fun _ _ => false)
            depth_le := fun j => by
              have hfilter_len : ∀ l : List ℕ, (l.filterMap clipAddr).length ≤ l.length := by
                intro l
                induction l with
                | nil => simp
                | cons a l ih =>
                  simp only [List.filterMap_cons]
                  cases clipAddr a <;> simp <;> omega
              split_ifs with hj
              · refine (dtreeReadList_depth_le _ _ _).trans ?_
                have hlen := cmPredColWordAddrs_length_le r₀ m' k w hdiv' ⟨j.1, hj⟩
                simp only [List.length_cons]
                have hfl := hfilter_len (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩)
                calc (List.filterMap clipAddr
                        (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩)).length + 1
                    ≤ (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩).length + 1 :=
                      Nat.succ_le_succ hfl
                  _ ≤ 3 * r₀ + 1 := Nat.succ_le_succ hlen
                  _ ≤ (3 * c + 1) * (q + 1) := by
                      have : (3 * c + 1) * (q + 1) = 3 * r₀ + (q + 1) := by dsimp [r₀]; ring
                      omega
              · refine (dtreeReadList_depth_le _ _ _).trans ?_
                have : 1 ≤ (3 * c + 1) * (q + 1) :=
                  Nat.mul_pos (by omega) (Nat.succ_pos q)
                simpa using this } }
    refine ⟨D₀, fun x => ?_⟩
    funext j t
    rw [DataStructure.eval_eq]
    simp only [FiniteForest.eval_apply, D₀]
    split_ifs with hj
    · have hm'_pos : 0 < m' := lt_of_le_of_lt (Nat.zero_le _) hj
      have hw'r_le_m' : w' ^ r₀ ≤ m' := by
        have hq0 : m / w' ^ r₀ ≠ 0 := by
          intro hz; dsimp [m'] at hm'_pos; rw [hz, zero_mul] at hm'_pos; omega
        exact Nat.le_mul_of_pos_left (w' ^ r₀) (Nat.pos_of_ne_zero hq0)
      have hm_pos : 1 ≤ m := le_trans hm'_pos hm'_le_m
      have hm_le_pow2w : m ≤ 2 ^ w := by
        have hmR : (m : ℝ) ≤ (2 : ℝ) ^ (w : ℝ) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogm
          rwa [Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hm_pos)] at h1
        exact_mod_cast (by simpa using hmR : (m : ℝ) ≤ ((2 ^ w : ℕ) : ℝ))
      have hrk_le_w : r₀ * k ≤ w := by
        have hpow : 2 ^ (r₀ * k) ≤ 2 ^ w := by
          calc 2 ^ (r₀ * k) = (2 ^ k) ^ r₀ := by rw [mul_comm, pow_mul]
            _ = w' ^ r₀ := rfl
            _ ≤ m' := hw'r_le_m'
            _ ≤ m := hm'_le_m
            _ ≤ 2 ^ w := hm_le_pow2w
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      have heval_tree :
          (dtreeReadList
            (jword j :: (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩).filterMap clipAddr)
            (fun y => evalCol0 j (extendFin (fun _ => false) y)) (fun _ _ => false)).eval
            (packBits (encode₀ x)) =
          evalCol0 j (extendFin (fun _ => false) (packBits (encode₀ x))) := by
        refine dtreeReadList_eval _ _ _ _ fun oracle' hor => ?_
        funext t'
        dsimp only [evalCol0]
        split_ifs with ht1 ht
        · refine congrFun (congrArg encodeCMOutRow (funext fun i => ?_)) ⟨t'.1, ht⟩
          refine cmPredRowFromBits_congr r₀ m' k i ⟨j.1, hj⟩ _ fun a ha => ?_
          have ha_lt_w : a.1 / w < (m + 0 + w - 1) / w :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_le (lt_of_lt_of_le a.2 hN_le_m) (by
              simpa [Nat.add_zero, Nat.mul_comm] using le_mul_ceil_div m w hw1))
          have ha_raw : a.1 / w ∈ cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩ :=
            mem_cmPredColWordAddrs_of_row r₀ m' k w hdiv' i ⟨j.1, hj⟩ _
              (cmPredRowWordAddrs_covers r₀ m' k w hw1 hrk_le_w i ⟨j.1, hj⟩ _ ha)
          have ha_mem : (⟨a.1 / w, ha_lt_w⟩ : Fin ((m + 0 + w - 1) / w)) ∈
              jword j :: (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩).filterMap clipAddr := by
            refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨a.1 / w, ha_raw, ?_⟩)
            dsimp only [clipAddr]
            exact dite_eq_left ha_lt_w
          have hword := hor ⟨a.1 / w, ha_lt_w⟩ ha_mem
          rw [readBitFromWords_eq, readBitFromWords_eq,
            extendFin_lt _ _ ha_lt_w, extendFin_lt _ _ ha_lt_w, hword]
        · have hword := hor (jword j) List.mem_cons_self
          have hj_lt : j.1 / w < (m + 0 + w - 1) / w := (jword j).2
          rw [readBitFromWords_eq, readBitFromWords_eq,
            extendFin_lt _ _ hj_lt, extendFin_lt _ _ hj_lt]
          exact congrFun hword _
        · rfl
      rw [heval_tree]
      dsimp only [evalCol0, f, hierarchyMap]
      split_ifs with ht1 ht
      · have heq_bits : (fun idx : Fin (piTotalBits r₀ m' k) =>
            readBitFromWords w hw1 (extendFin (fun _ => false) (packBits (encode₀ x))) idx.1) =
            fun idx : Fin (piTotalBits r₀ m' k) => x ⟨idx.1, lt_of_lt_of_le idx.2 hN_le_m⟩ := by
          funext idx
          have := readBitFromWords_packBits hw1 (encode₀ x)
            ⟨idx.1, lt_of_lt_of_le idx.2 hN_le_m⟩
          simpa [encode₀] using this
        congr 1
        funext i
        rw [heq_bits]
        exact cmPredRowFromBits_eq r₀ m' k hdiv' i ⟨j.1, hj⟩ _
      · have := readBitFromWords_packBits hw1 (encode₀ x) j
        simpa [encode₀] using this
      · rfl
    · have heval_tree :
          (dtreeReadList [jword j] (fun y => evalCol0 j (extendFin (fun _ => false) y))
            (fun _ _ => false)).eval (packBits (encode₀ x)) =
          evalCol0 j (extendFin (fun _ => false) (packBits (encode₀ x))) := by
        refine dtreeReadList_eval _ _ _ _ fun oracle' hor => ?_
        funext t'
        dsimp only [evalCol0]
        split_ifs with ht1 ht
        · rfl
        · have hword := hor (jword j) (List.mem_singleton.mpr rfl)
          have hj_lt : j.1 / w < (m + 0 + w - 1) / w := (jword j).2
          rw [readBitFromWords_eq, readBitFromWords_eq,
            extendFin_lt _ _ hj_lt, extendFin_lt _ _ hj_lt]
          exact congrFun hword _
        · rfl
      rw [heval_tree]
      dsimp only [evalCol0, f, hierarchyMap]
      split_ifs with ht1 ht
      · rfl
      · simpa [encode₀] using readBitFromWords_packBits hw1 (encode₀ x) j
      · rfl
  · -- Lower bound for any depth-`q` data structure `D` solving `f`
    intro r D hsol
    by_cases hm_small : m < w' ^ (Cmax * (q + 1))
    · have hbase_le : (w' : ℝ) ^ (Cmax * (q + 1)) ≤ (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by
        have h1 : (w' : ℝ) ^ (Cmax * (q + 1)) ≤ ((w : ℝ) ^ 4) ^ (Cmax * (q + 1)) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw'_le_pow4) _
        have h2 : ((w : ℝ) ^ 4) ^ (Cmax * (q + 1)) = (w : ℝ) ^ (4 * Cmax * (q + 1)) := by
          rw [← pow_mul]; congr 1; ring
        have h3 : (w : ℝ) ^ (4 * Cmax * (q + 1)) ≤ (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) :=
          pow_le_pow_right₀ (by exact_mod_cast hw1) (by nlinarith)
        exact h1.trans (h2.trans_le h3)
      have hm_lt_w : (m : ℝ) < (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) :=
        lt_of_lt_of_le (by exact_mod_cast hm_small) hbase_le
      have hratio : (m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr hm_lt_w
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    · push Not at hm_small
      have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ hw'pos) hm_small
      have hw'r_le_m : w' ^ r₀ ≤ m :=
        (Nat.pow_le_pow_right hw'1 (Nat.mul_le_mul_right _ (le_max_left c C))).trans hm_small
      have hw'r_le_m' : w' ^ r₀ ≤ m' := by
        have hq1 : 1 ≤ m / w' ^ r₀ :=
          (Nat.le_div_iff_mul_le (pow_pos hw'pos _)).mpr (by rw [one_mul]; exact hw'r_le_m)
        simpa using Nat.mul_le_mul_right (w' ^ r₀) hq1
      have hm_le_2m' : m ≤ 2 * m' := by
        have hdivmod := Nat.div_add_mod m (w' ^ r₀)
        have hmod := Nat.mod_lt m (pow_pos hw'pos r₀)
        change w' ^ r₀ * (m / w' ^ r₀) + m % w' ^ r₀ = m at hdivmod
        have hmul : w' ^ r₀ * (m / w' ^ r₀) = m' := mul_comm _ _
        omega
      have hm'_pos : 1 ≤ m' := le_trans (Nat.one_le_pow _ _ hw'pos) hw'r_le_m'
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ heq
        have heq' : hierarchyMap hdiv' hm'_le_m hN_le_m x₁ =
            hierarchyMap hdiv' hm'_le_m hN_le_m x₂ := by
          funext j t
          have ht1 : t.1 < 2 * r₀ + 1 := t.2
          have h := congrFun (congrFun heq j) ⟨t.1, lt_of_lt_of_le ht1 h2r_le⟩
          dsimp only [f] at h
          rw [dite_eq_left ht1, dite_eq_left ht1] at h
          exact h
        exact hierarchyMap_injective hdiv' hm'_le_m hN_le_m heq'
      have hupper := dist_dataStructure_queryForest_le hw1 D hf_inj hsol
      let castOut : (Fin ((2 * c + 1) * (q + 1)) → Bool) → (Fin (2 * r₀) → Bool) :=
        fun out t => out ⟨t.1, lt_of_lt_of_le (lt_trans t.2 (Nat.lt_succ_self _)) h2r_le⟩
      let fCast : DepthQForest m w (Fin (2 * r₀) → Bool) q :=
        { trees := fun j => dtreeMap castOut (D.toSamplerForest.trees j)
          depth_le := fun j => (dtreeMap_depth_le _ _).trans (D.toSamplerForest.depth_le j) }
      have hfCast_out : fCast.outputPMF =
          D.toSamplerForest.outputPMF.map (fun out j => castOut (out j)) := by
        let s := max D.toSamplerForest.supportBound fCast.supportBound
        rw [fCast.outputPMF_eq_map_uniform (le_max_right _ _),
          D.toSamplerForest.outputPMF_eq_map_uniform (le_max_left _ _), PMF.map_comp]
        congr 1
        funext x j
        simp [fCast]
      let fCM := projectForestToCMOut hm'_le_m fCast
      have hlogm' : Real.logb 2 m' ≤ (w' : ℝ) := by
        have hm'R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
        have hleR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le_m
        exact (Real.logb_le_logb_of_le (by norm_num) hm'R hleR).trans
          (hlogm.trans (by exact_mod_cast hww'))
      have hlower := h8 hw'2 hlogm' hw'1 hdiv' (fCM.liftWord hww')
      rw [DepthQForest.liftWord_outputPMF, projectForestToCMOut_outputPMF, hfCast_out,
        PMF.map_comp, PMF.map_comp] at hlower
      let projCM : (Fin m → Fin ((2 * c + 1) * (q + 1)) → Bool) → (Fin r₀ → Fin m' → CMOut) :=
        fun out i j => decodeCMOutRow (castOut (out ⟨j.1, lt_of_lt_of_le j.2 hm'_le_m⟩)) i
      have hLHS_eq : D.toSamplerForest.outputPMF.map
          ((transposeCMOut ∘ fun out j => decodeCMOutRow (out ⟨j.1, lt_of_lt_of_le j.2 hm'_le_m⟩)) ∘
            fun out j => castOut (out j)) =
          D.toSamplerForest.outputPMF.map projCM := rfl
      have hRHS_eq : ((uniformOfFintype (Fin m → Bool)).map f).map projCM =
          cmPredPMF r₀ m' w' hw'1 := by
        rw [PMF.map_comp]
        have hcomp : projCM ∘ f =
            fun x => cmPred (piMatrixOfChoice hw'1
              (bitsToPiChoice r₀ m' k (fun idx => x ⟨idx.1, lt_of_lt_of_le idx.2 hN_le_m⟩))) := by
          funext x i j
          simp only [Function.comp_apply, projCM, castOut, f]
          have h1 : (fun t : Fin (2 * r₀) =>
              if ht1 : t.1 < 2 * r₀ + 1 then
                hierarchyMap hdiv' hm'_le_m hN_le_m x ⟨j.1, lt_of_lt_of_le j.2 hm'_le_m⟩
                  ⟨t.1, ht1⟩
              else false) =
              encodeCMOutRow (fun i' =>
                cmPred (piMatrixOfChoice hw'1
                  (bitsToPiChoice r₀ m' k fun idx => x ⟨idx.1, lt_of_lt_of_le idx.2 hN_le_m⟩))
                  i' j) := by
            funext t
            have ht1 : t.1 < 2 * r₀ + 1 := Nat.lt_succ_of_lt t.2
            simp only [ht1, ↓reduceDIte, hierarchyMap, t.2, j.2]
          rw [h1]
          exact congrFun (decodeCMOutRow_encodeCMOutRow r₀ _) i
        rw [hcomp]
        have h1 : (uniformOfFintype (Fin m → Bool)).map
            (fun x => cmPred (piMatrixOfChoice hw'1
              (bitsToPiChoice r₀ m' k (fun idx => x ⟨idx.1, lt_of_lt_of_le idx.2 hN_le_m⟩)))) =
            (((uniformOfFintype (Fin m → Bool)).map
              (fun x (idx : Fin (piTotalBits r₀ m' k)) =>
                x ⟨idx.1, lt_of_lt_of_le idx.2 hN_le_m⟩)).map
                (bitsToPiChoice r₀ m' k)).map
              (fun ch => cmPred (piMatrixOfChoice hw'1 ch)) := by
          rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [h1, uniform_map_takePrefixBits hN_le_m, bitsToPiChoice_uniform,
          cmPredPMF_eq_map_piBlockChoice]
      rw [hLHS_eq] at hlower
      have hdist_le := (dist_map_le D.toSamplerForest.outputPMF
        ((uniformOfFintype (Fin m → Bool)).map f) projCM).trans hupper
      rw [hRHS_eq] at hdist_le
      have hpow_le : (2 : ℝ) ^ (-(r : ℝ)) ≤
          (2 : ℝ) ^ (1 - (m' : ℝ) / (w' : ℝ) ^ (C * (q + 1))) := by
        have h1 : (2 : ℝ) ^ (-(r : ℝ)) ≤
            2 * (2 : ℝ) ^ (-(m' : ℝ) / (w' : ℝ) ^ (C * (q + 1))) := by linarith
        have h2 : 2 * (2 : ℝ) ^ (-(m' : ℝ) / (w' : ℝ) ^ (C * (q + 1))) =
            (2 : ℝ) ^ (1 - (m' : ℝ) / (w' : ℝ) ^ (C * (q + 1))) := by
          rw [Real.rpow_sub two_pos, Real.rpow_one, neg_div, Real.rpow_neg two_pos.le]; ring
        exact h1.trans_eq h2
      have hexp : -(r : ℝ) ≤ 1 - (m' : ℝ) / (w' : ℝ) ^ (C * (q + 1)) :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
      have hexp_le : (m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) ≤
          (m' : ℝ) / (w' : ℝ) ^ (C * (q + 1)) := by
        have h1 : (m : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hm_le_2m'
        have hw'C : (w' : ℝ) ^ (C * (q + 1)) ≤ (w : ℝ) ^ (4 * Cmax * (q + 1)) := by
          have ha : (w' : ℝ) ^ (C * (q + 1)) ≤ ((w : ℝ) ^ 4) ^ (C * (q + 1)) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw'_le_pow4) _
          have hb : ((w : ℝ) ^ 4) ^ (C * (q + 1)) = (w : ℝ) ^ (4 * C * (q + 1)) := by
            rw [← pow_mul]; congr 1; ring
          have hc : (w : ℝ) ^ (4 * C * (q + 1)) ≤ (w : ℝ) ^ (4 * Cmax * (q + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hw1)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (le_max_right c C)))
          exact ha.trans (hb.trans_le hc)
        have h2w : 2 * (w : ℝ) ^ (4 * Cmax * (q + 1)) ≤
            (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by
          have hw2R : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
          have hpow : (w : ℝ) ^ (4 * Cmax * (q + 1) + 1) =
              (w : ℝ) * (w : ℝ) ^ (4 * Cmax * (q + 1)) := by rw [pow_succ']
          have hpow2 : (w : ℝ) ^ (4 * Cmax * (q + 1) + 1) ≤
              (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hw1) (by nlinarith)
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ w) (4 * Cmax * (q + 1))]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (m : ℝ) * (w' : ℝ) ^ (C * (q + 1))
            ≤ (2 * (m' : ℝ)) * (w : ℝ) ^ (4 * Cmax * (q + 1)) := by gcongr
          _ = (m' : ℝ) * (2 * (w : ℝ) ^ (4 * Cmax * (q + 1))) := by ring
          _ ≤ (m' : ℝ) * (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by gcongr
      linarith

/-- **Corollary 10** (Viola, CCC 2023, Data-Structure Hierarchy):
For every `m, q, w` with `2 ≤ w` and `log₂ m ≤ w`, there exists an explicit function
`f : {0,1}^m → ({0,1}^{c_out * (q + 1)})^m` that has a static data structure with word size `w`,
redundancy `0`, and `C_q * (q + 1)` probes, while any static data structure with word size `w`
and `q` probes solving `f` requires redundancy `r ≥ m / w^{C_lb * (q + 1)} - 1`. -/
theorem corollary_10 :
    ∃ (c_out C_q C_lb : ℕ), 1 ≤ c_out ∧ 1 ≤ C_q ∧ 1 ≤ C_lb ∧
      ∀ {m q w : ℕ}, 2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
        ∃ f : (Fin m → Bool) → (Fin m → Fin (c_out * (q + 1)) → Bool),
          (∃ D₀ : DataStructure m 0 m (Fin (c_out * (q + 1)) → Bool) w (C_q * (q + 1)),
            D₀.Solves f) ∧
          (∀ (r : ℕ) (D : DataStructure m r m (Fin (c_out * (q + 1)) → Bool) w q),
            D.Solves f →
              (m : ℝ) / (w : ℝ) ^ (C_lb * (q + 1)) - 1 ≤ (r : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, h8⟩ := theorem_8
  refine ⟨2 * c₀ + 1, 3 * c₀ + 1, 4 * max c₀ C₀ + 2, by omega, by omega, by omega, ?_⟩
  intro m q w hw2 hlogm
  obtain ⟨f, hD₀, hlb⟩ := hierarchyMap_with_consts c₀ C₀ hc₀_pos hC₀_pos h8 hw2 hlogm
  refine ⟨f, hD₀, fun r D hsol => ?_⟩
  have h1 : (r : ℝ) ≥ (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) - 1 := hlb r D hsol
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hpow : (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) ≤
      (w : ℝ) ^ ((4 * max c₀ C₀ + 2) * (q + 1)) :=
    pow_le_pow_right₀ hw1 (Nat.mul_le_mul_right _ (by omega))
  have hdiv_le : (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 2) * (q + 1)) ≤
      (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hpow
  linarith

/-- **Corollary 10 (asymptotic regime)**: when `2 * w^{C_lb * (q + 1)} ≤ m`, the additive `- 1`
in `corollary_10` is absorbed and redundancy satisfies `r ≥ m / w^{C_lb * (q + 1)}`. -/
theorem corollary_10_large_m :
    ∃ (c_out C_q C_lb : ℕ), 1 ≤ c_out ∧ 1 ≤ C_q ∧ 1 ≤ C_lb ∧
      ∀ {m q w : ℕ}, 2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
        2 * w ^ (C_lb * (q + 1)) ≤ m →
        ∃ f : (Fin m → Bool) → (Fin m → Fin (c_out * (q + 1)) → Bool),
          (∃ D₀ : DataStructure m 0 m (Fin (c_out * (q + 1)) → Bool) w (C_q * (q + 1)),
            D₀.Solves f) ∧
          (∀ (r : ℕ) (D : DataStructure m r m (Fin (c_out * (q + 1)) → Bool) w q),
            D.Solves f →
              (m : ℝ) / (w : ℝ) ^ (C_lb * (q + 1)) ≤ (r : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, h8⟩ := theorem_8
  refine ⟨2 * c₀ + 1, 3 * c₀ + 1, 4 * max c₀ C₀ + 2, by omega, by omega, by omega, ?_⟩
  intro m q w hw2 hlogm hm_big
  obtain ⟨f, hD₀, hlb⟩ := hierarchyMap_with_consts c₀ C₀ hc₀_pos hC₀_pos h8 hw2 hlogm
  refine ⟨f, hD₀, fun r D hsol => ?_⟩
  have h1 : (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) - 1 ≤ (r : ℝ) := hlb r D hsol
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hpow_split : (w : ℝ) ^ ((4 * max c₀ C₀ + 2) * (q + 1)) =
      (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) * (w : ℝ) ^ (q + 1) := by
    rw [← pow_add]; congr 1; ring
  have hwq_ge2 : (2 : ℝ) ≤ (w : ℝ) ^ (q + 1) := by
    have h2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    exact h2.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero q))
  have hm_ge2 : 2 ≤ (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 2) * (q + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (by simpa [mul_comm] using hm_big :
      2 * w ^ ((4 * max c₀ C₀ + 2) * (q + 1)) ≤ m)
  have hdiff : 1 ≤ (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) -
      (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 2) * (q + 1)) := by
    have hmul : (m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 1) * (q + 1)) =
        ((m : ℝ) / (w : ℝ) ^ ((4 * max c₀ C₀ + 2) * (q + 1))) * (w : ℝ) ^ (q + 1) := by
      rw [hpow_split, div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
    rw [hmul]
    nlinarith
  linarith

/-! ### Unconditional Non-Vacuity Witness -/

/-- Non-degenerate witness inhabiting `corollary_10` and `corollary_10_large_m` at `q = 0`. -/
private theorem corollary_10_nonvacuous :
    ∃ (c_out C_q C_lb m w : ℕ), 1 ≤ c_out ∧ 1 ≤ C_q ∧ 1 ≤ C_lb ∧
      2 ≤ m ∧ 2 ≤ w ∧ Real.logb 2 m ≤ (w : ℝ) ∧ 2 * w ^ C_lb ≤ m ∧
      ∃ f : (Fin m → Bool) → (Fin m → Fin c_out → Bool),
        (∃ D₀ : DataStructure m 0 m (Fin c_out → Bool) w C_q, D₀.Solves f) ∧
        (∀ (r : ℕ) (D : DataStructure m r m (Fin c_out → Bool) w 0),
          D.Solves f → (m : ℝ) / (w : ℝ) ^ C_lb ≤ (r : ℝ)) := by
  obtain ⟨c_out, C_q, C_lb, hc, hCq, hClb, h10⟩ := corollary_10_large_m
  let w : ℕ := 2 ^ (C_lb + 4)
  let m : ℕ := 2 * w ^ C_lb
  have hw2 : 2 ≤ w :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤
      C_lb + 4))
  have hm2 : 2 ≤ m := by
    have : 1 ≤ w ^ C_lb := Nat.one_le_pow _ _ (by omega)
    dsimp [m]; omega
  have hlog : Real.logb 2 m ≤ (w : ℝ) := by
    have hquad : ∀ n : ℕ, n * (n + 4) + 1 ≤ 2 ^ (n + 4) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hlin : 2 * n + 5 ≤ 2 ^ (n + 4) := by
          clear ih
          induction n with
          | zero => norm_num
          | succ n ihn =>
            have h2 : 2 ≤ 2 ^ (n + 4) :=
              le_trans (by norm_num : 2 ≤ 2 ^ 1)
                (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ n + 4))
            rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]
            omega
        calc (n + 1) * (n + 1 + 4) + 1 = (n * (n + 4) + 1) + (2 * n + 5) := by ring
          _ ≤ 2 ^ (n + 4) + 2 ^ (n + 4) := Nat.add_le_add ih hlin
          _ = 2 ^ (n + 1 + 4) := by rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]; ring
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (C_lb * (C_lb + 4) + 1 : ℕ) := by
      have hm_nat : m = 2 ^ (C_lb * (C_lb + 4) + 1) := by
        dsimp [m, w]
        rw [← pow_mul, mul_comm (C_lb + 4) C_lb, pow_succ, mul_comm _ 2]
      rw [hm_nat]; norm_cast
    rw [hm_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact_mod_cast hquad C_lb
  obtain ⟨f, hD₀, hlb⟩ := h10 (m := m) (q := 0) (w := w) hw2 hlog (by simpa using le_rfl)
  refine ⟨c_out, C_q, C_lb, m, w, hc, hCq, hClb, hm2, hw2, hlog, le_rfl, ?_⟩
  rw [show c_out = c_out * (0 + 1) by ring, show C_q = C_q * (0 + 1) by ring,
    show C_lb = C_lb * (0 + 1) by ring]
  exact ⟨f, hD₀, hlb⟩

end Papers.lipics_ccc_2023_26
