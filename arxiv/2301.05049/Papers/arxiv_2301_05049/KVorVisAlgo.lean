module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.VorVisAlgo
public import Papers.arxiv_2301_05049.KVorVisPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(n + (m^2 + k_c) log n)` Higher-Order Voronoi Visibility Map Algorithm (Theorem 3)

This module implements and verifies the `k`th-order Voronoi visibility map algorithm
(`arXiv:2301.05049`, Section 4.1, **Theorem 3**, `main.tex:648-650`).

Using two dynamic-order `AVLTree (Fin n)` structures `(HTop, HRest)` maintaining the partition of
the active visible viewpoints `V(t)` into the `min k |V(t)|` closest viewpoints (`HTop`) and the
remaining visible viewpoints (`HRest`), with per-batch `O(log n)` `Terrain.findEdgeS` lookups and
`O(1)` edge-cached key comparisons `keyLinearOrder (keyOfEdge kCur tCur)`, the sweep-line
algorithm outputs a compact differential representation (`KVorVisMap`) storing the initial top-`k`
set on `(T.xMin, q₁)` and the `(added, removed)` diff at each boundary vertex (`main.tex:642`),
achieving `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` heap space independent of `k`.

## Main results

* `Terrain.theorem_kVorVis_algorithm`: **Theorem 3** (`main.tex:648-650`).
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

namespace Terrain

variable {n : ℕ}

private theorem two_trees_fin_numNodes_le [LinearOrder (Fin n)] {t₁ t₂ : AVLTree (Fin n)}
    (hv₁ : AVLTree.Valid t₁) (hv₂ : AVLTree.Valid t₂)
    (hdisj : Disjoint (AVLTree.elements t₁) (AVLTree.elements t₂)) :
    t₁.numNodes + t₂.numNodes ≤ n := by
  rw [← AVLTree.card_elements hv₁.ordered, ← AVLTree.card_elements hv₂.ordered,
    ← Finset.card_union_of_disjoint hdisj]
  simpa [Fintype.card_fin] using Finset.card_le_univ (AVLTree.elements t₁ ∪ AVLTree.elements t₂)

/-- Sweep loop maintaining the two-tree top-`k` partition `(HTop, HRest)` and emitting compact
differential updates `KVorVisUpdate` across every event batch (`main.tex:642-646`), using
explicit per-batch `O(log n)` `findEdgeS` lookups and `O(1)` edge-cached key comparisons. -/
noncomputable def kVorVisSweepLoop (T : Terrain n) (keyOfEdge : ℕ → ℝ → Fin n → ℝ) (k : ℕ)
    (HTop HRest : AVLTree (Fin n)) (cntTop kCur : ℕ) (tCur : ℝ) :
    List (EventBatch n) → TimeSpaceM (List (KVorVisUpdate n))
  | [] =>
      TimeSpaceM.free (HTop.numNodes + HRest.numNodes) >>= fun _ ↦
        pure []
  | b :: rest =>
      let qNext := match rest with
        | [] => T.xMax
        | b' :: _ => b'.q
      let tNext := (b.q + qNext) / 2
      let loCur := keyLinearOrder (keyOfEdge kCur tCur)
      T.findEdgeS tNext >>= fun kNext ↦
        let loNext := keyLinearOrder (keyOfEdge kNext tNext)
        @eraseDisFromPairS (Fin n) loCur b.dis HTop HRest cntTop [] >>=
          fun (HTop1, HRest1, cnt1, rem1) ↦
          @eraseSwapsFromPairS (Fin n) loCur (flattenSwapEndpoints b.swaps) HTop1 HRest1 cnt1 rem1
            [] >>= fun (HTop2, HRest2, cnt2, rem2, reins) ↦
              @insertIntoRestS (Fin n) loNext (reins ++ b.app) HTop2 HRest2 >>= fun HRest3 ↦
                TimeSpaceM.free reins.length >>= fun _ ↦
                  let fuelRefill := b.dis.length + b.app.length + 2 * b.swaps.length
                  @refillTopS (Fin n) loNext k fuelRefill HTop2 HRest3 cnt2 [] >>=
                    fun (HTop4, HRest4, cnt4, add4) ↦
                      let fuelSwap := b.app.length + 2 * b.swaps.length
                      @swapDownS (Fin n) loNext fuelSwap HTop4 HRest4 add4 [] >>=
                        fun (HTop5, HRest5, add5, rem5) ↦
                          TimeSpaceM.free (b.size + 1) >>= fun _ ↦
                            T.kVorVisSweepLoop keyOfEdge k HTop5 HRest5 cnt4 kNext tNext rest >>=
                              fun tail ↦
                                TimeSpaceM.tick 1 >>= fun _ ↦
                                  TimeSpaceM.alloc 1 >>= fun _ ↦
                                    pure ({ q := b.q, added := add5, removed := rem2 ++ rem5 } ::
                                      tail)

/-- Top-level generic `k`th-order Voronoi sweep engine producing a compact `KVorVisMap` using
edge-cached key evaluation `keyOfEdge`. -/
noncomputable def runKVorVisSweep (T : Terrain n) (keyOfEdge : ℕ → ℝ → Fin n → ℝ) (k : ℕ)
    (vInit : List (Fin n)) (batches : List (EventBatch n)) : TimeSpaceM (KVorVisMap n) :=
  let qFirst := match batches with
    | [] => T.xMax
    | b :: _ => b.q
  let t0 := (T.xMin + qFirst) / 2
  T.findEdgeS t0 >>= fun k0 ↦
    let lo0 := keyLinearOrder (keyOfEdge k0 t0)
    @avlInsertListS n lo0 vInit .nil >>= fun HRest0 ↦
      TimeSpaceM.free vInit.length >>= fun _ ↦
        @refillTopS (Fin n) lo0 k vInit.length .nil HRest0 0 [] >>=
          fun (HTop0, HRest1, cnt0, add0) ↦
            TimeSpaceM.free add0.length >>= fun _ ↦
              @avlToListS (Fin n) HTop0 >>= fun initTop ↦
                T.kVorVisSweepLoop keyOfEdge k HTop0 HRest1 cnt0 k0 t0 batches >>= fun updates ↦
                  pure { initTop := initTop, updates := updates }

/-- Helper: under Euclidean distance with `MetricBatchValid`, no two distinct visible viewpoints
have equal distance on an event-free open interval, so `distLinearOrder` agrees with `<` on `d`. -/
private theorem euclidean_no_tie_on_event_free (T : Terrain n)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let cc := (T.computeColVis rs pList).ret
    let cands := (T.bisectorCandidates rs pList).ret
    let batches := (T.sortAndGroupEvents cc.2 cands).ret
    ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ u ∈ Set.Ioo a b, ∀ i ∈ T.visibleFinset pList.toFinset u,
        ∀ j ∈ T.visibleFinset pList.toFinset u, i ≠ j →
          dist (T.vertices i) (T.point u) ≠ dist (T.vertices j) (T.point u) := by
  dsimp only
  intro a b ha hab hb hno u hu i hi j hj hij heq
  have hbc := T.bisectorCandidates_spec hrs pList hnodup
  have hsg := T.sortAndGroupEvents_spec (T.computeColVis rs pList).ret.2
    (T.bisectorCandidates rs pList).ret
  dsimp only at hsg
  have hu_open : u ∈ T.openDomain := T.mem_openDomain_iff.mpr
    ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
  obtain ⟨hiP, hvi⟩ := T.mem_visibleFinset.mp hi
  obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
  have hbis : u ∈ T.visibleBisectorPts i j := by
    rw [T.mem_visibleBisectorPts_iff]
    refine ⟨T.openDomain_subset_domain hu_open, ?_, hvi, hvj⟩
    rw [T.point_mem_perpBisector_iff]
    have hsq : dist (T.vertices i) (T.point u) ^ 2 = dist (T.vertices j) (T.point u) ^ 2 :=
      congrArg (· ^ 2) heq
    rw [dist_sq_eq_coords, dist_sq_eq_coords] at hsq
    simp only [T.vertex_zero_eq_x, T.vertex_one_eq_y, T.point_zero, T.point_one] at hsq
    linarith
  rcases hbc.2.2.2 i (List.mem_toFinset.mp hiP) j (List.mem_toFinset.mp hjP) hij u hbis with
    h1 | h2
  · obtain ⟨bt, hbt, hq, _⟩ := (hsg.2.2.2.2.2.2.2 u i j).mpr ⟨hu_open, h1⟩
    exact hno bt hbt (hq.symm ▸ hu)
  · obtain ⟨bt, hbt, hq, _⟩ := (hsg.2.2.2.2.2.2.2 u j i).mpr ⟨hu_open, h2⟩
    exact hno bt hbt (hq.symm ▸ hu)

private def KNoEventGap (xMax : ℝ) (allBatches : List (EventBatch n)) (qPrev : ℝ) :
    List (EventBatch n) → Prop
  | [] => qPrev < xMax ∧ ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev xMax
  | b :: _ => ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev b.q

private theorem kVorVisSweepLoop_live_arith
    (cur T0 R0 sz srest lrest T5 R5 lrem2 ladd5 lrem5 tail rec_lv : ℕ)
    (hcur : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur)
    (hrec_lv : rec_lv = cur - T0 - R0 - (sz + 1) + T5 + R5 + lrem2 + ladd5 + lrem5 -
      T5 - R5 - srest - lrest + tail) :
    rec_lv + 1 =
      cur - T0 - R0 - (sz + srest) - (lrest + 1) + ((1 + ladd5 + (lrem2 + lrem5)) + tail) := by
  omega

private theorem kvl_b_cur {n cur T0 R0 sz srest lrest : ℕ}
    (h0 : T0 + R0 ≤ n) (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) :
    cur ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_dis {n cur T0 R0 sz dis app sw srest lrest dis_pk : ℕ}
    (h0 : T0 + R0 ≤ n) (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur)
    (hsz : sz = dis + app + sw)
    (hdp : dis_pk ≤ cur - T0 - R0 + 2 * (T0 + R0) + dis) :
    dis_pk ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_sw {n cur T0 R0 T1 R1 lrem1 sz dis app sw lflat srest lrest sw_pk : ℕ}
    (h1 : T1 + R1 ≤ n) (hrem1 : lrem1 ≤ dis) (hlflat : lflat = 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hsp : sw_pk ≤ cur - T0 - R0 + T1 + R1 + lrem1 - T1 - R1 - lrem1 + 2 * (T1 + R1) + lrem1 +
      2 * lflat) :
    sw_pk ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_ins {n cur T0 R0 T2 R2 lrem2 lreins sz dis app sw lapp srest lrest ins_pk : ℕ}
    (h2 : T2 + R2 ≤ n) (hreins : lreins ≤ 2 * sw)
    (hrem2 : lrem2 ≤ dis + 2 * sw) (hlapp : lapp ≤ app + 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hip : ins_pk ≤ cur - T0 - R0 + T2 + R2 + lrem2 + lreins - T2 - R2 + T2 + 2 * (R2 + lapp)) :
    ins_pk ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_frReins {n cur T0 R0 T2 R2 R3 lrem2 lreins sz dis app sw srest lrest : ℕ}
    (h3 : T2 + R3 ≤ n) (hreins : lreins ≤ 2 * sw)
    (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw) :
    cur - T0 - R0 + T2 + R2 + lrem2 + lreins - T2 - R2 + T2 + R3 ≤
      cur - T0 - R0 - (sz + srest) - (lrest + 1) +
        2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_ref {n cur T0 R0 T2 R3 lrem2 sz dis app sw srest lrest ref_pk : ℕ}
    (h3 : T2 + R3 ≤ n) (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hrp : ref_pk ≤ cur - T0 - R0 + T2 + R3 + lrem2 - T2 - R3 + 2 * (T2 + R3) +
      (dis + app + 2 * sw) + 1) :
    ref_pk ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_swd {n cur T0 R0 T4 R4 lrem2 ladd4 sz dis app sw srest lrest swd_pk : ℕ}
    (h4 : T4 + R4 ≤ n) (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hadd4 : ladd4 ≤ dis + app + 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hswp : swd_pk ≤ cur - T0 - R0 + T4 + R4 + lrem2 + ladd4 - T4 - R4 - ladd4 + 2 * (T4 + R4) +
      ladd4 + 2 * (app + 2 * sw)) :
    swd_pk ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_frBatch
    {n cur T0 R0 T4 R4 T5 R5 lrem2 ladd4 ladd5 lrem5 sz dis app sw srest lrest : ℕ}
    (h5 : T5 + R5 ≤ n) (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hadd4 : ladd4 ≤ dis + app + 2 * sw) (hadd5 : ladd5 ≤ ladd4 + (app + 2 * sw))
    (hrem5 : lrem5 ≤ app + 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw) :
    cur - T0 - R0 + T4 + R4 + lrem2 + ladd4 - T4 - R4 - ladd4 + T5 + R5 + ladd5 + lrem5 ≤
      cur - T0 - R0 - (sz + srest) - (lrest + 1) +
        2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_recPk
    {n cur T0 R0 T5 R5 lrem2 ladd4 ladd5 lrem5 sz dis app sw srest lrest rec_pk : ℕ}
    (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hadd4 : ladd4 ≤ dis + app + 2 * sw) (hadd5 : ladd5 ≤ ladd4 + (app + 2 * sw))
    (hrem5 : lrem5 ≤ app + 2 * sw)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hrpk : rec_pk ≤ cur - T0 - R0 - (sz + 1) + T5 + R5 + lrem2 + ladd5 + lrem5 -
      T5 - R5 - srest - lrest + 2 * n + 10 * srest + lrest + 1) :
    rec_pk ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_recLv0
    {n cur T0 R0 T5 R5 lrem2 ladd4 ladd5 lrem5 sz dis app sw srest lrest tail rec_lv : ℕ}
    (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hadd4 : ladd4 ≤ dis + app + 2 * sw) (hadd5 : ladd5 ≤ ladd4 + (app + 2 * sw))
    (hrem5 : lrem5 ≤ app + 2 * sw) (htail : tail ≤ lrest + 10 * srest)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hrlv : rec_lv = cur - T0 - R0 - (sz + 1) + T5 + R5 + lrem2 + ladd5 + lrem5 -
      T5 - R5 - srest - lrest + tail) :
    rec_lv ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

private theorem kvl_b_recLv
    {n cur T0 R0 T5 R5 lrem2 ladd4 ladd5 lrem5 sz dis app sw srest lrest tail rec_lv : ℕ}
    (hrem2 : lrem2 ≤ dis + 2 * sw)
    (hadd4 : ladd4 ≤ dis + app + 2 * sw) (hadd5 : ladd5 ≤ ladd4 + (app + 2 * sw))
    (hrem5 : lrem5 ≤ app + 2 * sw) (htail : tail ≤ lrest + 10 * srest)
    (hc : T0 + R0 + (sz + srest) + (lrest + 1) ≤ cur) (hsz : sz = dis + app + sw)
    (hrlv : rec_lv = cur - T0 - R0 - (sz + 1) + T5 + R5 + lrem2 + ladd5 + lrem5 -
      T5 - R5 - srest - lrest + tail) :
    rec_lv + 1 ≤ cur - T0 - R0 - (sz + srest) - (lrest + 1) +
      2 * n + 10 * (sz + srest) + (lrest + 1) + 1 := by omega

/-- Specification of `kVorVisSweepLoop`: maintains the top-`k` two-tree invariant, proves exact
reconstructed `kVorVisLabel` agreement on open intervals, and establishes `O((∑|b| + |B|) log n)`
time and `O(n + ∑|b| + |B|)` heap space independent of `k`. -/
private theorem kVorVisSweepLoop_spec (T : Terrain n) (P : Finset (Fin n)) (k : ℕ)
    (keyOfEdge : ℕ → ℝ → Fin n → ℝ)
    (hkey : ∀ (e : ℕ) (hk : e + 1 < n) (t : ℝ),
      T.x ⟨e, by omega⟩ ≤ t → t ≤ T.x ⟨e + 1, hk⟩ →
      ∀ i, keyOfEdge e t i = dist (T.vertices i) (T.point t))
    (allBatches : List (EventBatch n))
    (hconst_v : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, T.visibleFinset P s = T.visibleFinset P t)
    (hstep_v : ∀ (b : EventBatch n) (a c : ℝ),
      b ∈ allBatches → T.xMin ≤ a → a < b.q → b.q < c → c ≤ T.xMax →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo a b.q) →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo b.q c) →
      T.visibleFinset P ((b.q + c) / 2) =
        (T.visibleFinset P ((a + b.q) / 2) \ b.dis.toFinset) ∪ b.app.toFinset)
    (hmetric : T.MetricBatchValid P (fun i t ↦ dist (T.vertices i) (T.point t)) allBatches)
    (hnotie : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ allBatches, bt.q ∉ Set.Ioo a b) →
      ∀ u ∈ Set.Ioo a b, ∀ i ∈ T.visibleFinset P u, ∀ j ∈ T.visibleFinset P u, i ≠ j →
        dist (T.vertices i) (T.point u) ≠ dist (T.vertices j) (T.point u)) :
    let d : Fin n → ℝ → ℝ := fun i t ↦ dist (T.vertices i) (T.point t)
    ∀ (batches : List (EventBatch n)) (HTop HRest : AVLTree (Fin n)) (cntTop kCur : ℕ)
      (qPrev : ℝ),
      (∀ b ∈ batches, b ∈ allBatches) →
      batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) →
      T.xMin ≤ qPrev →
      (∀ b ∈ batches, qPrev < b.q) →
      (∀ b ∈ batches, b.q < T.xMax) →
      KNoEventGap T.xMax allBatches qPrev batches →
      (∀ bt ∈ allBatches, qPrev < bt.q → ∃ b ∈ batches, b.q = bt.q) →
      let qCur := match batches with | [] => T.xMax | b :: _ => b.q
      let tCur := (qPrev + qCur) / 2
      (∃ hk : kCur + 1 < n, T.x ⟨kCur, by omega⟩ ≤ tCur ∧ tCur ≤ T.x ⟨kCur + 1, hk⟩) →
      let loCur := distLinearOrder d tCur
      @AVLTree.Valid (Fin n) loCur HTop →
      @AVLTree.Valid (Fin n) loCur HRest →
      Disjoint (@AVLTree.elements (Fin n) loCur HTop) (@AVLTree.elements (Fin n) loCur HRest) →
      @AVLTree.elements (Fin n) loCur HTop ∪ @AVLTree.elements (Fin n) loCur HRest =
        T.visibleFinset P tCur →
      cntTop = (@AVLTree.elements (Fin n) loCur HTop).card →
      cntTop = min k (T.visibleFinset P tCur).card →
      (∀ a ∈ @AVLTree.elements (Fin n) loCur HTop, ∀ b ∈ @AVLTree.elements (Fin n) loCur HRest,
        @LT.lt (Fin n) loCur.toLT a b) →
      let res := T.kVorVisSweepLoop keyOfEdge k HTop HRest cntTop kCur tCur batches
      let segs := reconstructKVorVisAux qPrev T.xMax (@AVLTree.elements (Fin n) loCur HTop) res.ret
      res.time ≤ (batches.map EventBatch.size).sum * (68 * Nat.clog 2 n + 102) +
        batches.length * (19 * Nat.clog 2 n + 28) ∧
      (res.ret.map fun u ↦ 1 + u.added.length + u.removed.length).sum ≤
        batches.length + 10 * (batches.map EventBatch.size).sum ∧
      IsContiguousDecomp qPrev T.xMax segs ∧
      (∀ seg ∈ segs, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.kVorVisLabel P k t = some seg.2.2) ∧
      ∀ cur, HTop.numNodes + HRest.numNodes +
          (batches.map EventBatch.size).sum + batches.length ≤ cur →
        let base := cur - HTop.numNodes - HRest.numNodes -
          (batches.map EventBatch.size).sum - batches.length
        (res.heap cur).1 =
          base + (res.ret.map fun u ↦ 1 + u.added.length + u.removed.length).sum ∧
        (res.heap cur).2 ≤
          base + 2 * n + 10 * (batches.map EventBatch.size).sum + batches.length + 1 := by
  intro d batches
  induction batches with
  | nil =>
    intro HTop HRest cntTop kCur qPrev _ _ hmin _ _ hno _
    dsimp only
    intro _hkCur hvT hvR hdisj hunion hcnt hmink hsep
    have hq_lt : qPrev < T.xMax := hno.1
    set tCur := (qPrev + T.xMax) / 2
    have htm : tCur ∈ Set.Ioo qPrev T.xMax :=
      ⟨by dsimp only [tCur]; linarith, by dsimp only [tCur]; linarith⟩
    have hHn : HTop.numNodes + HRest.numNodes ≤ n :=
      @two_trees_fin_numNodes_le n (distLinearOrder d tCur) HTop HRest hvT hvR hdisj
    simp only [kVorVisSweepLoop, TimeSpaceM.time_bind, TimeSpaceM.time_free, TimeSpaceM.time_pure,
      TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, reconstructKVorVisAux_nil,
      List.map_nil, List.sum_nil, List.length_nil, zero_mul, mul_zero, add_zero, le_rfl,
      isContiguousDecomp_singleton, List.mem_singleton, true_and, and_true]
    refine ⟨hq_lt, ?_, fun cur hcur ↦ ?_⟩
    · rintro seg rfl t ht
      rw [T.kVorVisLabel_eq_some_iff, T.isKClosestVisible_iff]
      have hVeq := hconst_v qPrev T.xMax hmin hq_lt le_rfl hno.2 tCur htm t ht
      have hord := hmetric.1 qPrev T.xMax hmin hq_lt le_rfl hno.2 tCur htm t ht
      have hsub_tCur : @AVLTree.elements (Fin n) (distLinearOrder d tCur) HTop ⊆
          T.visibleFinset P tCur := by rw [← hunion]; exact Finset.subset_union_left
      refine ⟨hVeq ▸ hsub_tCur, by rw [← hVeq, ← hcnt, hmink], fun i hi j hj hj_not ↦ ?_⟩
      have hj_cur : j ∈ T.visibleFinset P tCur := hVeq ▸ hj
      have hjR : j ∈ @AVLTree.elements (Fin n) (distLinearOrder d tCur) HRest := by
        rw [← hunion, Finset.mem_union] at hj_cur
        exact hj_cur.resolve_left hj_not
      have hlt_cur : @LT.lt (Fin n) (distLinearOrder d tCur).toLT i j := hsep i hi j hjR
      have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
      have hdi_lt : d i tCur < d j tCur := by
        rcases (distLinearOrder_lt d tCur i j).mp hlt_cur with h | ⟨heq, _⟩
        · exact h
        · exact absurd heq (hnotie qPrev T.xMax hmin hq_lt le_rfl hno.2 tCur htm i (hsub_tCur hi)
            j hj_cur hij)
      exact (hord i (hsub_tCur hi) j hj_cur hij).mp hdi_lt
    · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
      exact ⟨by omega, by omega⟩
  | cons b rest ih =>
    intro HTop HRest cntTop kCur qPrev hsub hpair hmin hgt hlt hno hcov
    dsimp only
    intro hkCur hvT hvR hdisj hunion hcnt hmink hsep
    obtain ⟨hb_rest, hrest_pair⟩ := List.pairwise_cons.mp hpair
    have hb_in : b ∈ allBatches := hsub b (List.mem_cons_self ..)
    have hq_lt_b : qPrev < b.q := hgt b (List.mem_cons_self ..)
    have hb_lt_max : b.q < T.xMax := hlt b (List.mem_cons_self ..)
    set qNext := match rest with | [] => T.xMax | b' :: _ => b'.q
    have hb_lt_next : b.q < qNext := by
      cases rest with
      | nil => exact hb_lt_max
      | cons b' _ => exact hb_rest b' (List.mem_cons_self ..)
    have hqNext_le : qNext ≤ T.xMax := by
      cases rest with
      | nil => exact le_rfl
      | cons b' _ => exact le_of_lt (hlt b' (List.mem_cons_of_mem b (List.mem_cons_self ..)))
    have hno_next : ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo b.q qNext := by
      intro bt hbt hmem
      obtain ⟨b', hb'_in, hb'_eq⟩ := hcov bt hbt (lt_trans hq_lt_b hmem.1)
      rcases List.mem_cons.mp hb'_in with rfl | hb'_rest
      · linarith [hmem.1]
      · cases rest with
        | nil => exact List.not_mem_nil hb'_rest
        | cons b1 tail =>
          rcases List.mem_cons.mp hb'_rest with rfl | hb'_tail
          · exact lt_irrefl _ (hb'_eq ▸ hmem.2)
          · have hlt1 := (List.pairwise_cons.mp hrest_pair).1 b' hb'_tail
            dsimp only [qNext] at hmem; linarith [hmem.2]
    set tCur := (qPrev + b.q) / 2
    set tNext := (b.q + qNext) / 2
    have htNext_dom : tNext ∈ T.domain := by
      rw [T.mem_domain_iff]
      exact ⟨by dsimp only [tNext]; linarith [le_trans hmin (le_of_lt hq_lt_b)],
        by dsimp only [tNext]; linarith⟩
    have hfe := T.findEdgeS_spec htNext_dom
    set kNext := (T.findEdgeS tNext).ret
    have hkeyCur_fun : keyOfEdge kCur tCur = fun i ↦ d i tCur := by
      obtain ⟨hk, hlo, hhi⟩ := hkCur; funext i; exact hkey kCur hk tCur hlo hhi i
    have hkeyNext_fun : keyOfEdge kNext tNext = fun i ↦ d i tNext := by
      obtain ⟨hk, hlo, hhi⟩ := hfe.2.1; funext i; exact hkey kNext hk tNext hlo hhi i
    let loCur : LinearOrder (Fin n) := keyLinearOrder (keyOfEdge kCur tCur)
    let loNext : LinearOrder (Fin n) := keyLinearOrder (keyOfEdge kNext tNext)
    have hloCur_eq : loCur = distLinearOrder d tCur :=
      keyLinearOrder_eq_distLinearOrder d hkeyCur_fun
    have hloNext_eq : loNext = distLinearOrder d tNext :=
      keyLinearOrder_eq_distLinearOrder d hkeyNext_fun
    have hvT_cur : @AVLTree.Valid (Fin n) loCur HTop := hloCur_eq ▸ hvT
    have hvR_cur : @AVLTree.Valid (Fin n) loCur HRest := hloCur_eq ▸ hvR
    have hdisj_cur : Disjoint (@AVLTree.elements (Fin n) loCur HTop)
        (@AVLTree.elements (Fin n) loCur HRest) := by
      rw [avlTree_elements_eq loCur (distLinearOrder d tCur) HTop,
        avlTree_elements_eq loCur (distLinearOrder d tCur) HRest]
      exact hdisj
    have hunion_cur : @AVLTree.elements (Fin n) loCur HTop ∪
        @AVLTree.elements (Fin n) loCur HRest = T.visibleFinset P tCur := by
      rw [avlTree_elements_eq loCur (distLinearOrder d tCur) HTop,
        avlTree_elements_eq loCur (distLinearOrder d tCur) HRest]
      exact hunion
    have hcnt_cur : cntTop = (@AVLTree.elements (Fin n) loCur HTop).card := by
      rw [avlTree_elements_eq loCur (distLinearOrder d tCur) HTop]; exact hcnt
    have hsep_cur : ∀ a ∈ @AVLTree.elements (Fin n) loCur HTop,
        ∀ z ∈ @AVLTree.elements (Fin n) loCur HRest, @LT.lt (Fin n) loCur.toLT a z := by
      intro a ha z hz
      rw [avlTree_elements_eq loCur (distLinearOrder d tCur) HTop] at ha
      rw [avlTree_elements_eq loCur (distLinearOrder d tCur) HRest] at hz
      rw [hloCur_eq]; exact hsep a ha z hz
    set H := 2 * Nat.clog 2 n + 2
    have hH_cur : ∀ t : AVLTree (Fin n), @AVLTree.Valid (Fin n) loCur t → t.cachedHeight ≤ H :=
      fun _ hv ↦ @avlTree_fin_height_le n loCur _ hv
    have hH_next : ∀ t : AVLTree (Fin n), @AVLTree.Valid (Fin n) loNext t → t.cachedHeight ≤ H :=
      fun _ hv ↦ @avlTree_fin_height_le n loNext _ hv
    have hdis := @eraseDisFromPairS_spec (Fin n) loCur H hH_cur b.dis HTop HRest cntTop []
      hvT_cur hvR_cur hdisj_cur hcnt_cur
    dsimp only at hdis
    set r1 := @eraseDisFromPairS (Fin n) loCur b.dis HTop HRest cntTop []
    set HTop1 := r1.ret.1; set HRest1 := r1.ret.2.1
    set cnt1 := r1.ret.2.2.1; set rem1 := r1.ret.2.2.2
    have hsw := @eraseSwapsFromPairS_spec (Fin n) loCur H hH_cur (flattenSwapEndpoints b.swaps)
      HTop1 HRest1 cnt1 rem1 [] hdis.2.1 hdis.2.2.1 hdis.2.2.2.1 hdis.2.2.2.2.1
    dsimp only at hsw
    set r2 := @eraseSwapsFromPairS (Fin n) loCur (flattenSwapEndpoints b.swaps) HTop1 HRest1
      cnt1 rem1 []
    set HTop2 := r2.ret.1; set HRest2 := r2.ret.2.1
    set cnt2 := r2.ret.2.2.1; set rem2 := r2.ret.2.2.2.1; set reins := r2.ret.2.2.2.2
    have hflat_len : (flattenSwapEndpoints b.swaps).length = 2 * b.swaps.length :=
      flattenSwapEndpoints_length b.swaps
    have hT2_sub : @AVLTree.elements (Fin n) loCur HTop2 ⊆
        T.visibleFinset P tCur \ b.dis.toFinset := by
      intro x hx
      rw [hsw.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
      exact ⟨hunion_cur ▸ Finset.mem_union_left _ hx.1.1, hx.1.2⟩
    have hR2_sub : @AVLTree.elements (Fin n) loCur HRest2 ⊆
        T.visibleFinset P tCur \ b.dis.toFinset := by
      intro x hx
      rw [hsw.2.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
      exact ⟨hunion_cur ▸ Finset.mem_union_right _ hx.1.1, hx.1.2⟩
    have hT2_nosw : ∀ x ∈ @AVLTree.elements (Fin n) loCur HTop2,
        ∀ p ∈ b.swaps, x ≠ p.1 ∧ x ≠ p.2 := by
      intro x hx p hp
      rw [hsw.2.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx
      exact ⟨fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inl h⟩),
        fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inr h⟩)⟩
    have hR2_nosw : ∀ x ∈ @AVLTree.elements (Fin n) loCur HRest2,
        ∀ p ∈ b.swaps, x ≠ p.1 ∧ x ≠ p.2 := by
      intro x hx p hp
      rw [hsw.2.2.2.2.2.2.2.2.1] at hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx
      exact ⟨fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inl h⟩),
        fun h ↦ hx.2 ((mem_flattenSwapEndpoints b.swaps x).mpr ⟨p, hp, Or.inr h⟩)⟩
    have hT2_eq_sdiff : @AVLTree.elements (Fin n) loCur HTop2 =
        @AVLTree.elements (Fin n) loCur HTop \ rem2.toFinset := by
      ext x
      rw [hsw.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.1]
      simp only [Finset.mem_sdiff, List.mem_toFinset, hsw.2.2.2.2.2.2.2.2.2.1,
        hdis.2.2.2.2.2.2.2.2, List.not_mem_nil, false_or, hdis.2.2.2.2.2.2.1]
      tauto
    have hT2_v_next : @AVLTree.Valid (Fin n) loNext HTop2 :=
      avlTree_valid_transfer loCur loNext hsw.2.1 fun i hi j hj hlt_ij ↦ by
        have hlt_d : (@LT.lt (Fin n) (distLinearOrder d tCur).toLT i j) := by
          rw [← hloCur_eq]; exact hlt_ij
        have hres := hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
          i (hT2_sub hi) j (hT2_sub hj) (hT2_nosw i hi) (hT2_nosw j hj) hlt_d
        rw [hloNext_eq]; exact hres
    have hR2_v_next : @AVLTree.Valid (Fin n) loNext HRest2 :=
      avlTree_valid_transfer loCur loNext hsw.2.2.1 fun i hi j hj hlt_ij ↦ by
        have hlt_d : (@LT.lt (Fin n) (distLinearOrder d tCur).toLT i j) := by
          rw [← hloCur_eq]; exact hlt_ij
        have hres := hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
          i (hR2_sub hi) j (hR2_sub hj) (hR2_nosw i hi) (hR2_nosw j hj) hlt_d
        rw [hloNext_eq]; exact hres
    have hT2_el_eq : @AVLTree.elements (Fin n) loNext HTop2 =
        @AVLTree.elements (Fin n) loCur HTop2 := avlTree_elements_eq loNext loCur HTop2
    have hR2_el_eq : @AVLTree.elements (Fin n) loNext HRest2 =
        @AVLTree.elements (Fin n) loCur HRest2 := avlTree_elements_eq loNext loCur HRest2
    have hdisj2_next : Disjoint (@AVLTree.elements (Fin n) loNext HTop2)
        (@AVLTree.elements (Fin n) loNext HRest2) := by
      rw [hT2_el_eq, hR2_el_eq]; exact hsw.2.2.2.1
    have hsep2_next : ∀ a ∈ @AVLTree.elements (Fin n) loNext HTop2,
        ∀ z ∈ @AVLTree.elements (Fin n) loNext HRest2, @LT.lt (Fin n) loNext.toLT a z := by
      intro a ha z hz
      rw [hT2_el_eq] at ha; rw [hR2_el_eq] at hz
      have ha_old : a ∈ @AVLTree.elements (Fin n) loCur HTop := by
        rw [hsw.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.1] at ha
        simp only [Finset.mem_sdiff] at ha; exact ha.1.1
      have hz_old : z ∈ @AVLTree.elements (Fin n) loCur HRest := by
        rw [hsw.2.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1] at hz
        simp only [Finset.mem_sdiff] at hz; exact hz.1.1
      have hlt_d : (@LT.lt (Fin n) (distLinearOrder d tCur).toLT a z) := by
        rw [← hloCur_eq]; exact hsep_cur a ha_old z hz_old
      have hres := hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
        a (hT2_sub ha) z (hR2_sub hz) (hT2_nosw a ha) (hR2_nosw z hz) hlt_d
      rw [hloNext_eq]; exact hres
    have hinsR := @insertIntoRestS_spec (Fin n) loNext H hH_next (reins ++ b.app) HTop2 HRest2
      hT2_v_next hR2_v_next hdisj2_next
    dsimp only at hinsR
    set HRest3 := (@insertIntoRestS (Fin n) loNext (reins ++ b.app) HTop2 HRest2).ret
    have hunion3 : @AVLTree.elements (Fin n) loNext HTop2 ∪
        @AVLTree.elements (Fin n) loNext HRest3 = T.visibleFinset P tNext := by
      set A := @AVLTree.elements (Fin n) loCur HTop
      set B := @AVLTree.elements (Fin n) loCur HRest
      have huAB : A ∪ B = T.visibleFinset P tCur := hunion_cur
      rw [hinsR.2.2.2.1, hT2_el_eq, hR2_el_eq,
        hstep_v b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next, ← huAB]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
        hsw.2.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.2.2.2,
        hdis.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1, List.not_mem_nil, false_or]
      constructor
      · rintro (⟨⟨hA, hnd⟩, _⟩ | ⟨⟨hB, hnd⟩, _⟩ | ⟨(⟨⟨hA, hnd⟩ | ⟨hB, hnd⟩, _⟩ | happ), _⟩)
        · exact Or.inl ⟨Or.inl hA, hnd⟩
        · exact Or.inl ⟨Or.inr hB, hnd⟩
        · exact Or.inl ⟨Or.inl hA, hnd⟩
        · exact Or.inl ⟨Or.inr hB, hnd⟩
        · exact Or.inr happ
      · rintro (⟨hA | hB, hnd⟩ | happ)
        · exact if hs : x ∈ flattenSwapEndpoints b.swaps then
            Or.inr (Or.inr ⟨Or.inl ⟨Or.inl ⟨hA, hnd⟩, hs⟩, fun h ↦ h.2 hs⟩)
          else Or.inl ⟨⟨hA, hnd⟩, hs⟩
        · exact if hs : x ∈ flattenSwapEndpoints b.swaps then
            Or.inr (Or.inr ⟨Or.inl ⟨Or.inr ⟨hB, hnd⟩, hs⟩, fun h ↦ h.2 hs⟩)
          else Or.inr (Or.inl ⟨⟨hB, hnd⟩, hs⟩)
        · exact if h1 : (x ∈ A ∧ x ∉ b.dis) ∧ x ∉ flattenSwapEndpoints b.swaps then
            Or.inl h1 else Or.inr (Or.inr ⟨Or.inr happ, h1⟩)
    have hbad3_sub : @badRest (Fin n) loNext HTop2 HRest3 ⊆
        @List.toFinset (Fin n) loNext.toDecidableEq (reins ++ b.app) := by
      intro z hz
      simp only [mem_badRest, hinsR.2.2.2.1, Finset.mem_union, Finset.mem_sdiff] at hz
      rcases hz.1 with hzR2 | ⟨hz_in, _⟩
      · obtain ⟨a, haT2, hza⟩ := hz.2
        exact absurd hza (@lt_asymm (Fin n) loNext.toPreorder _ _ (hsep2_next a haT2 z hzR2))
      · exact hz_in
    have hbad3_card : (@badRest (Fin n) loNext HTop2 HRest3).card ≤
        b.app.length + 2 * b.swaps.length := by
      have h1 := Finset.card_le_card hbad3_sub
      have h2 := @List.toFinset_card_le (Fin n) loNext.toDecidableEq (reins ++ b.app)
      have h3 : (reins ++ b.app).length = reins.length + b.app.length := List.length_append
      have h4 := hsw.2.2.2.2.2.2.1
      simp only [List.length_nil, zero_add] at h4
      omega
    have hcnt2_le : cnt2 ≤ k := by
      have hle_top : (@AVLTree.elements (Fin n) loCur HTop2).card ≤
          (@AVLTree.elements (Fin n) loCur HTop).card :=
        Finset.card_le_card (by rw [hT2_eq_sdiff]; exact Finset.sdiff_subset)
      rw [hsw.2.2.2.2.1]; omega
    have hrefill_fuel : min (k - cnt2) (@AVLTree.elements (Fin n) loNext HRest3).card ≤
        b.dis.length + b.app.length + 2 * b.swaps.length := by
      by_cases hk_full : cntTop = k
      · have hrem_le : cntTop - cnt2 ≤ rem2.length := by
          rw [hcnt_cur, hsw.2.2.2.2.1, hT2_eq_sdiff]
          have h1 := Finset.card_le_card_sdiff_add_card (s := @AVLTree.elements (Fin n) loCur HTop)
            (t := rem2.toFinset)
          have h2 := List.toFinset_card_le rem2
          omega
        have hrem2_len : rem2.length ≤ b.dis.length + 2 * b.swaps.length := by
          have h1 := hdis.2.2.2.2.2.1; have h2 := hsw.2.2.2.2.2.1
          simp only [List.length_nil, zero_add] at h1; omega
        exact le_trans (min_le_left ..) (by omega)
      · have hR_emp : @AVLTree.elements (Fin n) loCur HRest = ∅ := by
          have hcard_u : (@AVLTree.elements (Fin n) loCur HTop).card +
              (@AVLTree.elements (Fin n) loCur HRest).card = (T.visibleFinset P tCur).card := by
            rw [← hunion_cur, Finset.card_union_of_disjoint hdisj_cur]
          exact Finset.card_eq_zero.mp (by omega)
        have hR2_emp : @AVLTree.elements (Fin n) loNext HRest2 = ∅ := by
          rw [hR2_el_eq, hsw.2.2.2.2.2.2.2.2.1, hdis.2.2.2.2.2.2.2.1, hR_emp]; simp
        have hR3_card : (@AVLTree.elements (Fin n) loNext HRest3).card ≤
            b.app.length + 2 * b.swaps.length := by
          rw [hinsR.2.2.2.1, hR2_emp, @Finset.empty_union (Fin n) loNext.toDecidableEq]
          have h1 := Finset.card_le_card (@Finset.sdiff_subset (Fin n) loNext.toDecidableEq
            (@List.toFinset (Fin n) loNext.toDecidableEq (reins ++ b.app))
            (@AVLTree.elements (Fin n) loNext HTop2))
          have h2 := @List.toFinset_card_le (Fin n) loNext.toDecidableEq (reins ++ b.app)
          have h3 : (reins ++ b.app).length = reins.length + b.app.length := List.length_append
          have h4 := hsw.2.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at h4; omega
        exact le_trans (min_le_right ..) (by omega)
    set fuelRefill := b.dis.length + b.app.length + 2 * b.swaps.length
    have href := @refillTopS_spec (Fin n) loNext H hH_next k fuelRefill HTop2 HRest3 cnt2 []
      hT2_v_next hinsR.2.1 hinsR.2.2.1 (by rw [hT2_el_eq]; exact hsw.2.2.2.2.1) hcnt2_le
      hrefill_fuel (by simp) (by simp)
    dsimp only at href
    set r4 := @refillTopS (Fin n) loNext k fuelRefill HTop2 HRest3 cnt2 []
    set HTop4 := r4.ret.1; set HRest4 := r4.ret.2.1
    set cnt4 := r4.ret.2.2.1; set add4 := r4.ret.2.2.2
    set fuelSwap := b.app.length + 2 * b.swaps.length
    have hswd := @swapDownS_spec (Fin n) loNext H hH_next (@AVLTree.elements (Fin n) loNext HTop2)
      fuelSwap HTop4 HRest4 add4 [] href.2.1 href.2.2.1 href.2.2.2.1
      (le_trans href.2.2.2.2.2.2.2.2.2.2.2.2.1 hbad3_card)
      href.2.2.2.2.2.2.2.2.2.1 href.2.2.2.2.2.2.2.2.2.2.1 (by simp)
      (by simp [href.2.2.2.2.2.2.2.1])
    dsimp only at hswd
    set r5 := @swapDownS (Fin n) loNext fuelSwap HTop4 HRest4 add4 []
    set HTop5 := r5.ret.1; set HRest5 := r5.ret.2.1
    set add5 := r5.ret.2.2.1; set rem5 := r5.ret.2.2.2
    have hunion5 : @AVLTree.elements (Fin n) loNext HTop5 ∪
        @AVLTree.elements (Fin n) loNext HRest5 = T.visibleFinset P tNext := by
      rw [← hunion3]; ext x
      have h1 := Finset.ext_iff.mp hswd.2.2.2.2.2.1 x
      have h2 := Finset.ext_iff.mp href.2.2.2.2.2.2.1 x
      simp only [Finset.mem_union] at h1 h2 ⊢; exact h1.trans h2
    have hcnt5 : cnt4 = (@AVLTree.elements (Fin n) loNext HTop5).card := by
      rw [hswd.2.2.2.2.1, href.2.2.2.2.1]
    have hmink5 : cnt4 = min k (T.visibleFinset P tNext).card := by
      rw [href.2.2.2.2.2.1, ← hunion3, Finset.card_union_of_disjoint hinsR.2.2.1]
    have hnext_set : (@AVLTree.elements (Fin n) (distLinearOrder d tCur) HTop \
        (rem2 ++ rem5).toFinset) ∪ add5.toFinset =
        @AVLTree.elements (Fin n) (distLinearOrder d tNext) HTop5 := by
      rw [← avlTree_elements_eq loCur (distLinearOrder d tCur) HTop,
        ← avlTree_elements_eq loNext (distLinearOrder d tNext) HTop5]
      ext x
      have h5 := Finset.ext_iff.mp hswd.2.2.2.2.2.2.2.1 x
      have h2 := Finset.ext_iff.mp hT2_eq_sdiff x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
        hT2_el_eq] at h5 h2 ⊢
      rw [h5, h2]
      exact ⟨fun h ↦ h.elim (fun ⟨hT, hnr⟩ ↦ Or.inl ⟨⟨hT, fun h ↦ hnr (Or.inl h)⟩,
        fun h ↦ hnr (Or.inr h)⟩) Or.inr,
        fun h ↦ h.elim (fun ⟨⟨hT, h1⟩, h2⟩ ↦ Or.inl ⟨hT, fun h ↦ h.elim h1 h2⟩) Or.inr⟩
    have hcov_rest : ∀ bt ∈ allBatches, b.q < bt.q → ∃ b' ∈ rest, b'.q = bt.q := by
      intro bt hbt hlt_bt
      obtain ⟨b', hb'_in, hb'_eq⟩ := hcov bt hbt (lt_trans hq_lt_b hlt_bt)
      rcases List.mem_cons.mp hb'_in with rfl | hb'_rest
      · linarith
      · exact ⟨b', hb'_rest, hb'_eq⟩
    have hno_rest : KNoEventGap T.xMax allBatches b.q rest := by
      cases rest with
      | nil => exact ⟨hb_lt_max, hno_next⟩
      | cons b' _ => exact hno_next
    have hHTop5_v_d : @AVLTree.Valid (Fin n) (distLinearOrder d tNext) HTop5 :=
      hloNext_eq ▸ hswd.2.1
    have hHRest5_v_d : @AVLTree.Valid (Fin n) (distLinearOrder d tNext) HRest5 :=
      hloNext_eq ▸ hswd.2.2.1
    have hdisj5_d : Disjoint (@AVLTree.elements (Fin n) (distLinearOrder d tNext) HTop5)
        (@AVLTree.elements (Fin n) (distLinearOrder d tNext) HRest5) := by
      rw [← avlTree_elements_eq loNext (distLinearOrder d tNext) HTop5,
        ← avlTree_elements_eq loNext (distLinearOrder d tNext) HRest5]
      exact hswd.2.2.2.1
    have hunion5_d : @AVLTree.elements (Fin n) (distLinearOrder d tNext) HTop5 ∪
        @AVLTree.elements (Fin n) (distLinearOrder d tNext) HRest5 = T.visibleFinset P tNext := by
      rw [← avlTree_elements_eq loNext (distLinearOrder d tNext) HTop5,
        ← avlTree_elements_eq loNext (distLinearOrder d tNext) HRest5]
      exact hunion5
    have hcnt5_d : cnt4 = (@AVLTree.elements (Fin n) (distLinearOrder d tNext) HTop5).card := by
      rw [← avlTree_elements_eq loNext (distLinearOrder d tNext) HTop5]; exact hcnt5
    have hsep5_d : ∀ a ∈ @AVLTree.elements (Fin n) (distLinearOrder d tNext) HTop5,
        ∀ z ∈ @AVLTree.elements (Fin n) (distLinearOrder d tNext) HRest5,
          @LT.lt (Fin n) (distLinearOrder d tNext).toLT a z := by
      intro a ha z hz
      rw [← avlTree_elements_eq loNext (distLinearOrder d tNext) HTop5] at ha
      rw [← avlTree_elements_eq loNext (distLinearOrder d tNext) HRest5] at hz
      rw [← hloNext_eq]; exact hswd.2.2.2.2.2.2.1 a ha z hz
    have hrec := ih HTop5 HRest5 cnt4 kNext b.q (fun x hx ↦ hsub x (List.mem_cons_of_mem b hx))
      hrest_pair (le_trans hmin (le_of_lt hq_lt_b)) hb_rest
      (fun x hx ↦ hlt x (List.mem_cons_of_mem b hx)) hno_rest hcov_rest hfe.2.1 hHTop5_v_d
      hHRest5_v_d hdisj5_d hunion5_d hcnt5_d hmink5 hsep5_d
    dsimp only at hrec
    have hcur_agree : ∀ t ∈ Set.Ioo qPrev b.q,
        T.kVorVisLabel P k t = some (@AVLTree.elements (Fin n) (distLinearOrder d tCur) HTop) := by
      intro t ht
      rw [T.kVorVisLabel_eq_some_iff, T.isKClosestVisible_iff]
      have htm : tCur ∈ Set.Ioo qPrev b.q :=
        ⟨by dsimp only [tCur]; linarith, by dsimp only [tCur]; linarith⟩
      have hVeq := hconst_v qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm t ht
      have hord := hmetric.1 qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm t ht
      have hsub_tCur : @AVLTree.elements (Fin n) (distLinearOrder d tCur) HTop ⊆
          T.visibleFinset P tCur := by
        rw [← hunion]; exact Finset.subset_union_left
      refine ⟨hVeq ▸ hsub_tCur, by rw [← hVeq, ← hcnt, hmink], fun i hi j hj hj_not ↦ ?_⟩
      have hj_cur : j ∈ T.visibleFinset P tCur := hVeq ▸ hj
      have hjR : j ∈ @AVLTree.elements (Fin n) (distLinearOrder d tCur) HRest := by
        rw [← hunion, Finset.mem_union] at hj_cur
        exact hj_cur.resolve_left hj_not
      have hlt_cur : @LT.lt (Fin n) (distLinearOrder d tCur).toLT i j := hsep i hi j hjR
      have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
      have hdi_lt : d i tCur < d j tCur := by
        rcases (distLinearOrder_lt d tCur i j).mp hlt_cur with h | ⟨heq, _⟩
        · exact h
        · exact absurd heq (hnotie qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm
            i (hsub_tCur hi) j hj_cur hij)
      exact (hord i (hsub_tCur hi) j hj_cur hij).mp hdi_lt
    unfold kVorVisSweepLoop
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_free, TimeSpaceM.time_tick,
      TimeSpaceM.time_alloc, TimeSpaceM.time_pure, TimeSpaceM.ret_bind,
      TimeSpaceM.ret_pure, reconstructKVorVisAux_cons,
      List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
    refine ⟨?_, ?_, ?_, ?_, fun cur hcur ↦ ?_⟩
    · have h0 := hfe.1; have h1 := hdis.1; have h2 := hsw.1; have h3 := hinsR.1
      have h4 := href.1; have h5 := hswd.1; have h6 := hrec.1
      have hreins_len : reins.length ≤ 2 * b.swaps.length := by
        have := hsw.2.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at this; omega
      have hlen_app : (reins ++ b.app).length ≤ b.app.length + 2 * b.swaps.length := by
        rw [List.length_append]; omega
      have hmul_ins : (reins ++ b.app).length * (2 * H + 2) ≤
          (b.app.length + 2 * b.swaps.length) * (2 * H + 2) :=
        Nat.mul_le_mul_right _ hlen_app
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      have hfr : fuelRefill = b.dis.length + b.app.length + 2 * b.swaps.length := rfl
      have hfs : fuelSwap = b.app.length + 2 * b.swaps.length := rfl
      have hHdef : H = 2 * Nat.clog 2 n + 2 := rfl
      change (T.findEdgeS tNext).time + (r1.time + (r2.time +
        ((@insertIntoRestS (Fin n) loNext (reins ++ b.app) HTop2 HRest2).time + (0 +
          (r4.time + (r5.time + (0 +
            ((T.kVorVisSweepLoop keyOfEdge k HTop5 HRest5 cnt4 kNext tNext rest).time +
              (1 + (0 + 0)))))))))) ≤ _
      nlinarith only [h0, h1, h2, h3, h4, h5, h6, hflat_len, hmul_ins, hsz, hfr, hfs, hHdef]
    · have ha4 := href.2.2.2.2.2.2.2.2.2.2.2.1; have ha5 := hswd.2.2.2.2.2.2.2.2.1
      have hr5 := hswd.2.2.2.2.2.2.2.2.2; have hr1 := hdis.2.2.2.2.2.1; have hr2 := hsw.2.2.2.2.2.1
      have hrec_sz : ((T.kVorVisSweepLoop keyOfEdge k HTop5 HRest5 cnt4 kNext tNext rest).ret.map
          fun u ↦ 1 + u.added.length + u.removed.length).sum ≤
          rest.length + 10 * (rest.map EventBatch.size).sum := hrec.2.1
      simp only [List.length_nil, zero_add, List.length_append] at ha4 ha5 hr5 hr1 hr2 ⊢
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      have hfr : fuelRefill = b.dis.length + b.app.length + 2 * b.swaps.length := rfl
      have hfs : fuelSwap = b.app.length + 2 * b.swaps.length := rfl
      change (1 + add5.length + (rem2.length + rem5.length)) +
        ((T.kVorVisSweepLoop keyOfEdge k HTop5 HRest5 cnt4 kNext tNext rest).ret.map
          fun u ↦ 1 + u.added.length + u.removed.length).sum ≤ _
      omega
    · rw [hnext_set]
      cases htl : reconstructKVorVisAux b.q T.xMax
          (@AVLTree.elements (Fin n) (distLinearOrder d tNext) HTop5)
          (T.kVorVisSweepLoop keyOfEdge k HTop5 HRest5 cnt4 kNext tNext rest).ret with
      | nil => rw [htl] at hrec; exact False.elim ((isContiguousDecomp_nil ..).mp hrec.2.2.1)
      | cons s0 srest =>
        rw [htl] at hrec
        exact ⟨rfl, hq_lt_b, hrec.2.2.1⟩
    · rw [hnext_set]
      rintro seg (rfl | hmem) t ht
      · exact hcur_agree t ht
      · exact hrec.2.2.2.1 seg hmem t ht
    · have h0_le : HTop.numNodes + HRest.numNodes ≤ n :=
        @two_trees_fin_numNodes_le n loCur HTop HRest hvT_cur hvR_cur hdisj_cur
      have h1_le : HTop1.numNodes + HRest1.numNodes ≤ n :=
        @two_trees_fin_numNodes_le n loCur HTop1 HRest1 hdis.2.1 hdis.2.2.1 hdis.2.2.2.1
      have h2_le : HTop2.numNodes + HRest2.numNodes ≤ n :=
        @two_trees_fin_numNodes_le n loCur HTop2 HRest2 hsw.2.1 hsw.2.2.1 hsw.2.2.2.1
      have h3_le : HTop2.numNodes + HRest3.numNodes ≤ n :=
        @two_trees_fin_numNodes_le n loNext HTop2 HRest3 hT2_v_next hinsR.2.1 hinsR.2.2.1
      have h4_le : HTop4.numNodes + HRest4.numNodes ≤ n :=
        @two_trees_fin_numNodes_le n loNext HTop4 HRest4 href.2.1 href.2.2.1 href.2.2.2.1
      have h5_le : HTop5.numNodes + HRest5.numNodes ≤ n :=
        @two_trees_fin_numNodes_le n loNext HTop5 HRest5 hswd.2.1 hswd.2.2.1 hswd.2.2.2.1
      have hreins_len : reins.length ≤ 2 * b.swaps.length := by
        have := hsw.2.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at this; omega
      have hrem1_len : rem1.length ≤ b.dis.length := by
        have := hdis.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at this; exact this
      have hrem2_len : rem2.length ≤ b.dis.length + 2 * b.swaps.length := by
        have h1 := hdis.2.2.2.2.2.1; have h2 := hsw.2.2.2.2.2.1
        simp only [List.length_nil, zero_add] at h1; omega
      have hadd4_len : add4.length ≤ fuelRefill := by
        have := href.2.2.2.2.2.2.2.2.2.2.2.1; simp only [List.length_nil, zero_add] at this; omega
      have hadd5_len : add5.length ≤ add4.length + fuelSwap := hswd.2.2.2.2.2.2.2.2.1
      have hrem5_len : rem5.length ≤ fuelSwap := by
        have := hswd.2.2.2.2.2.2.2.2.2; simp only [List.length_nil, zero_add] at this; omega
      have hfe_h := hfe.2.2 cur
      have hdis_h := hdis.2.2.2.2.2.2.2.2.2 cur (by simp only [List.length_nil]; omega)
      have hsw_h := hsw.2.2.2.2.2.2.2.2.2.2.2
        (cur - HTop.numNodes - HRest.numNodes + HTop1.numNodes + HRest1.numNodes + rem1.length)
        (by simp only [List.length_nil]; omega)
      have hins_h := hinsR.2.2.2.2
        (cur - HTop.numNodes - HRest.numNodes + HTop2.numNodes + HRest2.numNodes + rem2.length +
          reins.length)
        (by omega)
      have href_h := href.2.2.2.2.2.2.2.2.2.2.2.2.2
        (cur - HTop.numNodes - HRest.numNodes + HTop2.numNodes + HRest3.numNodes + rem2.length)
        (by simp only [List.length_nil]; omega)
      have hswd_h := hswd.2.2.2.2.2.2.2.2.2.2
        (cur - HTop.numNodes - HRest.numNodes + HTop4.numNodes + HRest4.numNodes + rem2.length +
          add4.length)
        (by simp only [List.length_nil]; omega)
      have hrec_h := hrec.2.2.2.2
        (cur - HTop.numNodes - HRest.numNodes - (b.size + 1) + HTop5.numNodes + HRest5.numNodes +
          rem2.length + add5.length + rem5.length)
        (by omega)
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      have hfr : fuelRefill = b.dis.length + b.app.length + 2 * b.swaps.length := rfl
      have hfs : fuelSwap = b.app.length + 2 * b.swaps.length := rfl
      have htail_len : ((T.kVorVisSweepLoop keyOfEdge k HTop5 HRest5 cnt4 kNext tNext rest).ret.map
          fun u ↦ 1 + u.added.length + u.removed.length).sum ≤
          rest.length + 10 * (rest.map EventBatch.size).sum := hrec.2.1
      clear hfe hdis hsw hinsR href hswd hrec hconst_v hstep_v hmetric hnotie hcov_rest hcur_agree
      clear ih hsub hpair hmin hgt hlt hno hcov hb_rest hrest_pair hb_in hq_lt_b hb_lt_max
        hb_lt_next hqNext_le hno_next hkCur hvT hvR hdisj hunion hcnt hmink hsep hvT_cur hvR_cur
        hdisj_cur hunion_cur hcnt_cur hsep_cur hT2_v_next
      simp only [List.length_nil, Nat.sub_zero, add_zero] at hdis_h hsw_h href_h hswd_h
      have hlen_app : (reins ++ b.app).length ≤ b.app.length + 2 * b.swaps.length := by
        rw [List.length_append]; omega
      have hrem_app : (rem2 ++ rem5).length = rem2.length + rem5.length := List.length_append
      dsimp only [tNext, qNext, kNext, loCur, loNext, r1, HTop1, HRest1, cnt1, rem1, r2, HTop2,
        HRest2, cnt2, rem2, reins, HRest3, fuelRefill, r4, HTop4, HRest4, cnt4, add4, fuelSwap,
        r5, HTop5, HRest5, add5, rem5] at hfe_h hdis_h hsw_h hins_h href_h hswd_h hrec_h
      dsimp only [tNext, qNext, kNext, loCur, loNext, r1, HTop1, HRest1, cnt1, rem1, r2, HTop2,
        HRest2, cnt2, rem2, reins, HRest3, fuelRefill, r4, HTop4, HRest4, cnt4, add4, fuelSwap,
        r5, HTop5, HRest5, add5, rem5] at h0_le h1_le h2_le h3_le h4_le h5_le hreins_len
      dsimp only [tNext, qNext, kNext, loCur, loNext, r1, HTop1, HRest1, cnt1, rem1, r2, HTop2,
        HRest2, cnt2, rem2, reins, HRest3, fuelRefill, r4, HTop4, HRest4, cnt4, add4, fuelSwap,
        r5, HTop5, HRest5, add5, rem5] at hrem1_len hrem2_len hadd4_len hadd5_len hrem5_len
      dsimp only [tNext, qNext, kNext, loCur, loNext, r1, HTop1, HRest1, cnt1, rem1, r2, HTop2,
        HRest2, cnt2, rem2, reins, HRest3, fuelRefill, r4, HTop4, HRest4, cnt4, add4, fuelSwap,
        r5, HTop5, HRest5, add5, rem5] at htail_len hlen_app hrem_app ⊢
      simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_tick,
        TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure, hfe_h]
      rw [hdis_h.1]
      have hsub2_eq (a b c d e f g h i j : ℕ) :
          a - b - c + d + e + f - d - e - f + g + h + i + j =
          a - b - c + g + h + i + j := by omega
      have hsw_f : ((@eraseSwapsFromPairS (Fin n) (keyLinearOrder (keyOfEdge kCur tCur))
          (flattenSwapEndpoints b.swaps) HTop1 HRest1 cnt1 rem1 []).heap
          (cur - HTop.numNodes - HRest.numNodes + HTop1.numNodes + HRest1.numNodes +
            rem1.length)).1 =
          cur - HTop.numNodes - HRest.numNodes + HTop2.numNodes + HRest2.numNodes +
          rem2.length + reins.length := by
        dsimp only [loCur, r1, HTop1, HRest1, cnt1, rem1, r2, HTop2, HRest2, rem2, reins] at hsw_h ⊢
        rw [hsw_h.1]
        exact hsub2_eq cur HTop.numNodes HRest.numNodes _ _ _ _ _ _ _
      rw [hsw_f, hins_h.1]
      have hsub3_eq (a b c d e f g h : ℕ) :
          a - b - c + d + e + f + g - d - e + d + h - g =
          a - b - c + d + h + f := by omega
      rw [hsub3_eq cur HTop.numNodes HRest.numNodes, href_h.1]
      have hsub4_eq (a b c d e f g h i : ℕ) :
          a - b - c + d + e + f - d - e + g + h + i =
          a - b - c + g + h + f + i := by omega
      rw [hsub4_eq cur HTop.numNodes HRest.numNodes, hswd_h.1]
      have hsub5_eq (a b c d e f g h i j k l : ℕ) (hk : b + c + k ≤ a) :
          a - b - c + d + e + f + g - d - e - g + h + i + j + l - k =
          a - b - c - k + h + i + f + j + l := by omega
      have hcur_sub : HTop.numNodes + HRest.numNodes + (b.size + 1) ≤ cur :=
        Nat.le_trans (by
          have : HTop.numNodes + HRest.numNodes + (b.size + 1) ≤
              HTop.numNodes + HRest.numNodes + (b.size + (rest.map EventBatch.size).sum) +
                (rest.length + 1) := by
            omega
          exact this) hcur
      rw [hsub5_eq cur HTop.numNodes HRest.numNodes _ _ _ _ _ _ _ _ _ hcur_sub, hrem_app]
      refine ⟨kVorVisSweepLoop_live_arith cur HTop.numNodes HRest.numNodes b.size
          (rest.map EventBatch.size).sum rest.length _ _ _ _ _ _ _ hcur hrec_h.1, ?_⟩
      repeat' apply max_le
      · exact kvl_b_cur h0_le hcur
      · exact kvl_b_dis h0_le hcur hsz hdis_h.2
      · exact kvl_b_sw h1_le hrem1_len hflat_len hcur hsz hsw_h.2
      · exact kvl_b_ins h2_le hreins_len hrem2_len hlen_app hcur hsz hins_h.2
      · exact kvl_b_frReins h3_le hreins_len hrem2_len hcur hsz
      · exact kvl_b_ref h3_le hrem2_len hcur hsz href_h.2
      · exact kvl_b_swd h4_le hrem2_len hadd4_len hcur hsz hswd_h.2
      · exact kvl_b_frBatch h5_le hrem2_len hadd4_len hadd5_len hrem5_len hcur hsz
      · exact kvl_b_recPk hrem2_len hadd4_len hadd5_len hrem5_len hcur hsz hrec_h.2
      · exact kvl_b_recLv0 hrem2_len hadd4_len hadd5_len hrem5_len htail_len hcur hsz hrec_h.1
      · exact kvl_b_recLv hrem2_len hadd4_len hadd5_len hrem5_len htail_len hcur hsz hrec_h.1
      · exact kvl_b_recLv hrem2_len hadd4_len hadd5_len hrem5_len htail_len hcur hsz hrec_h.1

private theorem kv_b1 {n kc m pk : ℕ} (hp : pk ≤ 0 + 18 * n) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b2 {n kc m rs_sp pk : ℕ} (hrs : rs_sp ≤ 14 * n)
    (hp : pk ≤ rs_sp + 21 * n + 12 * kc + 18 * m ^ 2) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b3 {n kc m rs_sp vInit_len evs_len pk : ℕ} (hm2 : m ≤ m ^ 2) (hmn : m ≤ n)
    (hrs : rs_sp ≤ 14 * n) (hv : vInit_len ≤ m) (he : evs_len ≤ 4 * kc + 6 * m ^ 2)
    (hp : pk ≤ rs_sp + vInit_len + evs_len + m ^ 2 + 2) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b4 {n kc m rs_sp vInit_len evs_len cands_len pk : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hv : vInit_len ≤ m) (hc : cands_len ≤ m ^ 2)
    (he : evs_len ≤ 4 * kc + 6 * m ^ 2)
    (hp : pk ≤ rs_sp + vInit_len + evs_len + cands_len + 5 * (evs_len + cands_len)) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b5 {n kc m L sb lb rs_sp vInit_len evs_len cands_len : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hv : vInit_len ≤ m)
    (hsb : sb ≤ L) (hlb : lb ≤ L) (hL : L = evs_len + cands_len)
    (hc : cands_len ≤ m ^ 2) (he : evs_len ≤ 4 * kc + 6 * m ^ 2) :
    rs_sp + vInit_len + evs_len + cands_len + (sb + lb) ≤
      35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b6 {n kc m L sb lb rs_sp vInit_len evs_len cands_len : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hv : vInit_len ≤ m) (hsb : sb ≤ L) (hlb : lb ≤ L)
    (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2) (he : evs_len ≤ 4 * kc + 6 * m ^ 2) :
    rs_sp + vInit_len + (sb + lb) ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b7 {n kc m L sb lb rs_sp vInit_len evs_len cands_len pk : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hv : vInit_len ≤ m) (hsb : sb ≤ L) (hlb : lb ≤ L)
    (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2) (he : evs_len ≤ 4 * kc + 6 * m ^ 2)
    (hp : pk ≤ rs_sp + vInit_len + (sb + lb) + 2 * vInit_len) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b8 {n kc m L sb lb rs_sp vInit_len evs_len cands_len R0_n : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hR0 : R0_n ≤ n) (hv : vInit_len ≤ m)
    (hsb : sb ≤ L) (hlb : lb ≤ L) (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2)
    (he : evs_len ≤ 4 * kc + 6 * m ^ 2) :
    rs_sp + vInit_len + (sb + lb) + R0_n ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b9 {n kc m L sb lb rs_sp vInit_len evs_len cands_len R0_n pk : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hR0 : R0_n ≤ n) (hv : vInit_len ≤ m)
    (hsb : sb ≤ L) (hlb : lb ≤ L) (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2)
    (he : evs_len ≤ 4 * kc + 6 * m ^ 2)
    (hp : pk ≤ rs_sp + (sb + lb) + R0_n - R0_n + 2 * R0_n + vInit_len + 1) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b10 {n kc m L sb lb rs_sp evs_len cands_len R0_n T0 R1 x : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hTR : T0 + R1 ≤ n) (hx : x ≤ m)
    (hsb : sb ≤ L) (hlb : lb ≤ L) (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2)
    (he : evs_len ≤ 4 * kc + 6 * m ^ 2) :
    rs_sp + (sb + lb) + R0_n - R0_n + T0 + R1 + x ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b11 {n kc m L sb lb rs_sp evs_len cands_len T0 R1 x : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hTR : T0 + R1 ≤ n) (hx : x ≤ m)
    (hsb : sb ≤ L) (hlb : lb ≤ L) (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2)
    (he : evs_len ≤ 4 * kc + 6 * m ^ 2) :
    rs_sp + (sb + lb) + T0 + R1 + x ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b12 {n kc m L sb lb rs_sp evs_len cands_len initTop_len pk : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hi : initTop_len ≤ m) (hsb : sb ≤ L) (hlb : lb ≤ L)
    (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2) (he : evs_len ≤ 4 * kc + 6 * m ^ 2)
    (hp : pk ≤ rs_sp + initTop_len + 2 * n + 10 * sb + lb + 1) :
    pk ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

private theorem kv_b13 {n kc m L sb lb rs_sp evs_len cands_len initTop_len tail lv : ℕ}
    (hmn : m ≤ n) (hrs : rs_sp ≤ 14 * n) (hi : initTop_len ≤ m) (hsb : sb ≤ L) (hlb : lb ≤ L)
    (hL : L = evs_len + cands_len) (hc : cands_len ≤ m ^ 2) (he : evs_len ≤ 4 * kc + 6 * m ^ 2)
    (ht : tail ≤ lb + 10 * sb) (hlv : lv = rs_sp + initTop_len + tail) :
    lv ≤ 35 * n + 44 * kc + 77 * m ^ 2 + 2 := by omega

/-- Complete end-to-end `O(n + (m^2 + k_c) log n)`-time, `O(n + m^2 + k_c)`-space (independent
of `k`) algorithm computing the `k`th-order Voronoi visibility map `VorVis_k(T, P)`
(`arXiv:2301.05049`, Section 4.1). -/
noncomputable def computeKVorVis (T : Terrain n) (k : ℕ) (pList : List (Fin n)) :
    TimeSpaceM (KVorVisMap n) :=
  T.buildRayShooterS >>= fun rs ↦
    T.computeColVisS rs pList >>= fun (vInit, evs) ↦
      T.bisectorCandidatesS rs pList >>= fun cands ↦
        T.sortAndGroupEventsS evs cands >>= fun batches ↦
          TimeSpaceM.free (evs.length + cands.length) >>= fun _ ↦
            T.runKVorVisSweep T.euclideanEdgeKey k vInit batches >>= fun map ↦
              TimeSpaceM.free rs.space >>= fun _ ↦
                pure map

/-- **Theorem 3** (`main.tex:648-650`): The `k`th-order Voronoi visibility map `VorVis_k(T, P)` of
a 1.5D terrain can be constructed in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space
(independent of `k`, using the differential representation of `main.tex:642`). -/
theorem theorem_kVorVis_algorithm (T : Terrain n) (k : ℕ) (pList : List (Fin n))
    (hnodup : pList.Nodup) (hntc : T.NoThreeCollinear) :
    let P := pList.toFinset
    let res := T.computeKVorVis k pList
    let segs := T.reconstructKVorVis res.ret
    -- 1. Correctness: reconstructed contiguous partition agrees pointwise with `kVorVisLabel`
    IsContiguousDecomp T.xMin T.xMax segs ∧
    (∀ seg ∈ segs, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.kVorVisLabel P k t = some seg.2.2) ∧
    -- 2. Space bound (independent of `k`): `O(n + m^2 + k_c)` peak heap space and exact diff size
    res.ret.storageSize ≤ 44 * T.colVisComplexity P + 78 * P.card ^ 2 ∧
    res.liveSpace = res.ret.storageSize ∧
    res.peakSpace ≤ 35 * n + 44 * T.colVisComplexity P + 77 * P.card ^ 2 + 2 ∧
    -- 3. Time bound (independent of `k`): `O(n + (m^2 + k_c) log n)`
    res.time ≤ 4814 * n +
      (440 * Nat.clog 2 n + 642) * T.colVisComplexity P +
      (885 * Nat.clog 2 n + 1230) * P.card ^ 2 + (7 * Nat.clog 2 n + 22) := by
  set P := pList.toFinset
  set d : Fin n → ℝ → ℝ := fun i t ↦ dist (T.vertices i) (T.point t)
  have hP_card : P.card = pList.length := List.toFinset_card_of_nodup hnodup
  have hP_le_n : P.card ≤ n := by
    have := Finset.card_le_univ P; simpa [Fintype.card_fin] using this
  have hm_le_sq : P.card ≤ P.card ^ 2 := Nat.le_self_pow (by decide) P.card
  have hrs := T.buildRayShooterS_spec
  set rs := T.buildRayShooterS.ret
  have hcc := T.computeColVisS_spec hntc hrs.2.1 pList hnodup
  dsimp only at hcc
  set vInit := (T.computeColVisS rs pList).ret.1
  set evs := (T.computeColVisS rs pList).ret.2
  have hbc := T.bisectorCandidatesS_spec hrs.2.1 pList hnodup
  set cands := (T.bisectorCandidatesS rs pList).ret
  have hsg := T.sortAndGroupEventsS_spec evs cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEventsS evs cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs.2.1 pList hnodup cands
  dsimp only at hbv
  rw [← T.computeColVisS_ret, ← T.sortAndGroupEventsS_ret] at hbv
  have hmv := T.metricBatchValid_euclidean hntc hrs.2.1 pList hnodup
  dsimp only at hmv
  rw [← T.computeColVisS_ret, ← T.bisectorCandidatesS_ret, ← T.sortAndGroupEventsS_ret] at hmv
  have hnt := T.euclidean_no_tie_on_event_free hrs.2.1 pList hnodup
  dsimp only at hnt
  rw [← T.computeColVisS_ret, ← T.bisectorCandidatesS_ret, ← T.sortAndGroupEventsS_ret] at hnt
  obtain ⟨hopen, hpair, hconst_v, hinit_v, hstep_v⟩ := hbv
  set qFirst := match batches with | [] => T.xMax | b :: _ => b.q
  set t0 := (T.xMin + qFirst) / 2
  have ht0_dom : t0 ∈ T.domain := by
    have hlt : T.xMin < qFirst := by
      cases hb0 : batches with
      | nil => simp only [qFirst, hb0]; exact T.xMin_lt_xMax
      | cons b _ =>
        simp only [qFirst, hb0]
        have hmem : b ∈ batches := hb0 ▸ List.mem_cons_self ..
        dsimp only [batches, evs, rs] at hmem
        exact (T.mem_openDomain_iff.mp (hopen b hmem)).1
    have hle : qFirst ≤ T.xMax := by
      cases hb0 : batches with
      | nil => simp only [qFirst, hb0]; exact le_rfl
      | cons b _ =>
        simp only [qFirst, hb0]
        have hmem : b ∈ batches := hb0 ▸ List.mem_cons_self ..
        dsimp only [batches, evs, rs] at hmem
        exact le_of_lt (T.mem_openDomain_iff.mp (hopen b hmem)).2
    rw [T.mem_domain_iff]
    exact ⟨by dsimp only [t0]; linarith, by dsimp only [t0]; linarith⟩
  have hfe0 := T.findEdgeS_spec ht0_dom
  set k0 := (T.findEdgeS t0).ret
  have hkey0_fun : T.euclideanEdgeKey k0 t0 = fun i ↦ d i t0 := by
    obtain ⟨hk, hlo, hhi⟩ := hfe0.2.1; funext i; exact T.euclideanEdgeKey_eq hk hlo hhi i
  have hinit_v' : T.visibleFinset P t0 = vInit.toFinset := hinit_v
  let lo0 : LinearOrder (Fin n) := keyLinearOrder (T.euclideanEdgeKey k0 t0)
  have hlo0_eq : lo0 = distLinearOrder d t0 :=
    keyLinearOrder_eq_distLinearOrder d hkey0_fun
  set H := 2 * Nat.clog 2 n + 2
  have hH0 : ∀ t : AVLTree (Fin n), @AVLTree.Valid (Fin n) lo0 t → t.cachedHeight ≤ H :=
    fun _ hv ↦ @avlTree_fin_height_le n lo0 _ hv
  have hins0 := @avlInsertListS_spec n lo0 vInit .nil (@AVLTree.valid_nil (Fin n) lo0)
  set HRest0 := (@avlInsertListS n lo0 vInit .nil).ret
  have hR0_el : @AVLTree.elements (Fin n) lo0 HRest0 = T.visibleFinset P t0 := by
    ext x
    dsimp only [HRest0]
    rw [hins0.2.2.1, @AVLTree.elements_nil (Fin n) lo0, hinit_v']
    simp only [Finset.mem_union, Finset.notMem_empty, false_or, List.mem_toFinset]
  have hR0_card_le : (@AVLTree.elements (Fin n) lo0 HRest0).card ≤ vInit.length := by
    rw [hins0.2.2.1, @AVLTree.elements_nil (Fin n) lo0, Finset.empty_union]
    exact @List.toFinset_card_le (Fin n) _ vInit
  have href0 := @refillTopS_spec (Fin n) lo0 H hH0 k vInit.length .nil HRest0 0 []
    (@AVLTree.valid_nil (Fin n) lo0) hins0.2.1 (by simp) (by simp) (Nat.zero_le k)
    (le_trans (min_le_right ..) hR0_card_le) (by simp) (by simp)
  dsimp only at href0
  set r0 := @refillTopS (Fin n) lo0 k vInit.length .nil HRest0 0 []
  set HTop0 := r0.ret.1; set HRest1 := r0.ret.2.1
  set cnt0 := r0.ret.2.2.1; set add0 := r0.ret.2.2.2
  have hsep0 : ∀ a ∈ @AVLTree.elements (Fin n) lo0 HTop0,
      ∀ z ∈ @AVLTree.elements (Fin n) lo0 HRest1, @LT.lt (Fin n) lo0.toLT a z := by
    intro a ha z hz
    have ha_add : a ∈ add0 := by
      have hmem := (Finset.ext_iff.mp href0.2.2.2.2.2.2.2.1 a).mp ha
      simp only [Finset.mem_union, @AVLTree.elements_nil (Fin n) lo0, Finset.notMem_empty,
        false_or, List.mem_toFinset] at hmem
      exact hmem
    exact href0.2.2.2.2.2.2.2.2.2.2.1 a ha_add z hz
  have hunion0 : @AVLTree.elements (Fin n) lo0 HTop0 ∪ @AVLTree.elements (Fin n) lo0 HRest1 =
      T.visibleFinset P t0 := by
    ext x
    have hmem := Finset.ext_iff.mp href0.2.2.2.2.2.2.1 x
    simp only [Finset.mem_union, @AVLTree.elements_nil (Fin n) lo0, Finset.notMem_empty,
      false_or, hR0_el] at hmem ⊢
    exact hmem
  have hmink0 : cnt0 = min k (T.visibleFinset P t0).card := by
    rw [href0.2.2.2.2.2.1, @AVLTree.elements_nil (Fin n) lo0, Finset.card_empty, zero_add, hR0_el]
  have htoList := @avlToListS_spec (Fin n) lo0 HTop0 href0.2.1
  have hinitTop_set : (@avlToListS (Fin n) HTop0).ret.toFinset =
      @AVLTree.elements (Fin n) lo0 HTop0 := by
    ext x; rw [List.mem_toFinset]; exact htoList.2.2.2.1 x
  have htop0_card_le : (@AVLTree.elements (Fin n) lo0 HTop0).card ≤ P.card :=
    Finset.card_le_card (Finset.Subset.trans (by rw [← hunion0]; exact Finset.subset_union_left)
      (fun x hx ↦ (T.mem_visibleFinset.mp hx).1))
  have hinitTop_len : (@avlToListS (Fin n) HTop0).ret.length ≤ P.card := by
    rw [htoList.2.1]; exact htop0_card_le
  have hno0 : KNoEventGap T.xMax batches T.xMin batches := by
    have hpair' : batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) := hpair
    cases hbatches : batches with
    | nil => exact ⟨T.xMin_lt_xMax, fun _ h ↦ by simp at h⟩
    | cons b rest =>
      intro bt hbt hmem
      rcases List.mem_cons.mp hbt with rfl | hrest
      · exact lt_irrefl _ hmem.2
      · rw [hbatches] at hpair'
        have hlt := (List.pairwise_cons.mp hpair').1 bt hrest
        linarith [hmem.2]
  have hkey_eu : ∀ (e : ℕ) (hk : e + 1 < n) (t : ℝ),
      T.x ⟨e, by omega⟩ ≤ t → t ≤ T.x ⟨e + 1, hk⟩ →
      ∀ i, T.euclideanEdgeKey e t i = d i t :=
    fun _ hk _ hlo hhi i ↦ T.euclideanEdgeKey_eq hk hlo hhi i
  have hHTop0_v_d : @AVLTree.Valid (Fin n) (distLinearOrder d t0) HTop0 := hlo0_eq ▸ href0.2.1
  have hHRest1_v_d : @AVLTree.Valid (Fin n) (distLinearOrder d t0) HRest1 := hlo0_eq ▸ href0.2.2.1
  have hdisj0_d : Disjoint (@AVLTree.elements (Fin n) (distLinearOrder d t0) HTop0)
      (@AVLTree.elements (Fin n) (distLinearOrder d t0) HRest1) := by
    rw [← avlTree_elements_eq lo0 (distLinearOrder d t0) HTop0,
      ← avlTree_elements_eq lo0 (distLinearOrder d t0) HRest1]
    exact href0.2.2.2.1
  have hunion0_d : @AVLTree.elements (Fin n) (distLinearOrder d t0) HTop0 ∪
      @AVLTree.elements (Fin n) (distLinearOrder d t0) HRest1 = T.visibleFinset P t0 := by
    rw [← avlTree_elements_eq lo0 (distLinearOrder d t0) HTop0,
      ← avlTree_elements_eq lo0 (distLinearOrder d t0) HRest1]
    exact hunion0
  have hcnt0_d : cnt0 = (@AVLTree.elements (Fin n) (distLinearOrder d t0) HTop0).card := by
    rw [← avlTree_elements_eq lo0 (distLinearOrder d t0) HTop0]; exact href0.2.2.2.2.1
  have hsep0_d : ∀ a ∈ @AVLTree.elements (Fin n) (distLinearOrder d t0) HTop0,
      ∀ z ∈ @AVLTree.elements (Fin n) (distLinearOrder d t0) HRest1,
        @LT.lt (Fin n) (distLinearOrder d t0).toLT a z := by
    intro a ha z hz
    rw [← avlTree_elements_eq lo0 (distLinearOrder d t0) HTop0] at ha
    rw [← avlTree_elements_eq lo0 (distLinearOrder d t0) HRest1] at hz
    rw [← hlo0_eq]; exact hsep0 a ha z hz
  have hloop := T.kVorVisSweepLoop_spec P k T.euclideanEdgeKey hkey_eu batches hconst_v hstep_v hmv
    hnt batches HTop0 HRest1 cnt0 k0 T.xMin (fun _ h ↦ h) hpair le_rfl
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).1)
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).2)
    hno0 (fun bt hbt _ ↦ ⟨bt, hbt, rfl⟩) hfe0.2.1 hHTop0_v_d hHRest1_v_d hdisj0_d hunion0_d
    hcnt0_d hmink0 hsep0_d
  dsimp only at hloop
  set L := evs.length + cands.length
  have hL_bound : L ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 := by
    have h1 : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have h2 := hbc.2.1; rw [← hP_card] at h2
    dsimp only [P, evs, cands, rs, L] at h1 h2 ⊢; omega
  have hkc_le : T.colVisComplexity P ≤ 2 * n ^ 2 := by
    have h1 := T.colVisComplexity_le_sq P; have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have hmul : P.card * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hP_le_n
    omega
  have hL_sq : L ≤ 15 * n ^ 2 := by
    have hm2 : P.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hP_le_n 2; omega
  have hclogL := clog_le_two_mul_clog_add_five T.hn hL_sq
  have hlive_eq : (T.computeKVorVis k pList).liveSpace =
      ((T.computeKVorVis k pList).heap 0).1 := rfl
  have hpeak_eq : (T.computeKVorVis k pList).peakSpace =
      ((T.computeKVorVis k pList).heap 0).2 := rfl
  dsimp only
  rw [hlive_eq, hpeak_eq, Terrain.reconstructKVorVis_eq, KVorVisMap.storageSize_eq]
  unfold computeKVorVis runKVorVisSweep
  simp only [TimeSpaceM.time_bind, TimeSpaceM.time_free, TimeSpaceM.time_pure,
    TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  have hseg_eq : reconstructKVorVisAux T.xMin T.xMax (@avlToListS (Fin n) HTop0).ret.toFinset
      (T.kVorVisSweepLoop T.euclideanEdgeKey k HTop0 HRest1 cnt0 k0 t0 batches).ret =
      reconstructKVorVisAux T.xMin T.xMax (@AVLTree.elements (Fin n) (distLinearOrder d t0) HTop0)
        (T.kVorVisSweepLoop T.euclideanEdgeKey k HTop0 HRest1 cnt0 k0 t0 batches).ret := by
    rw [← avlTree_elements_eq lo0 (distLinearOrder d t0) HTop0, hinitTop_set]
  refine ⟨by rw [hseg_eq]; exact hloop.2.2.1, by rw [hseg_eq]; exact hloop.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · have h1 := hloop.2.1
    have h2 := hsg.2.1; have h3 := hsg.2.2.1
    have htop := hinitTop_len
    have hLb := hL_bound
    have hmsq := hm_le_sq
    change (@avlToListS (Fin n) HTop0).ret.length +
      ((T.kVorVisSweepLoop T.euclideanEdgeKey k HTop0 HRest1 cnt0 k0 t0 batches).ret.map
        fun u ↦ 1 + u.added.length + u.removed.length).sum ≤ _
    dsimp only [P, batches, rs, vInit, evs, cands, t0, qFirst, k0, HTop0, HRest1, cnt0, r0,
      HRest0, add0, H, L] at h1 h2 h3 htop hLb hmsq ⊢
    omega
  · have hnil_n : (AVLTree.nil : AVLTree (Fin n)).numNodes = 0 := rfl
    have hhrs_h := hrs.2.2 0
    have hcc_h := hcc.2.2.2.2.2.2.2.2 rs.space
    have hbc_h := hbc.2.2.2.2 (rs.space + vInit.length + evs.length)
    have hsg_h := hsg.2.2.2.2.2.2.2.2 (rs.space + vInit.length + evs.length + cands.length)
    have hfe0_h := hfe0.2.2 (rs.space + vInit.length +
      ((batches.map EventBatch.size).sum + batches.length))
    have hins0_h := hins0.2.2.2.2 (rs.space + vInit.length +
      ((batches.map EventBatch.size).sum + batches.length)) (by simp only [hnil_n]; omega)
    have href0_h := href0.2.2.2.2.2.2.2.2.2.2.2.2.2
      (rs.space + ((batches.map EventBatch.size).sum + batches.length) + HRest0.numNodes)
      (by simp only [hnil_n, List.length_nil, add_zero]; omega)
    have hto_h := htoList.2.2.2.2
      (rs.space + ((batches.map EventBatch.size).sum + batches.length) + HTop0.numNodes +
        HRest1.numNodes)
    have hHTop0_nodes : HTop0.numNodes = (@avlToListS (Fin n) HTop0).ret.length := by
      rw [← AVLTree.card_elements href0.2.1.ordered, htoList.2.1]
    have hloop_h := hloop.2.2.2.2
      (rs.space + ((batches.map EventBatch.size).sum + batches.length) + HTop0.numNodes +
        HRest1.numNodes + (@avlToListS (Fin n) HTop0).ret.length)
      (by omega)
    have hsub_base : rs.space + ((batches.map EventBatch.size).sum + batches.length) +
        HTop0.numNodes + HRest1.numNodes + (@avlToListS (Fin n) HTop0).ret.length -
        HTop0.numNodes - HRest1.numNodes - (batches.map EventBatch.size).sum - batches.length =
        rs.space + (@avlToListS (Fin n) HTop0).ret.length := by omega
    rw [hsub_base, ← hHTop0_nodes] at hloop_h
    clear hcc hbc hsg hmv hnt hrs hfe0 hins0 href0 htoList hloop
    dsimp only [rs, vInit, evs, cands, batches, t0, qFirst, k0, lo0, HTop0, HRest1, cnt0, r0,
      HRest0, add0, H] at hhrs_h hcc_h hbc_h hsg_h hfe0_h hins0_h hHTop0_nodes
    dsimp only [rs, vInit, evs, cands, batches, t0, qFirst, k0, lo0, HTop0, HRest1, cnt0, r0,
      HRest0, add0, H] at href0_h hto_h hloop_h ⊢
    simp only [hnil_n, List.length_nil, Nat.sub_zero] at hins0_h href0_h
    simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
    rw [hhrs_h.1, Nat.zero_add, hcc_h.1, hbc_h.1, hsg_h.1]
    have hc_fr1 (a b c d e : ℕ) : a + b + c + d + e - (c + d) = a + b + e := by omega
    rw [hc_fr1, hfe0_h, hins0_h.1]
    have hc_fr2 (a b c d : ℕ) : a + b + c + d - b = a + c + d := by omega
    rw [hc_fr2, href0_h.1]
    have hc_fr3 (a b c d e f : ℕ) : a + b + c - c + d + e + f - f = a + b + d + e := by omega
    rw [hc_fr3, hto_h]
    dsimp only
    rw [hloop_h.1]
    have hc_fr4 (a b c : ℕ) : a + b + c - a = b + c := by omega
    rw [hc_fr4, hHTop0_nodes]
  · have hnil_n : (AVLTree.nil : AVLTree (Fin n)).numNodes = 0 := rfl
    have hrs_sp : rs.space ≤ 14 * n := hrs.2.1.1
    have hhrs_h := hrs.2.2 0
    have hcc_h := hcc.2.2.2.2.2.2.2.2 rs.space
    have hbc_h := hbc.2.2.2.2 (rs.space + vInit.length + evs.length)
    have hsg_h := hsg.2.2.2.2.2.2.2.2 (rs.space + vInit.length + evs.length + cands.length)
    have hfe0_h := hfe0.2.2 (rs.space + vInit.length +
      ((batches.map EventBatch.size).sum + batches.length))
    have hins0_h := hins0.2.2.2.2 (rs.space + vInit.length +
      ((batches.map EventBatch.size).sum + batches.length)) (by simp only [hnil_n]; omega)
    have hR0_n : HRest0.numNodes ≤ n := by
      have h := @two_trees_fin_numNodes_le n lo0 HRest0 .nil hins0.2.1
        (@AVLTree.valid_nil (Fin n) lo0) (by
          rw [@AVLTree.elements_nil (Fin n) lo0]; exact Finset.disjoint_empty_right _)
      rw [hnil_n, add_zero] at h; exact h
    have hT0R1_n : HTop0.numNodes + HRest1.numNodes ≤ n :=
      @two_trees_fin_numNodes_le n lo0 HTop0 HRest1 href0.2.1 href0.2.2.1 href0.2.2.2.1
    have href0_h := href0.2.2.2.2.2.2.2.2.2.2.2.2.2
      (rs.space + ((batches.map EventBatch.size).sum + batches.length) + HRest0.numNodes)
      (by simp only [hnil_n, List.length_nil, add_zero]; omega)
    have hto_h := htoList.2.2.2.2
      (rs.space + ((batches.map EventBatch.size).sum + batches.length) + HTop0.numNodes +
        HRest1.numNodes)
    have hHTop0_nodes : HTop0.numNodes = (@avlToListS (Fin n) HTop0).ret.length := by
      rw [← AVLTree.card_elements href0.2.1.ordered, htoList.2.1]
    have hloop_h := hloop.2.2.2.2
      (rs.space + ((batches.map EventBatch.size).sum + batches.length) + HTop0.numNodes +
        HRest1.numNodes + (@avlToListS (Fin n) HTop0).ret.length)
      (by omega)
    have hsub_base : rs.space + ((batches.map EventBatch.size).sum + batches.length) +
        HTop0.numNodes + HRest1.numNodes + (@avlToListS (Fin n) HTop0).ret.length -
        HTop0.numNodes - HRest1.numNodes - (batches.map EventBatch.size).sum - batches.length =
        rs.space + (@avlToListS (Fin n) HTop0).ret.length := by omega
    rw [hsub_base, ← hHTop0_nodes] at hloop_h
    have h6 : vInit.length ≤ P.card := hcc.2.1
    have h7 : batches.length ≤ L := hsg.2.1
    have h8 : (batches.map EventBatch.size).sum ≤ L := hsg.2.2.1
    have hc_le : cands.length ≤ P.card ^ 2 := hP_card ▸ hbc.2.1
    have he_le : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have hadd0_le : add0.length ≤ vInit.length := by
      have := href0.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [List.length_nil, zero_add] at this
      exact this
    have hL_eq : L = evs.length + cands.length := rfl
    have htail_len := hloop.2.1
    clear hcc hbc hsg hmv hnt hrs hfe0 hins0 href0 htoList hloop
    rw [← hP_card] at hbc_h
    dsimp only [P, rs, vInit, evs, cands, batches, t0, qFirst, k0, lo0, HTop0, HRest1, cnt0, r0,
      HRest0, add0, H] at hrs_sp hhrs_h hcc_h hbc_h hsg_h hfe0_h hins0_h hR0_n hT0R1_n hHTop0_nodes
    dsimp only [P, rs, vInit, evs, cands, batches, t0, qFirst, k0, lo0, HTop0, HRest1, cnt0, r0,
      HRest0, add0, H] at href0_h hto_h hloop_h h6 h7 h8 hc_le he_le hL_bound htail_len
    dsimp only [P, rs, vInit, evs, cands, batches, t0, qFirst, k0, lo0, HTop0, HRest1, cnt0, r0,
      HRest0, add0, H] at hadd0_le hL_eq hinitTop_len hm_le_sq hP_le_n L ⊢
    simp only [hnil_n, List.length_nil, Nat.sub_zero, zero_add, add_zero] at hins0_h href0_h
    simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
    rw [hhrs_h.1, Nat.zero_add, hcc_h.1, hbc_h.1, hsg_h.1]
    have hc_fr1 (a b c d e : ℕ) : a + b + c + d + e - (c + d) = a + b + e := by omega
    rw [hc_fr1, hfe0_h]
    dsimp only
    rw [hins0_h.1]
    have hc_fr2 (a b c d : ℕ) : a + b + c + d - b = a + c + d := by omega
    rw [hc_fr2, href0_h.1]
    have hc_fr3 (a b c d e f : ℕ) : a + b + c - c + d + e + f - f = a + b + d + e := by omega
    rw [hc_fr3, hto_h]
    have hHT0_le : HTop0.numNodes ≤ pList.toFinset.card := by
      rw [hHTop0_nodes]; exact hinitTop_len
    have hadd0_le' : add0.length ≤ pList.toFinset.card := le_trans hadd0_le h6
    dsimp only
    repeat' apply max_le
    · exact kv_b1 hhrs_h.2
    · exact kv_b2 hrs_sp hcc_h.2
    · exact kv_b3 hm_le_sq hP_le_n hrs_sp h6 he_le hbc_h.2
    · exact kv_b4 hP_le_n hrs_sp h6 hc_le he_le hsg_h.2
    · exact kv_b5 hP_le_n hrs_sp h6 h8 h7 hL_eq hc_le he_le
    · exact kv_b6 hP_le_n hrs_sp h6 h8 h7 hL_eq hc_le he_le
    · exact kv_b7 hP_le_n hrs_sp h6 h8 h7 hL_eq hc_le he_le hins0_h.2
    · exact kv_b8 hP_le_n hrs_sp hR0_n h6 h8 h7 hL_eq hc_le he_le
    · exact kv_b9 hP_le_n hrs_sp hR0_n h6 h8 h7 hL_eq hc_le he_le href0_h.2
    · exact kv_b10 (R0_n := HRest0.numNodes) hP_le_n hrs_sp hT0R1_n hadd0_le' h8 h7 hL_eq hc_le
        he_le
    · exact kv_b11 hP_le_n hrs_sp hT0R1_n hHT0_le h8 h7 hL_eq hc_le he_le
    · exact kv_b12 hP_le_n hrs_sp hHT0_le h8 h7 hL_eq hc_le he_le hloop_h.2
    · exact kv_b13 hP_le_n hrs_sp hHT0_le h8 h7 hL_eq hc_le he_le htail_len hloop_h.1
    · exact kv_b13 hP_le_n hrs_sp hHT0_le h8 h7 hL_eq hc_le he_le htail_len hloop_h.1
    · exact le_trans (Nat.sub_le _ _)
        (kv_b13 hP_le_n hrs_sp hHT0_le h8 h7 hL_eq hc_le he_le htail_len hloop_h.1)
  · have h1 := hrs.1; have h4 := hsg.1; have h5 := hins0.1; have h6 := href0.1; have h7 := htoList.1
    have h0 := hfe0.1
    have h2 : (T.computeColVisS rs pList).time ≤ 2414 * n +
        (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 := hcc.1
    have h3 : (T.bisectorCandidatesS rs pList).time ≤
        P.card ^ 2 * (82 * Nat.clog 2 n + 38) + P.card := by
      have := hbc.1; rw [← hP_card] at this; exact this
    have h8 := hloop.1
    have hv_le : vInit.length ≤ P.card := hcc.2.1
    have hb_len := hsg.2.1; have hb_sz := hsg.2.2.1
    have hHdef : 3 * H + 3 = 6 * Nat.clog 2 n + 9 := by dsimp only [H]; ring
    rw [hHdef] at h6
    have hmul_sg := Nat.mul_le_mul_left L hclogL
    have hmul_v1 := Nat.mul_le_mul_right (2 * Nat.clog 2 n + 3) hv_le
    have hmul_v2 := Nat.mul_le_mul_right (6 * Nat.clog 2 n + 9) (Nat.add_le_add_right hv_le 1)
    have hmul_b1 := Nat.mul_le_mul_right (68 * Nat.clog 2 n + 102) hb_sz
    have hmul_b2 := Nat.mul_le_mul_right (19 * Nat.clog 2 n + 28) hb_len
    have hmul_L := Nat.mul_le_mul_right (89 * Nat.clog 2 n + 137) hL_bound
    have hmul_m := Nat.mul_le_mul_right (8 * Nat.clog 2 n + 14) hm_le_sq
    have hexpL : L * (2 * Nat.clog 2 n + 5) + 2 * L + L * (68 * Nat.clog 2 n + 102) +
        L * (19 * Nat.clog 2 n + 28) = L * (89 * Nat.clog 2 n + 137) := by ring
    have hexpM : P.card + P.card * (2 * Nat.clog 2 n + 3) + (P.card + 1) * (6 * Nat.clog 2 n + 9) +
        P.card = P.card * (8 * Nat.clog 2 n + 14) + (6 * Nat.clog 2 n + 9) := by ring
    have hexpR : (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + P.card ^ 2 * (82 * Nat.clog 2 n + 38) +
        (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (89 * Nat.clog 2 n + 137) +
        P.card ^ 2 * (8 * Nat.clog 2 n + 14) +
        (46 * Nat.clog 2 n + 60) * T.colVisComplexity P +
        (88 * Nat.clog 2 n + 139) * P.card ^ 2 =
        (440 * Nat.clog 2 n + 642) * T.colVisComplexity P +
        (885 * Nat.clog 2 n + 1230) * P.card ^ 2 := by ring
    change T.buildRayShooterS.time +
      ((T.computeColVisS rs pList).time +
        ((T.bisectorCandidatesS rs pList).time +
          ((T.sortAndGroupEventsS evs cands).time +
            (0 + ((T.findEdgeS t0).time + ((@avlInsertListS n lo0 vInit .nil).time +
              (0 + (r0.time + (0 + ((@avlToListS (Fin n) HTop0).time +
                ((T.kVorVisSweepLoop T.euclideanEdgeKey k HTop0 HRest1 cnt0 k0 t0 batches).time +
                  0))))))))))) ≤ _
    dsimp only [t0, qFirst, k0, HTop0, HRest1, cnt0, r0, H] at h0 h5 h6 h7 h8 ⊢
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, htop0_card_le,
      hmul_sg, hmul_v1, hmul_v2, hmul_b1, hmul_b2, hmul_L, hmul_m, hexpL, hexpR,
      Nat.zero_le ((46 * Nat.clog 2 n + 60) * T.colVisComplexity P),
      Nat.zero_le ((89 * Nat.clog 2 n + 139) * P.card ^ 2)]

end Terrain

end Papers.arxiv_2301_05049
