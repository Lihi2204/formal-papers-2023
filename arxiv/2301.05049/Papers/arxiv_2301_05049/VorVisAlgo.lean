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


public import Papers.arxiv_2301_05049.SweepEngine
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(n + (m^2 + k_c) log n)` Voronoi Visibility Map Sweep-Line Algorithm (Theorem 2)

This module implements and verifies the generic dynamic-order balanced-BST sweep-line engine
`runVorVisSweep` (Algorithm 1 / Figure 5, `arXiv:2301.05049`, Section 3) and instantiates it with
Euclidean distance and `bisectorCandidates` to establish **Theorem 2** (`main.tex:629-631`):
`VorVis(T, P)` can be constructed in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space.

## Main definitions

* `Terrain.runVorVisSweep`: generic sweep-line engine parameterized by a distance key `d`.
* `Terrain.computeVorVis`: complete end-to-end Euclidean `VorVis(T, P)` algorithm.

## Main results

* `Terrain.runVorVisSweep_spec`: general correctness, contiguous decomposition, and
  `O((|vInit| + ∑ |b| + |batches|) log n)` time bound for any distance function `d`.
* `Terrain.metricBatchValid_euclidean`: Euclidean bisector-candidate validity.
* `Terrain.theorem_vorVis_algorithm`: **Theorem 2** (`main.tex:629-631`).
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

namespace Terrain

variable {n : ℕ}

private theorem avlTree_fin_numNodes_le [LinearOrder (Fin n)] {t : AVLTree (Fin n)}
    (hv : AVLTree.Valid t) : t.numNodes ≤ n := by
  rw [← AVLTree.card_elements hv.ordered]
  simpa [Fintype.card_fin] using Finset.card_le_univ (AVLTree.elements t)

/-- Sweep loop emitting one contiguous segment `(qPrev, b.q, pStar)` per event batch, using
explicit per-batch `O(log n)` `findEdgeS` lookups and `O(1)` edge-cached key evaluation. -/
noncomputable def vorVisSweepLoop (T : Terrain n) (keyOfEdge : ℕ → ℝ → Fin n → ℝ)
    (H : AVLTree (Fin n)) (kCur : ℕ) (qPrev tCur : ℝ) (pStar : Option (Fin n)) :
    List (EventBatch n) → TimeSpaceM (List (ℝ × ℝ × Option (Fin n)))
  | [] =>
      TimeSpaceM.tick 1 >>= fun _ ↦
        TimeSpaceM.free H.numNodes >>= fun _ ↦
          TimeSpaceM.alloc 1 >>= fun _ ↦
            pure [(qPrev, T.xMax, pStar)]
  | b :: rest =>
      let qNext := match rest with
        | [] => T.xMax
        | b' :: _ => b'.q
      let tNext := (b.q + qNext) / 2
      let keyCur := keyOfEdge kCur tCur
      let loCur := keyLinearOrder keyCur
      T.findEdgeS tNext >>= fun kNext ↦
        let keyNext := keyOfEdge kNext tNext
        let loNext := keyLinearOrder keyNext
        @avlEraseListS n loCur b.dis H >>= fun H₁ ↦
          @avlEraseSwapsS n loCur b.swaps H₁ [] >>= fun (H₂, reinsert) ↦
            @avlInsertListS n loNext reinsert H₂ >>= fun H₃ ↦
              @avlInsertListS n loNext b.app H₃ >>= fun H₄ ↦
                TimeSpaceM.free reinsert.length >>= fun _ ↦
                  TimeSpaceM.free (b.size + 1) >>= fun _ ↦
                    queryStrictMinS keyNext H₄ >>= fun pNext ↦
                      T.vorVisSweepLoop keyOfEdge H₄ kNext b.q tNext pNext rest >>= fun tail ↦
                        TimeSpaceM.tick 1 >>= fun _ ↦
                          TimeSpaceM.alloc 1 >>= fun _ ↦
                            pure ((qPrev, b.q, pStar) :: tail)

/-- Top-level generic sweep-line computation of the Voronoi visibility decomposition using
edge-cached key evaluation `keyOfEdge`. -/
noncomputable def runVorVisSweep (T : Terrain n) (keyOfEdge : ℕ → ℝ → Fin n → ℝ)
    (vInit : List (Fin n)) (batches : List (EventBatch n)) :
    TimeSpaceM (List (ℝ × ℝ × Option (Fin n))) :=
  let qFirst := match batches with
    | [] => T.xMax
    | b :: _ => b.q
  let t0 := (T.xMin + qFirst) / 2
  T.findEdgeS t0 >>= fun k0 ↦
    let key0 := keyOfEdge k0 t0
    let lo0 := keyLinearOrder key0
    @avlInsertListS n lo0 vInit .nil >>= fun H₀ ↦
      TimeSpaceM.free vInit.length >>= fun _ ↦
        queryStrictMinS key0 H₀ >>= fun p0 ↦
          T.vorVisSweepLoop keyOfEdge H₀ k0 T.xMin t0 p0 batches

private def NoEventGap {n : ℕ} (allBatches : List (EventBatch n)) (qPrev xMax : ℝ) :
    List (EventBatch n) → Prop
  | [] => qPrev < xMax ∧ ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev xMax
  | b :: _ => ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev b.q

private theorem vorVisSweepLoop_spec (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
    (keyOfEdge : ℕ → ℝ → Fin n → ℝ)
    (hkey : ∀ (k : ℕ) (hk : k + 1 < n) (t : ℝ),
      T.x ⟨k, by omega⟩ ≤ t → t ≤ T.x ⟨k + 1, hk⟩ → ∀ i, keyOfEdge k t i = d i t)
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
    (hmetric : T.MetricBatchValid P d allBatches) :
    ∀ (batches : List (EventBatch n)) (H : AVLTree (Fin n)) (kCur : ℕ) (qPrev : ℝ)
      (pStar : Option (Fin n)),
      (∀ b ∈ batches, b ∈ allBatches) →
      batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) →
      T.xMin ≤ qPrev →
      (∀ b ∈ batches, qPrev < b.q) →
      (∀ b ∈ batches, b.q < T.xMax) →
      NoEventGap allBatches qPrev T.xMax batches →
      (∀ bt ∈ allBatches, qPrev < bt.q → ∃ b ∈ batches, b.q = bt.q) →
      let qCur := match batches with | [] => T.xMax | b :: _ => b.q
      let tCur := (qPrev + qCur) / 2
      (∃ hk : kCur + 1 < n, T.x ⟨kCur, by omega⟩ ≤ tCur ∧ tCur ≤ T.x ⟨kCur + 1, hk⟩) →
      @AVLTree.Valid (Fin n) (distLinearOrder d tCur) H →
      @AVLTree.elements (Fin n) (distLinearOrder d tCur) H = T.visibleFinset P tCur →
      pStar = T.metricVorVisOwner P d tCur →
      let res := T.vorVisSweepLoop keyOfEdge H kCur qPrev tCur pStar batches
      let outSz := (batches.map EventBatch.size).sum + batches.length
      res.time ≤ (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
        batches.length * (5 * Nat.clog 2 n + 8) + 1 ∧
      res.ret.length = batches.length + 1 ∧
      IsContiguousDecomp qPrev T.xMax res.ret ∧
      (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.metricVorVisOwner P d t = seg.2.2) ∧
      ∀ cur, H.numNodes + outSz ≤ cur →
        let base := cur - H.numNodes - outSz
        (res.heap cur).1 = base + res.ret.length ∧
        (res.heap cur).2 ≤ base + 2 * n + 7 * outSz + batches.length + 1 := by
  intro batches
  induction batches with
  | nil =>
    intro H kCur qPrev pStar _ _ hmin _ _ hno _
    dsimp only
    intro _hkCur hv _hV hpStar
    have hq_lt : qPrev < T.xMax := hno.1
    have hHn : H.numNodes ≤ n := @avlTree_fin_numNodes_le n (distLinearOrder d _) H hv
    simp only [vorVisSweepLoop, TimeSpaceM.time_bind, TimeSpaceM.time_tick, TimeSpaceM.time_free,
      TimeSpaceM.time_alloc, TimeSpaceM.time_pure, TimeSpaceM.ret_bind,
      TimeSpaceM.ret_pure, List.map_nil, List.sum_nil,
      List.length_nil, add_zero, List.length_singleton, isContiguousDecomp_singleton,
      List.mem_singleton]
    refine ⟨by omega, trivial, ⟨trivial, hq_lt, trivial⟩, ?_, fun cur hcur ↦ ?_⟩
    · rintro seg rfl t ht
      rw [hpStar]
      have htm : (qPrev + T.xMax) / 2 ∈ Set.Ioo qPrev T.xMax := ⟨by linarith, by linarith⟩
      have hVeq := hconst_v qPrev T.xMax hmin hq_lt le_rfl hno.2 _ htm t ht
      have hord := hmetric.1 qPrev T.xMax hmin hq_lt le_rfl hno.2 _ htm t ht
      have hiff : ∀ i : Fin n, t ∈ T.metricVoronoiViewshed P d i ↔
          (qPrev + T.xMax) / 2 ∈ T.metricVoronoiViewshed P d i := by
        intro i
        simp only [T.mem_metricVoronoiViewshed_iff]
        have hi_mem : (i ∈ P ∧ T.Visible (T.x i) t) ↔
            (i ∈ P ∧ T.Visible (T.x i) ((qPrev + T.xMax) / 2)) := by
          rw [← T.mem_visibleFinset, ← T.mem_visibleFinset, hVeq]
        constructor
        · rintro ⟨hiP, hvt, hall⟩
          obtain ⟨_, hvm⟩ := hi_mem.mp ⟨hiP, hvt⟩
          refine ⟨hiP, hvm, fun j hjP hji hjvm ↦ ?_⟩
          have hj_in : j ∈ T.visibleFinset P ((qPrev + T.xMax) / 2) :=
            T.mem_visibleFinset.mpr ⟨hjP, hjvm⟩
          have hi_in : i ∈ T.visibleFinset P ((qPrev + T.xMax) / 2) :=
            T.mem_visibleFinset.mpr ⟨hiP, hvm⟩
          have hjvt : T.Visible (T.x j) t := (T.mem_visibleFinset.mp (hVeq ▸ hj_in)).2
          exact (hord i hi_in j hj_in (Ne.symm hji)).mpr (hall j hjP hji hjvt)
        · rintro ⟨hiP, hvm, hall⟩
          obtain ⟨_, hvt⟩ := hi_mem.mpr ⟨hiP, hvm⟩
          refine ⟨hiP, hvt, fun j hjP hji hjvt ↦ ?_⟩
          have hj_in : j ∈ T.visibleFinset P ((qPrev + T.xMax) / 2) :=
            hVeq.symm ▸ T.mem_visibleFinset.mpr ⟨hjP, hjvt⟩
          have hi_in : i ∈ T.visibleFinset P ((qPrev + T.xMax) / 2) :=
            T.mem_visibleFinset.mpr ⟨hiP, hvm⟩
          have hjvm : T.Visible (T.x j) ((qPrev + T.xMax) / 2) := (T.mem_visibleFinset.mp hj_in).2
          exact (hord i hi_in j hj_in (Ne.symm hji)).mp (hall j hjP hji hjvm)
      cases ho : T.metricVorVisOwner P d ((qPrev + T.xMax) / 2) with
      | none =>
        by_contra hne
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
        have h1 := T.metricVorVisOwner_eq_some_iff.mpr
          ((hiff i).mp (T.metricVorVisOwner_eq_some_iff.mp hi))
        rw [ho] at h1; cases h1
      | some i =>
        exact T.metricVorVisOwner_eq_some_iff.mpr
          ((hiff i).mpr (T.metricVorVisOwner_eq_some_iff.mp ho))
    · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_free,
        TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure]
      exact ⟨by omega, by omega⟩
  | cons b rest ih =>
    intro H kCur qPrev pStar hsub hpair hmin hgt hlt hno hcov
    dsimp only
    intro hkCur hv hV hpStar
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
      exact ⟨by dsimp only [tNext]; linarith, by dsimp only [tNext]; linarith⟩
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
    have hv_cur : @AVLTree.Valid (Fin n) loCur H := hloCur_eq ▸ hv
    have hV_cur : @AVLTree.elements (Fin n) loCur H = T.visibleFinset P tCur :=
      (congrArg (fun lo : LinearOrder (Fin n) ↦ @AVLTree.elements (Fin n) lo H) hloCur_eq).trans hV
    -- Step A under `loCur`
    have her := @avlEraseListS_spec n loCur b.dis H hv_cur
    set H₁ := (@avlEraseListS n loCur b.dis H).ret
    have hH1_el : @AVLTree.elements (Fin n) loCur H₁ =
        T.visibleFinset P tCur \ b.dis.toFinset := by
      rw [her.2.2.1, hV_cur]
    have hsw := @avlEraseSwapsS_spec n loCur b.swaps H₁ her.2.1 []
    dsimp only at hsw
    set H₂ := (@avlEraseSwapsS n loCur b.swaps H₁ []).ret.1
    set reinsert := (@avlEraseSwapsS n loCur b.swaps H₁ []).ret.2
    -- Step B: transfer `H₂` from `loCur` to `loNext`!
    have hH2_v_next : @AVLTree.Valid (Fin n) loNext H₂ := by
      refine avlTree_valid_transfer loCur loNext hsw.2.1 fun i hi j hj hlt_ij ↦ ?_
      have hi' := (hsw.2.2.2.1 i).mp hi
      have hj' := (hsw.2.2.2.1 j).mp hj
      rw [hH1_el] at hi' hj'
      have hlt_d : (@LT.lt (Fin n) (distLinearOrder d tCur).toLT i j) := by
        rw [← hloCur_eq]; exact hlt_ij
      have hres := hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
        i hi'.1 j hj'.1 hi'.2 hj'.2 hlt_d
      rw [hloNext_eq]; exact hres
    -- Step C under `loNext`
    have hins1 := @avlInsertListS_spec n loNext reinsert H₂ hH2_v_next
    set H₃ := (@avlInsertListS n loNext reinsert H₂).ret
    have hins2 := @avlInsertListS_spec n loNext b.app H₃ hins1.2.1
    set H₄ := (@avlInsertListS n loNext b.app H₃).ret
    have hH4_el : @AVLTree.elements (Fin n) loNext H₄ = T.visibleFinset P tNext := by
      rw [hins2.2.2.1, hins1.2.2.1, hstep_v b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le
        hno hno_next]
      ext x
      simp only [Finset.mem_union, List.mem_toFinset]
      rw [← avlTree_elements_eq loCur loNext H₂, hsw.2.2.2.1, hsw.2.2.2.2.1, hH1_el]
      simp only [List.not_mem_nil, false_or]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | hx)
        · exact Or.inl hx
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · by_cases hsw_x : ∃ p ∈ b.swaps, x = p.1 ∨ x = p.2
          · exact Or.inl (Or.inr ⟨hx, hsw_x⟩)
          · push Not at hsw_x
            exact Or.inl (Or.inl ⟨hx, hsw_x⟩)
        · exact Or.inr hx
    have hqmin := queryStrictMinS_spec (keyOfEdge kNext tNext) hins2.2.1
    set pNext := (queryStrictMinS (keyOfEdge kNext tNext) H₄).ret
    have hpNext : pNext = T.metricVorVisOwner P d tNext := by
      have hiff : ∀ i : Fin n, pNext = some i ↔ tNext ∈ T.metricVoronoiViewshed P d i := by
        intro i
        rw [hqmin.2.1 i, hH4_el, T.mem_metricVoronoiViewshed_iff, T.mem_visibleFinset]
        constructor
        · rintro ⟨⟨hiP, hvi⟩, hall⟩
          refine ⟨hiP, hvi, fun j hjP hji hvj ↦ ?_⟩
          have hlt := hall j (T.mem_visibleFinset.mpr ⟨hjP, hvj⟩) hji
          simpa [hkeyNext_fun] using hlt
        · rintro ⟨hiP, hvi, hall⟩
          refine ⟨⟨hiP, hvi⟩, fun j hj hji ↦ ?_⟩
          obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
          simpa [hkeyNext_fun] using hall j hjP hji hvj
      cases ho : T.metricVorVisOwner P d tNext with
      | none =>
        by_contra hne
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
        have h1 := T.metricVorVisOwner_eq_some_iff.mpr ((hiff i).mp hi)
        rw [ho] at h1; cases h1
      | some i =>
        exact (hiff i).mpr (T.metricVorVisOwner_eq_some_iff.mp ho)
    -- Recursive call on `rest`
    have hcov_rest : ∀ bt ∈ allBatches, b.q < bt.q → ∃ b' ∈ rest, b'.q = bt.q := by
      intro bt hbt hlt_bt
      obtain ⟨b', hb'_in, hb'_eq⟩ := hcov bt hbt (lt_trans hq_lt_b hlt_bt)
      rcases List.mem_cons.mp hb'_in with rfl | hb'_rest
      · linarith
      · exact ⟨b', hb'_rest, hb'_eq⟩
    have hno_rest_match : NoEventGap allBatches b.q T.xMax rest := by
      cases rest with
      | nil => exact ⟨hb_lt_max, hno_next⟩
      | cons b' _ => exact hno_next
    have hH4_v_d : @AVLTree.Valid (Fin n) (distLinearOrder d tNext) H₄ :=
      hloNext_eq ▸ hins2.2.1
    have hH4_el_d : @AVLTree.elements (Fin n) (distLinearOrder d tNext) H₄ =
        T.visibleFinset P tNext :=
      (congrArg (fun lo : LinearOrder (Fin n) ↦ @AVLTree.elements (Fin n) lo H₄)
        hloNext_eq.symm).trans hH4_el
    have hrec := ih H₄ kNext b.q pNext (fun x hx ↦ hsub x (List.mem_cons_of_mem b hx)) hrest_pair
      (le_trans hmin (le_of_lt hq_lt_b)) hb_rest (fun x hx ↦ hlt x (List.mem_cons_of_mem b hx))
      hno_rest_match hcov_rest hfe.2.1 hH4_v_d hH4_el_d hpNext
    dsimp only at hrec
    -- Current segment `(qPrev, b.q, pStar)` agrees on `(qPrev, b.q)`
    have hcur_agree : ∀ t ∈ Set.Ioo qPrev b.q, T.metricVorVisOwner P d t = pStar := by
      intro t ht
      rw [hpStar]
      have htm : tCur ∈ Set.Ioo qPrev b.q :=
        ⟨by dsimp only [tCur]; linarith, by dsimp only [tCur]; linarith⟩
      have hVeq := hconst_v qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm t ht
      have hord := hmetric.1 qPrev b.q hmin hq_lt_b (le_of_lt hb_lt_max) hno tCur htm t ht
      have hiff : ∀ i : Fin n, t ∈ T.metricVoronoiViewshed P d i ↔
          tCur ∈ T.metricVoronoiViewshed P d i := by
        intro i
        simp only [T.mem_metricVoronoiViewshed_iff]
        have hi_mem : (i ∈ P ∧ T.Visible (T.x i) t) ↔ (i ∈ P ∧ T.Visible (T.x i) tCur) := by
          rw [← T.mem_visibleFinset, ← T.mem_visibleFinset, hVeq]
        constructor
        · rintro ⟨hiP, hvt, hall⟩
          obtain ⟨_, hvm⟩ := hi_mem.mp ⟨hiP, hvt⟩
          refine ⟨hiP, hvm, fun j hjP hji hjvm ↦ ?_⟩
          have hj_in : j ∈ T.visibleFinset P tCur := T.mem_visibleFinset.mpr ⟨hjP, hjvm⟩
          have hi_in : i ∈ T.visibleFinset P tCur := T.mem_visibleFinset.mpr ⟨hiP, hvm⟩
          have hjvt : T.Visible (T.x j) t := (T.mem_visibleFinset.mp (hVeq ▸ hj_in)).2
          exact (hord i hi_in j hj_in (Ne.symm hji)).mpr (hall j hjP hji hjvt)
        · rintro ⟨hiP, hvm, hall⟩
          obtain ⟨_, hvt⟩ := hi_mem.mpr ⟨hiP, hvm⟩
          refine ⟨hiP, hvt, fun j hjP hji hjvt ↦ ?_⟩
          have hj_in : j ∈ T.visibleFinset P tCur := hVeq.symm ▸ T.mem_visibleFinset.mpr ⟨hjP, hjvt⟩
          have hi_in : i ∈ T.visibleFinset P tCur := T.mem_visibleFinset.mpr ⟨hiP, hvm⟩
          have hjvm : T.Visible (T.x j) tCur := (T.mem_visibleFinset.mp hj_in).2
          exact (hord i hi_in j hj_in (Ne.symm hji)).mp (hall j hjP hji hjvm)
      cases ho : T.metricVorVisOwner P d tCur with
      | none =>
        by_contra hne
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
        have h1 := T.metricVorVisOwner_eq_some_iff.mpr
          ((hiff i).mp (T.metricVorVisOwner_eq_some_iff.mp hi))
        rw [ho] at h1; cases h1
      | some i =>
        exact T.metricVorVisOwner_eq_some_iff.mpr
          ((hiff i).mpr (T.metricVorVisOwner_eq_some_iff.mp ho))
    -- Combine time, length, contiguity, agreement, and heap bounds
    unfold vorVisSweepLoop
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_tick, TimeSpaceM.time_free,
      TimeSpaceM.time_alloc, TimeSpaceM.time_pure, TimeSpaceM.ret_bind,
      TimeSpaceM.ret_pure, List.map_cons,
      List.sum_cons, List.length_cons, List.mem_cons]
    refine ⟨?_, congrArg (· + 1) hrec.2.1, ?_, ?_, fun cur hcur ↦ ?_⟩
    · have h0 := hfe.1; have h1 := her.1; have h2 := hsw.1; have h3 := hins1.1
      have h4 := hins2.1; have h5 := hqmin.1; have h6 := hrec.1; have hrl := hsw.2.2.1
      simp only [List.length_nil, zero_add] at hrl
      have hmul : reinsert.length * (2 * Nat.clog 2 n + 3) ≤
          2 * b.swaps.length * (2 * Nat.clog 2 n + 3) :=
        Nat.mul_le_mul_right _ hrl
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      change (T.findEdgeS tNext).time + _ ≤ _
      nlinarith only [h0, h1, h2, h3, h4, h5, h6, hmul, hsz]
    · cases htl : (T.vorVisSweepLoop keyOfEdge H₄ kNext b.q tNext pNext rest).ret with
      | nil => rw [htl] at hrec; simp at hrec
      | cons s0 srest =>
        rw [htl] at hrec
        exact ⟨rfl, hq_lt_b, hrec.2.2.1⟩
    · rintro seg (rfl | hmem) t ht
      · exact hcur_agree t ht
      · exact hrec.2.2.2.1 seg hmem t ht
    · have hHn : H.numNodes ≤ n := @avlTree_fin_numNodes_le n loCur H hv_cur
      have hH1n : H₁.numNodes ≤ n := @avlTree_fin_numNodes_le n loCur H₁ her.2.1
      have hH2n : H₂.numNodes ≤ n := @avlTree_fin_numNodes_le n loCur H₂ hsw.2.1
      have hH3n : H₃.numNodes ≤ n := @avlTree_fin_numNodes_le n loNext H₃ hins1.2.1
      have hH4n : H₄.numNodes ≤ n := @avlTree_fin_numNodes_le n loNext H₄ hins2.2.1
      have hrl := hsw.2.2.1
      simp only [List.length_nil, zero_add] at hrl
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      have hfe_h := hfe.2.2 cur
      have her_h := her.2.2.2.2 cur (by omega)
      have hsw_h := hsw.2.2.2.2.2.2 (cur - H.numNodes + H₁.numNodes)
        (by simp only [List.length_nil, add_zero]; omega)
      have hins1_h := hins1.2.2.2.2 (cur - H.numNodes + H₂.numNodes + reinsert.length) (by omega)
      have hins2_h := hins2.2.2.2.2 (cur - H.numNodes + reinsert.length + H₃.numNodes) (by omega)
      have hqm_h := hqmin.2.2 (cur - H.numNodes - (b.size + 1) + H₄.numNodes)
      have hrec_h := hrec.2.2.2.2 (cur - H.numNodes - (b.size + 1) + H₄.numNodes) (by omega)
      have htail_len : (T.vorVisSweepLoop keyOfEdge H₄ kNext b.q tNext pNext rest).ret.length =
          rest.length + 1 := hrec.2.1
      dsimp only [tCur, tNext, qNext, kNext, loCur, loNext, H₁, H₂, reinsert, H₃, H₄, pNext]
        at hfe_h her_h hsw_h hins1_h hins2_h hqm_h hrec_h htail_len hH1n hH2n hH3n hH4n hrl ⊢
      simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_free,
        TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure, hfe_h]
      rw [her_h.1]
      simp only [List.length_nil, Nat.sub_zero] at hsw_h
      have hsw_eq1 : (cur - H.numNodes + H₁.numNodes) - H₁.numNodes = cur - H.numNodes := by
        omega
      have hsw_f :
          ((@avlEraseSwapsS n loCur b.swaps H₁ []).heap (cur - H.numNodes + H₁.numNodes)).1 =
            cur - H.numNodes + H₂.numNodes + reinsert.length := by
        dsimp only [loCur, H₁, H₂, reinsert]; rw [hsw_h.1, hsw_eq1]
      rw [hsw_f]
      have hi1_eq : (cur - H.numNodes + H₂.numNodes + reinsert.length) - H₂.numNodes =
          cur - H.numNodes + reinsert.length := by omega
      have hi1_f : ((@avlInsertListS n loNext reinsert H₂).heap
          (cur - H.numNodes + H₂.numNodes + reinsert.length)).1 =
          cur - H.numNodes + reinsert.length + H₃.numNodes := by
        dsimp only [loNext, reinsert, H₂, H₃]; rw [hins1_h.1, hi1_eq]
      rw [hi1_f]
      have hi2_eq : (cur - H.numNodes + reinsert.length + H₃.numNodes) - H₃.numNodes =
          cur - H.numNodes + reinsert.length := by omega
      have hi2_f : ((@avlInsertListS n loNext b.app H₃).heap
          (cur - H.numNodes + reinsert.length + H₃.numNodes)).1 =
          cur - H.numNodes + reinsert.length + H₄.numNodes := by
        dsimp only [loNext, reinsert, H₃, H₄]; rw [hins2_h.1, hi2_eq]
      rw [hi2_f]
      have hsub_eq : cur - H.numNodes + reinsert.length + H₄.numNodes - reinsert.length -
          (b.size + 1) = cur - H.numNodes - (b.size + 1) + H₄.numNodes := by omega
      rw [hsub_eq, hqm_h]
      have hbase_eq : cur - H.numNodes - (b.size + 1) + H₄.numNodes - H₄.numNodes -
          ((rest.map EventBatch.size).sum + rest.length) =
          cur - H.numNodes - (b.size + (rest.map EventBatch.size).sum + (rest.length + 1)) := by
        omega
      clear hsw_eq1 hi1_eq hi2_eq hsub_eq hsw_f hi1_f hi2_f
      dsimp only [tNext, qNext, kNext, loCur, loNext, H₁, H₂, reinsert, H₃, H₄, pNext]
        at hrec_h hbase_eq ⊢
      refine ⟨by rw [hrec_h.1, hbase_eq, Nat.add_assoc], ?_⟩
      refine max_le (by omega) (max_le (by have := her_h.2; omega)
        (max_le (by have := hsw_h.2; omega) (max_le (by have := hins1_h.2; omega)
          (max_le (by have := hins2_h.2; omega) (max_le (by omega)
            (max_le (by have := hrec_h.2; omega) (by rw [hrec_h.1]; omega)))))))

/-- Main specification of the generic sweep-line engine `runVorVisSweep` (reused by Theorem 2
and Theorem 4). -/
theorem runVorVisSweep_spec (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
    (keyOfEdge : ℕ → ℝ → Fin n → ℝ)
    (hkey : ∀ (k : ℕ) (hk : k + 1 < n) (t : ℝ),
      T.x ⟨k, by omega⟩ ≤ t → t ≤ T.x ⟨k + 1, hk⟩ → ∀ i, keyOfEdge k t i = d i t)
    (vInit : List (Fin n)) (batches : List (EventBatch n))
    (hvis : T.BatchVisValid P batches vInit)
    (hmetric : T.MetricBatchValid P d batches) :
    let res := T.runVorVisSweep keyOfEdge vInit batches
    let outSz := (batches.map EventBatch.size).sum + batches.length
    res.time ≤ vInit.length * (2 * Nat.clog 2 n + 3) +
      (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
      batches.length * (5 * Nat.clog 2 n + 8) + (5 * Nat.clog 2 n + 8) ∧
    res.ret.length = batches.length + 1 ∧
    IsContiguousDecomp T.xMin T.xMax res.ret ∧
    (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.metricVorVisOwner P d t = seg.2.2) ∧
    ∀ cur, vInit.length + outSz ≤ cur →
      let base := cur - vInit.length - outSz
      (res.heap cur).1 = base + res.ret.length ∧
      (res.heap cur).2 ≤ cur + 2 * vInit.length + 2 * n + 7 * outSz + batches.length + 1 := by
  obtain ⟨hopen, hpair, hconst_v, hinit_v, hstep_v⟩ := hvis
  set qFirst := match batches with | [] => T.xMax | b :: _ => b.q
  set t0 := (T.xMin + qFirst) / 2
  have ht0_dom : t0 ∈ T.domain := by
    have hlt : T.xMin < qFirst := by
      cases hb0 : batches with
      | nil => simp only [qFirst, hb0]; exact T.xMin_lt_xMax
      | cons b _ =>
        simp only [qFirst, hb0]
        exact (T.mem_openDomain_iff.mp (hopen b (hb0 ▸ List.mem_cons_self ..))).1
    have hle : qFirst ≤ T.xMax := by
      cases hb0 : batches with
      | nil => simp only [qFirst, hb0]; exact le_rfl
      | cons b _ =>
        simp only [qFirst, hb0]
        exact le_of_lt (T.mem_openDomain_iff.mp (hopen b (hb0 ▸ List.mem_cons_self ..))).2
    rw [T.mem_domain_iff]
    exact ⟨by dsimp only [t0]; linarith, by dsimp only [t0]; linarith⟩
  have hfe0 := T.findEdgeS_spec ht0_dom
  set k0 := (T.findEdgeS t0).ret
  have hkey0_fun : keyOfEdge k0 t0 = fun i ↦ d i t0 := by
    obtain ⟨hk, hlo, hhi⟩ := hfe0.2.1; funext i; exact hkey k0 hk t0 hlo hhi i
  let lo0 : LinearOrder (Fin n) := keyLinearOrder (keyOfEdge k0 t0)
  have hlo0_eq : lo0 = distLinearOrder d t0 :=
    keyLinearOrder_eq_distLinearOrder d hkey0_fun
  have hins := @avlInsertListS_spec n lo0 vInit .nil (@AVLTree.valid_nil (Fin n) lo0)
  set H₀ := (@avlInsertListS n lo0 vInit .nil).ret
  have hH0_el : @AVLTree.elements (Fin n) lo0 H₀ = T.visibleFinset P t0 := by
    rw [hins.2.2.1, @AVLTree.elements_nil (Fin n) lo0, Finset.empty_union]
    exact hinit_v.symm
  have hq0 := queryStrictMinS_spec (keyOfEdge k0 t0) hins.2.1
  set p0 := (queryStrictMinS (keyOfEdge k0 t0) H₀).ret
  have hp0 : p0 = T.metricVorVisOwner P d t0 := by
    have hiff : ∀ i : Fin n, p0 = some i ↔ t0 ∈ T.metricVoronoiViewshed P d i := by
      intro i
      rw [hq0.2.1 i, hH0_el, T.mem_metricVoronoiViewshed_iff, T.mem_visibleFinset]
      constructor
      · rintro ⟨⟨hiP, hvi⟩, hall⟩
        refine ⟨hiP, hvi, fun j hjP hji hvj ↦ ?_⟩
        have hlt := hall j (T.mem_visibleFinset.mpr ⟨hjP, hvj⟩) hji
        simpa [hkey0_fun] using hlt
      · rintro ⟨hiP, hvi, hall⟩
        refine ⟨⟨hiP, hvi⟩, fun j hj hji ↦ ?_⟩
        obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
        simpa [hkey0_fun] using hall j hjP hji hvj
    cases ho : T.metricVorVisOwner P d t0 with
    | none =>
      by_contra hne
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
      have h1 := T.metricVorVisOwner_eq_some_iff.mpr ((hiff i).mp hi)
      rw [ho] at h1; cases h1
    | some i =>
      exact (hiff i).mpr (T.metricVorVisOwner_eq_some_iff.mp ho)
  have hno0 : NoEventGap batches T.xMin T.xMax batches := by
    cases batches with
    | nil => exact ⟨T.xMin_lt_xMax, fun _ h ↦ by simp at h⟩
    | cons b rest =>
      intro bt hbt hmem
      rcases List.mem_cons.mp hbt with rfl | hrest
      · exact lt_irrefl _ hmem.2
      · have hlt := (List.pairwise_cons.mp hpair).1 bt hrest
        linarith [hmem.2]
  have hH0_v_d : @AVLTree.Valid (Fin n) (distLinearOrder d t0) H₀ := hlo0_eq ▸ hins.2.1
  have hH0_el_d : @AVLTree.elements (Fin n) (distLinearOrder d t0) H₀ =
      T.visibleFinset P t0 :=
    (congrArg (fun lo : LinearOrder (Fin n) ↦ @AVLTree.elements (Fin n) lo H₀) hlo0_eq.symm).trans
      hH0_el
  have hloop := T.vorVisSweepLoop_spec P d keyOfEdge hkey batches hconst_v hstep_v hmetric
    batches H₀ k0 T.xMin p0 (fun _ h ↦ h) hpair le_rfl
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).1)
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).2) hno0 (fun bt hbt _ ↦ ⟨bt, hbt, rfl⟩)
    hfe0.2.1 hH0_v_d hH0_el_d hp0
  dsimp only at hloop
  unfold runVorVisSweep
  simp only [TimeSpaceM.time_bind, TimeSpaceM.time_free, TimeSpaceM.ret_bind]
  change (T.findEdgeS t0).time + ((@avlInsertListS n lo0 vInit .nil).time + (0 +
    ((queryStrictMinS (keyOfEdge k0 t0) H₀).time +
      (T.vorVisSweepLoop keyOfEdge H₀ k0 T.xMin t0 p0 batches).time))) ≤ _ ∧ _
  refine ⟨?_, hloop.2.1, hloop.2.2.1, hloop.2.2.2.1, fun cur hcur ↦ ?_⟩
  · have h0 := hfe0.1; have h1 := hins.1; have h2 := hq0.1; have h3 := hloop.1
    dsimp only [t0, qFirst, H₀] at h0 h1 h2 h3 ⊢
    omega
  · have hfe_h := hfe0.2.2 cur
    have hins_h := hins.2.2.2.2 cur (Nat.zero_le cur)
    have hq_h := hq0.2.2 (cur + H₀.numNodes - vInit.length)
    have hloop_h := hloop.2.2.2.2 (cur + H₀.numNodes - vInit.length) (by omega)
    have hH0_n : H₀.numNodes ≤ n := @avlTree_fin_numNodes_le n lo0 H₀ hins.2.1
    dsimp only [t0, qFirst, k0, H₀, p0, lo0] at hfe_h hins_h hq_h hloop_h hH0_n ⊢
    simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, hfe_h]
    rw [hins_h.1]
    have hnil_n : (AVLTree.nil : AVLTree (Fin n)).numNodes = 0 := rfl
    simp only [hnil_n, Nat.sub_zero] at hins_h hq_h hloop_h ⊢
    rw [hq_h]
    dsimp only
    have hsub_eq : cur + H₀.numNodes - vInit.length - H₀.numNodes -
        ((batches.map EventBatch.size).sum + batches.length) =
        cur - vInit.length - ((batches.map EventBatch.size).sum + batches.length) := by omega
    rw [hsub_eq] at hloop_h
    refine ⟨hloop_h.1, ?_⟩
    have hp1 := hins_h.2
    have hp2 := hloop_h.2
    exact max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))


/-- Helper establishing `MetricBatchValid` for Euclidean distance from `bisectorCandidates_spec`
(reused by Theorem 2 and Theorem 3). -/
theorem metricBatchValid_euclidean (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let cc := (T.computeColVis rs pList).ret
    let cands := (T.bisectorCandidates rs pList).ret
    let batches := (T.sortAndGroupEvents cc.2 cands).ret
    T.MetricBatchValid pList.toFinset (fun i t ↦ dist (T.vertices i) (T.point t)) batches := by
  set P := pList.toFinset
  set d : Fin n → ℝ → ℝ := fun i t ↦ dist (T.vertices i) (T.point t)
  have hcc := T.computeColVis_spec hntc hrs pList hnodup
  dsimp only at hcc
  have hbc := T.bisectorCandidates_spec hrs pList hnodup
  have hsg := T.sortAndGroupEvents_spec (T.computeColVis rs pList).ret.2
    (T.bisectorCandidates rs pList).ret
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents (T.computeColVis rs pList).ret.2
    (T.bisectorCandidates rs pList).ret).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs pList hnodup (T.bisectorCandidates rs pList).ret
  dsimp only at hbv
  -- Any mutually visible bisector point `q ∈ T.openDomain` appears in `batches`!
  have hbis_in : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ q ∈ T.openDomain,
      q ∈ T.visibleBisectorPts i j →
      ∃ b ∈ batches, b.q = q ∧ ((i, j) ∈ b.swaps ∨ (j, i) ∈ b.swaps) := by
    intro i hiP j hjP hij q hq_open hq_bis
    rcases hbc.2.2.2 i (List.mem_toFinset.mp hiP) j (List.mem_toFinset.mp hjP) hij q hq_bis with
      h1 | h2
    · obtain ⟨b, hb, hq, hsw⟩ := (hsg.2.2.2.2.2.2.2 q i j).mpr ⟨hq_open, h1⟩
      exact ⟨b, hb, hq, Or.inl hsw⟩
    · obtain ⟨b, hb, hq, hsw⟩ := (hsg.2.2.2.2.2.2.2 q j i).mpr ⟨hq_open, h2⟩
      exact ⟨b, hb, hq, Or.inr hsw⟩
  have hcont_diff : ∀ i j : Fin n, Continuous (fun t ↦ d i t - d j t) := fun i j ↦
    (continuous_const.dist T.point_continuous).sub (continuous_const.dist T.point_continuous)
  have heq_bis : ∀ i j : Fin n, ∀ q ∈ T.domain, d i q = d j q →
      T.Visible (T.x i) q → T.Visible (T.x j) q → q ∈ T.visibleBisectorPts i j := by
    intro i j q hdom heq hvi hvj
    rw [T.mem_visibleBisectorPts_iff]
    refine ⟨hdom, ?_, hvi, hvj⟩
    rw [T.point_mem_perpBisector_iff]
    have hsq : dist (T.vertices i) (T.point q) ^ 2 = dist (T.vertices j) (T.point q) ^ 2 :=
      congrArg (· ^ 2) heq
    rw [dist_sq_eq_coords, dist_sq_eq_coords] at hsq
    simp only [T.vertex_zero_eq_x, T.vertex_one_eq_y, T.point_zero, T.point_one] at hsq
    linarith
  have hno_eq_Ioo : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ u ∈ Set.Ioo a b, ∀ i ∈ T.visibleFinset P u, ∀ j ∈ T.visibleFinset P u, i ≠ j →
        d i u ≠ d j u := by
    intro a b ha hab hb hno u hu i hi j hj hij heq
    have hu_open : u ∈ T.openDomain := T.mem_openDomain_iff.mpr
      ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
    obtain ⟨hiP, hvi⟩ := T.mem_visibleFinset.mp hi
    obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
    obtain ⟨bt, hbt, hq, _⟩ := hbis_in i hiP j hjP hij u hu_open
      (heq_bis i j u (T.openDomain_subset_domain hu_open) heq hvi hvj)
    exact hno bt hbt (hq ▸ hu)
  constructor
  · -- Part 1: strict order of `d` is constant on every event-free open interval
    intro a b ha hab hb hno s hs t ht i hi j hj hij
    suffices hdir : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, d i u < d j u → d i v < d j v by
      exact ⟨hdir s hs t ht, hdir t ht s hs⟩
    intro u hu v hv hlt
    by_contra hge
    have hle : d j v ≤ d i v := le_of_not_gt hge
    have hV_all : ∀ w ∈ Set.Ioo a b, i ∈ T.visibleFinset P w ∧ j ∈ T.visibleFinset P w := by
      intro w hw
      have heqV := hbv.2.2.1 a b ha hab hb hno s hs w hw
      exact ⟨heqV ▸ hi, heqV ▸ hj⟩
    -- Apply IVT on `[min u v, max u v] ⊆ (a, b)`
    rcases le_total u v with huv | hvu
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (d i u - d j u) (d i v - d j v) := ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc huv (hcont_diff i j).continuousOn h0_mem
      have hw_oo : w ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hu.1 hw.1, lt_of_le_of_lt hw.2 hv.2⟩
      exact hno_eq_Ioo a b ha hab hb hno w hw_oo i (hV_all w hw_oo).1 j (hV_all w hw_oo).2 hij
        (by linarith)
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (d i u - d j u) (d i v - d j v) := ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hvu (hcont_diff i j).continuousOn h0_mem
      have hw_oo : w ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hv.1 hw.1, lt_of_le_of_lt hw.2 hu.2⟩
      exact hno_eq_Ioo a b ha hab hb hno w hw_oo i (hV_all w hw_oo).1 j (hV_all w hw_oo).2 hij
        (by linarith)
  · -- Part 2: across batch `b`, unswapped surviving pairs preserve `distLinearOrder`
    intro b a c hb ha hab hbc hc hnoL hnoR i hi j hj hni hnj hlt_L
    set tL := (a + b.q) / 2
    set tR := (b.q + c) / 2
    have htL : tL ∈ Set.Ioo a b.q := ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith⟩
    have htR : tR ∈ Set.Ioo b.q c := ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith⟩
    have hV_step := hbv.2.2.2.2 b a c hb ha hab hbc hc hnoL hnoR
    have hi_L : i ∈ T.visibleFinset P tL := (Finset.mem_sdiff.mp hi).1
    have hj_L : j ∈ T.visibleFinset P tL := (Finset.mem_sdiff.mp hj).1
    have hi_R : i ∈ T.visibleFinset P tR := hV_step ▸ Finset.mem_union_left _ hi
    have hj_R : j ∈ T.visibleFinset P tR := hV_step ▸ Finset.mem_union_left _ hj
    have hij : i ≠ j := by
      intro rfl; exact (@lt_irrefl _ (distLinearOrder d tL).toPreorder i) hlt_L
    have hdi_lt_L : d i tL < d j tL := by
      rcases (distLinearOrder_lt d tL i j).mp hlt_L with h | ⟨heq, _⟩
      · exact h
      · have hbq_le : b.q ≤ T.xMax := le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).2
        exact absurd heq (hno_eq_Ioo a b.q ha hab hbq_le hnoL tL htL i hi_L j hj_L hij)
    rw [distLinearOrder_lt]
    left
    by_contra hge
    have hle_R : d j tR ≤ d i tR := le_of_not_gt hge
    have h0_mem : (0 : ℝ) ∈ Set.Icc (d i tL - d j tL) (d i tR - d j tR) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc (show tL ≤ tR by dsimp only [tL, tR]; linarith)
      (hcont_diff i j).continuousOn h0_mem
    have hweq : d i w = d j w := by linarith
    have hbq_le : b.q ≤ T.xMax := le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).2
    have hbq_ge : T.xMin ≤ b.q := le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).1
    rcases lt_trichotomy w b.q with hlt | rfl | hgt
    · have hwL : w ∈ Set.Ioo a b.q := ⟨lt_of_lt_of_le htL.1 hw.1, hlt⟩
      have hVeq := hbv.2.2.1 a b.q ha hab hbq_le hnoL tL htL w hwL
      exact hno_eq_Ioo a b.q ha hab hbq_le hnoL w hwL
        i (hVeq ▸ hi_L) j (hVeq ▸ hj_L) hij hweq
    · -- `w = b.q`: both `i` and `j` are visible at `b.q` (by closedness), so `(i, j) ∈ b.swaps`
      have hvis_at_b : ∀ k : Fin n, k ∈ T.visibleFinset P tL → T.Visible (T.x k) b.q := by
        intro k hk
        have hcl : b.q ∈ closure (T.viewshed k) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          set u := b.q - min (ε / 2) ((b.q - a) / 2)
          have hpos : 0 < min (ε / 2) ((b.q - a) / 2) := lt_min (by positivity) (by linarith)
          have huL : u ∈ Set.Ioo a b.q :=
            ⟨by dsimp only [u]; linarith [min_le_right (ε / 2) ((b.q -
              a) / 2)], by dsimp only [u]; linarith⟩
          have hVeq := hbv.2.2.1 a b.q ha hab hbq_le hnoL tL htL u huL
          refine ⟨u, T.mem_viewshed_iff.mpr (T.mem_visibleFinset.mp (hVeq ▸ hk)).2, ?_⟩
          rw [Real.dist_eq, abs_of_pos (by dsimp only [u]; linarith)]
          dsimp only [u]; linarith [min_le_left (ε / 2) ((b.q - a) / 2)]
        rw [(T.isClosed_viewshed k).closure_eq] at hcl
        exact T.mem_viewshed_iff.mp hcl
      have hb_open := hbv.1 b hb
      obtain ⟨b', hb', hq', hsw⟩ := hbis_in i (T.mem_visibleFinset.mp hi_L).1
        j (T.mem_visibleFinset.mp hj_L).1 hij b.q hb_open
        (heq_bis i j b.q (T.openDomain_subset_domain hb_open) hweq (hvis_at_b i hi_L)
          (hvis_at_b j hj_L))
      have hb'_eq : b' = b := by
        by_contra hne
        have hp := List.pairwise_iff_getElem.mp hbv.2.1
        obtain ⟨idx1, h1, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨idx2, h2, rfl⟩ := List.getElem_of_mem hb'
        rcases lt_trichotomy idx1 idx2 with hlt | rfl | hgt
        · linarith [hp idx1 idx2 h1 h2 hlt]
        · exact hne rfl
        · linarith [hp idx2 idx1 h2 h1 hgt]
      subst hb'_eq
      rcases hsw with h1 | h2
      · exact (hni (i, j) h1).1 rfl
      · exact (hni (j, i) h2).2 rfl
    · have hwR : w ∈ Set.Ioo b.q c := ⟨hgt, lt_of_le_of_lt hw.2 htR.2⟩
      have hVeq := hbv.2.2.1 b.q c hbq_ge hbc hc hnoR tR htR w hwR
      exact hno_eq_Ioo b.q c hbq_ge hbc hc hnoR w hwR
        i (hVeq ▸ hi_R) j (hVeq ▸ hj_R) hij hweq

/-! ### Theorem 2: Euclidean Voronoi Visibility Map Algorithm (`main.tex:629-631`) -/

/-- Complete `O(n + (m^2 + k_c) log n)`-time, `O(n + m^2 + k_c)`-space algorithm constructing the
Voronoi visibility map `VorVis(T, P)` (Algorithm 1 / Figure 5, Section 3). -/
noncomputable def computeVorVis (T : Terrain n) (pList : List (Fin n)) :
    TimeSpaceM (List (ℝ × ℝ × Option (Fin n))) :=
  T.buildRayShooterS >>= fun rs ↦
    T.computeColVisS rs pList >>= fun (vInit, evs) ↦
      T.bisectorCandidatesS rs pList >>= fun cands ↦
        T.sortAndGroupEventsS evs cands >>= fun batches ↦
          TimeSpaceM.free (evs.length + cands.length) >>= fun _ ↦
            T.runVorVisSweep T.euclideanEdgeKey vInit batches >>= fun segs ↦
              TimeSpaceM.free rs.space >>= fun _ ↦
                pure segs

/-- **Theorem 2** (`main.tex:629-631`): The Voronoi visibility map `VorVis(T, P)` of a 1.5D terrain
can be constructed in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space. -/
theorem theorem_vorVis_algorithm (T : Terrain n) (pList : List (Fin n)) (hnodup : pList.Nodup)
    (hntc : T.NoThreeCollinear) :
    let P := pList.toFinset
    let res := T.computeVorVis pList
    -- 1. Correctness: exact contiguous open-interval partition agreeing pointwise with
    -- `vorVisOwner`
    IsContiguousDecomp T.xMin T.xMax res.ret ∧
    (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.vorVisOwner P t = seg.2.2) ∧
    -- 2. Space bound: `O(n + m^2 + k_c)` peak heap space and exact output live footprint
    res.ret.length ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 + 1 ∧
    res.liveSpace = res.ret.length ∧
    res.peakSpace ≤ 35 * n + 68 * T.colVisComplexity P + 122 * P.card ^ 2 + 2 ∧
    -- 3. Time bound: `O(n + (m^2 + k_c) log n)`
    res.time ≤ 4814 * n +
      (116 * Nat.clog 2 n + 170) * T.colVisComplexity P +
      (307 * Nat.clog 2 n + 390) * P.card ^ 2 + (5 * Nat.clog 2 n + 20) := by
  set P := pList.toFinset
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
  have hkey_eu : ∀ (k : ℕ) (hk : k + 1 < n) (t : ℝ),
      T.x ⟨k, by omega⟩ ≤ t → t ≤ T.x ⟨k + 1, hk⟩ →
      ∀ i, T.euclideanEdgeKey k t i = dist (T.vertices i) (T.point t) :=
    fun _ hk _ hlo hhi i ↦ T.euclideanEdgeKey_eq hk hlo hhi i
  have hsw := T.runVorVisSweep_spec P (fun i t ↦ dist (T.vertices i) (T.point t))
    T.euclideanEdgeKey hkey_eu vInit batches hbv hmv
  dsimp only at hsw
  set L := evs.length + cands.length
  have hL_bound : L ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 := by
    have h1 : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have h2 : cands.length ≤ P.card ^ 2 := hP_card ▸ hbc.2.1
    dsimp only [L]; omega
  have hkc_le : T.colVisComplexity P ≤ 2 * n ^ 2 := by
    have h1 := T.colVisComplexity_le_sq P
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have hmul : P.card * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hP_le_n
    omega
  have hL_sq : L ≤ 15 * n ^ 2 := by
    have hm2 : P.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hP_le_n 2
    omega
  have hclogL : Nat.clog 2 L ≤ 2 * Nat.clog 2 n + 5 :=
    clog_le_two_mul_clog_add_five T.hn hL_sq
  have hlive_eq : (T.computeVorVis pList).liveSpace = ((T.computeVorVis pList).heap 0).1 := rfl
  have hpeak_eq : (T.computeVorVis pList).peakSpace = ((T.computeVorVis pList).heap 0).2 := rfl
  dsimp only
  rw [hlive_eq, hpeak_eq]
  unfold computeVorVis
  simp only [TimeSpaceM.time_bind, TimeSpaceM.time_free, TimeSpaceM.time_pure,
    TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  refine ⟨hsw.2.2.1, fun seg hseg t ht ↦ ?_,
    by have h1 := hsw.2.1; have h2 := hsg.2.1
       dsimp only [vInit, evs, cands, batches, rs] at h1 h2 ⊢; omega,
    ?_, ?_, ?_⟩
  · rw [← T.metricVorVisOwner_euclidean, hsw.2.2.2.1 seg hseg t ht]
  · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
    have hrs_h := hrs.2.2 0
    have hcc_h := hcc.2.2.2.2.2.2.2.2 rs.space
    have hbc_h := hbc.2.2.2.2 (rs.space + vInit.length + evs.length)
    have hsg_h := hsg.2.2.2.2.2.2.2.2 (rs.space + vInit.length + evs.length + cands.length)
    have hsw_h := hsw.2.2.2.2 (rs.space + vInit.length +
      ((batches.map EventBatch.size).sum + batches.length)) (by omega)
    dsimp only [rs, vInit, evs, cands, batches] at hrs_h hcc_h hbc_h hsg_h hsw_h ⊢
    rw [hrs_h.1, Nat.zero_add, hcc_h.1, hbc_h.1, hsg_h.1]
    have hsub1 (a b c d e : ℕ) : a + b + c + d + e - (c + d) = a + b + e := by omega
    rw [hsub1, hsw_h.1]
    omega
  · simp only [TimeSpaceM.heap_bind, TimeSpaceM.heap_free, TimeSpaceM.heap_pure]
    have hrs_sp : rs.space ≤ 14 * n := hrs.2.1.1
    have hrs_h := hrs.2.2 0
    have hcc_h := hcc.2.2.2.2.2.2.2.2 rs.space
    have hbc_h := hbc.2.2.2.2 (rs.space + vInit.length + evs.length)
    have hsg_h := hsg.2.2.2.2.2.2.2.2 (rs.space + vInit.length + evs.length + cands.length)
    have hsw_h := hsw.2.2.2.2 (rs.space + vInit.length +
      ((batches.map EventBatch.size).sum + batches.length)) (by omega)
    have h6 : vInit.length ≤ P.card := hcc.2.1
    have h7 : batches.length ≤ L := hsg.2.1
    have h8 : (batches.map EventBatch.size).sum ≤ L := hsg.2.2.1
    have hc_le : cands.length ≤ P.card ^ 2 := hP_card ▸ hbc.2.1
    have he_le : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have hsw_len := hsw.2.1
    rw [← hP_card] at hbc_h
    dsimp only [P, rs, vInit, evs, cands, batches] at hrs_sp hrs_h hcc_h hbc_h hsg_h hsw_h hsw_len
    dsimp only [P, rs, vInit, evs, cands, batches] at h6 h7 h8 hc_le he_le hL_bound hm_le_sq L ⊢
    rw [hrs_h.1, Nat.zero_add, hcc_h.1, hbc_h.1, hsg_h.1]
    have hsub1 (a b c d e : ℕ) : a + b + c + d + e - (c + d) = a + b + e := by omega
    have hsub2 (a b c d : ℕ) : a + b + c - b - c + d = a + d := by omega
    rw [hsub1, hsw_h.1, hsub2, hsw_len]
    refine max_le (by have := hrs_h.2; omega) (max_le (by have := hcc_h.2; omega)
      (max_le (by have := hbc_h.2; omega) (max_le (by have := hsg_h.2; omega)
        (max_le (by omega) (max_le (by have := hsw_h.2; omega) (max_le (by omega) (by omega)))))))
  · have h1 := hrs.1
    have h2 : (T.computeColVisS rs pList).time ≤ 2414 * n +
        (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 := hcc.1
    have h3 : (T.bisectorCandidatesS rs pList).time ≤
        P.card ^ 2 * (82 * Nat.clog 2 n + 38) + P.card := by
      simpa [← hP_card] using hbc.1
    have h4 : (T.sortAndGroupEventsS evs cands).time ≤ L * Nat.clog 2 L + 2 * L + 2 := hsg.1
    have h5 := hsw.1
    have h6 : vInit.length ≤ P.card := hcc.2.1
    have h7 : batches.length ≤ L := hsg.2.1
    have h8 : (batches.map EventBatch.size).sum ≤ L := hsg.2.2.1
    dsimp only [rs, vInit, evs, cands, batches] at h2 h3 h4 h5 h6 h7 h8 ⊢
    have hmul_sg : L * Nat.clog 2 L ≤ L * (2 * Nat.clog 2 n + 5) :=
      Nat.mul_le_mul_left L hclogL
    have hmul_b1 : (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) ≤
        L * (12 * Nat.clog 2 n + 18) := Nat.mul_le_mul_right _ h8
    have hmul_b2 : batches.length * (5 * Nat.clog 2 n + 8) ≤ L * (5 * Nat.clog 2 n + 8) :=
      Nat.mul_le_mul_right _ h7
    have hmul_v : vInit.length * (2 * Nat.clog 2 n + 3) ≤ P.card * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ h6
    have hmul_L : L * (19 * Nat.clog 2 n + 33) ≤
        (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (19 * Nat.clog 2 n + 33) :=
      Nat.mul_le_mul_right _ hL_bound
    have hmul_m : P.card * (2 * Nat.clog 2 n + 3) ≤ P.card ^ 2 * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ hm_le_sq
    dsimp only [vInit, batches] at hmul_b1 hmul_b2 hmul_v ⊢
    nlinarith only [h1, h2, h3, h4, h5, hmul_sg, hmul_b1, hmul_b2, hmul_v, hmul_L, hmul_m,
      hm_le_sq]

end Terrain

end Papers.arxiv_2301_05049
