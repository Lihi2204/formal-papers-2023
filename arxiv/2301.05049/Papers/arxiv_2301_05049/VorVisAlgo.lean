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

/-- Sweep loop emitting one contiguous segment `(qPrev, b.q, pStar)` per event batch. -/
noncomputable def vorVisSweepLoop (T : Terrain n) (d : Fin n → ℝ → ℝ)
    (H : AVLTree (Fin n)) (qPrev tCur : ℝ) (pStar : Option (Fin n)) :
    List (EventBatch n) → TimeM ℕ (List (ℝ × ℝ × Option (Fin n)))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure [(qPrev, T.xMax, pStar)]
  | b :: rest =>
      let qNext := match rest with
        | [] => T.xMax
        | b' :: _ => b'.q
      let tNext := (b.q + qNext) / 2
      let loCur := distLinearOrder d tCur
      let loNext := distLinearOrder d tNext
      @avlEraseListM n loCur b.dis H >>= fun H₁ ↦
        @avlEraseSwapsM n loCur b.swaps H₁ [] >>= fun (H₂, reinsert) ↦
          @avlInsertListM n loNext reinsert H₂ >>= fun H₃ ↦
            @avlInsertListM n loNext b.app H₃ >>= fun H₄ ↦
              queryStrictMinM d tNext H₄ >>= fun pNext ↦
                T.vorVisSweepLoop d H₄ b.q tNext pNext rest >>= fun tail ↦
                  TimeM.tick 1 >>= fun _ ↦
                    pure ((qPrev, b.q, pStar) :: tail)

/-- Top-level generic sweep-line computation of the Voronoi visibility decomposition for metric
`d`. -/
noncomputable def runVorVisSweep (T : Terrain n) (d : Fin n → ℝ → ℝ) (vInit : List (Fin n))
    (batches : List (EventBatch n)) : TimeM ℕ (List (ℝ × ℝ × Option (Fin n))) :=
  let qFirst := match batches with
    | [] => T.xMax
    | b :: _ => b.q
  let t0 := (T.xMin + qFirst) / 2
  let lo0 := distLinearOrder d t0
  @avlInsertListM n lo0 vInit .nil >>= fun H₀ ↦
    queryStrictMinM d t0 H₀ >>= fun p0 ↦
      T.vorVisSweepLoop d H₀ T.xMin t0 p0 batches


private def NoEventGap {n : ℕ} (allBatches : List (EventBatch n)) (qPrev xMax : ℝ) :
    List (EventBatch n) → Prop
  | [] => qPrev < xMax ∧ ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev xMax
  | b :: _ => ∀ bt ∈ allBatches, bt.q ∉ Set.Ioo qPrev b.q

private theorem vorVisSweepLoop_spec (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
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
    ∀ (batches : List (EventBatch n)) (H : AVLTree (Fin n)) (qPrev : ℝ) (pStar : Option (Fin n)),
      (∀ b ∈ batches, b ∈ allBatches) →
      batches.Pairwise (fun b₁ b₂ ↦ b₁.q < b₂.q) →
      T.xMin ≤ qPrev →
      (∀ b ∈ batches, qPrev < b.q) →
      (∀ b ∈ batches, b.q < T.xMax) →
      NoEventGap allBatches qPrev T.xMax batches →
      (∀ bt ∈ allBatches, qPrev < bt.q → ∃ b ∈ batches, b.q = bt.q) →
      let qCur := match batches with | [] => T.xMax | b :: _ => b.q
      let tCur := (qPrev + qCur) / 2
      @AVLTree.Valid (Fin n) (distLinearOrder d tCur) H →
      @AVLTree.elements (Fin n) (distLinearOrder d tCur) H = T.visibleFinset P tCur →
      pStar = T.metricVorVisOwner P d tCur →
      let res := T.vorVisSweepLoop d H qPrev tCur pStar batches
      res.time ≤ (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
        batches.length * (4 * Nat.clog 2 n + 8) + 1 ∧
      res.ret.length = batches.length + 1 ∧
      IsContiguousDecomp qPrev T.xMax res.ret ∧
      (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.metricVorVisOwner P d t = seg.2.2) := by
  intro batches
  induction batches with
  | nil =>
    intro H qPrev pStar _ _ hmin _ _ hno _
    dsimp only
    intro _hv _hV hpStar
    have hq_lt : qPrev < T.xMax := hno.1
    simp only [vorVisSweepLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_bind, TimeM.ret_pure, List.map_nil, List.sum_nil, List.length_nil,
      List.length_singleton, isContiguousDecomp_singleton, List.mem_singleton]
    refine ⟨by omega, trivial, ⟨trivial, hq_lt, trivial⟩, ?_⟩
    rintro seg rfl t ht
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
  | cons b rest ih =>
    intro H qPrev pStar hsub hpair hmin hgt hlt hno hcov
    dsimp only
    intro hv hV hpStar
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
    -- Step A under `loCur`
    let loCur : LinearOrder (Fin n) := distLinearOrder d tCur
    have her := @avlEraseListM_spec n loCur b.dis H hv
    set H₁ := (@avlEraseListM n loCur b.dis H).ret
    have hH1_el : @AVLTree.elements (Fin n) loCur H₁ =
        T.visibleFinset P tCur \ b.dis.toFinset := by
      rw [her.2.2, hV]
    have hsw := @avlEraseSwapsM_spec n loCur b.swaps H₁ her.2.1 []
    dsimp only at hsw
    set H₂ := (@avlEraseSwapsM n loCur b.swaps H₁ []).ret.1
    set reinsert := (@avlEraseSwapsM n loCur b.swaps H₁ []).ret.2
    -- Step B: transfer `H₂` from `loCur` to `loNext`!
    let loNext : LinearOrder (Fin n) := distLinearOrder d tNext
    have hH2_v_next : @AVLTree.Valid (Fin n) loNext H₂ := by
      refine avlTree_valid_transfer loCur loNext hsw.2.1 fun i hi j hj hlt_ij ↦ ?_
      have hi' := (hsw.2.2.2.1 i).mp hi
      have hj' := (hsw.2.2.2.1 j).mp hj
      rw [hH1_el] at hi' hj'
      exact hmetric.2 b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le hno hno_next
        i hi'.1 j hj'.1 hi'.2 hj'.2 hlt_ij
    -- Step C under `loNext`
    have hins1 := @avlInsertListM_spec n loNext reinsert H₂ hH2_v_next
    set H₃ := (@avlInsertListM n loNext reinsert H₂).ret
    have hins2 := @avlInsertListM_spec n loNext b.app H₃ hins1.2.1
    set H₄ := (@avlInsertListM n loNext b.app H₃).ret
    have hH4_el : @AVLTree.elements (Fin n) loNext H₄ = T.visibleFinset P tNext := by
      rw [hins2.2.2, hins1.2.2, hstep_v b qPrev qNext hb_in hmin hq_lt_b hb_lt_next hqNext_le
        hno hno_next]
      ext x
      simp only [Finset.mem_union, List.mem_toFinset]
      rw [← avlTree_elements_eq loCur loNext H₂, hsw.2.2.2.1, hsw.2.2.2.2, hH1_el]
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
    have hqmin := queryStrictMinM_spec d tNext hins2.2.1
    set pNext := (queryStrictMinM d tNext H₄).ret
    have hpNext : pNext = T.metricVorVisOwner P d tNext := by
      have hiff : ∀ i : Fin n, pNext = some i ↔ tNext ∈ T.metricVoronoiViewshed P d i := by
        intro i
        rw [hqmin.2 i, hH4_el, T.mem_metricVoronoiViewshed_iff, T.mem_visibleFinset]
        constructor
        · rintro ⟨⟨hiP, hvi⟩, hall⟩
          exact ⟨hiP, hvi, fun j hjP hji hvj ↦
            hall j (T.mem_visibleFinset.mpr ⟨hjP, hvj⟩) hji⟩
        · rintro ⟨hiP, hvi, hall⟩
          refine ⟨⟨hiP, hvi⟩, fun j hj hji ↦ ?_⟩
          obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
          exact hall j hjP hji hvj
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
    have hrec := ih H₄ b.q pNext (fun x hx ↦ hsub x (List.mem_cons_of_mem b hx)) hrest_pair
      (le_trans hmin (le_of_lt hq_lt_b)) hb_rest (fun x hx ↦ hlt x (List.mem_cons_of_mem b hx))
      hno_rest_match hcov_rest hins2.2.1 hH4_el hpNext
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
    -- Combine
    unfold vorVisSweepLoop
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
    refine ⟨?_, congrArg (· + 1) hrec.2.1, ?_, ?_⟩
    · have h1 := her.1; have h2 := hsw.1; have h3 := hins1.1; have h4 := hins2.1
      have h5 := hqmin.1; have h6 := hrec.1; have hrl := hsw.2.2.1
      simp only [List.length_nil, zero_add] at hrl
      have hmul : reinsert.length * (2 * Nat.clog 2 n + 3) ≤
          2 * b.swaps.length * (2 * Nat.clog 2 n + 3) :=
        Nat.mul_le_mul_right _ hrl
      have hsz : b.size = b.dis.length + b.app.length + b.swaps.length := rfl
      nlinarith only [h1, h2, h3, h4, h5, h6, hmul, hsz]
    · cases htl : (T.vorVisSweepLoop d H₄ b.q tNext pNext rest).ret with
      | nil => rw [htl] at hrec; simp at hrec
      | cons s0 srest =>
        rw [htl] at hrec
        exact ⟨rfl, hq_lt_b, hrec.2.2.1⟩
    · rintro seg (rfl | hmem) t ht
      · exact hcur_agree t ht
      · exact hrec.2.2.2 seg hmem t ht

/-- Main specification of the generic sweep-line engine `runVorVisSweep`. -/
theorem runVorVisSweep_spec (T : Terrain n) (P : Finset (Fin n)) (d : Fin n → ℝ → ℝ)
    (vInit : List (Fin n)) (batches : List (EventBatch n))
    (hvis : T.BatchVisValid P batches vInit)
    (hmetric : T.MetricBatchValid P d batches) :
    let res := T.runVorVisSweep d vInit batches
    res.time ≤ vInit.length * (2 * Nat.clog 2 n + 3) +
      (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
      batches.length * (4 * Nat.clog 2 n + 8) + (4 * Nat.clog 2 n + 8) ∧
    res.ret.length = batches.length + 1 ∧
    IsContiguousDecomp T.xMin T.xMax res.ret ∧
    (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1, T.metricVorVisOwner P d t = seg.2.2) := by
  obtain ⟨hopen, hpair, hconst_v, hinit_v, hstep_v⟩ := hvis
  set qFirst := match batches with | [] => T.xMax | b :: _ => b.q
  set t0 := (T.xMin + qFirst) / 2
  let lo0 : LinearOrder (Fin n) := distLinearOrder d t0
  have hins := @avlInsertListM_spec n lo0 vInit .nil (@AVLTree.valid_nil (Fin n) lo0)
  set H₀ := (@avlInsertListM n lo0 vInit .nil).ret
  have hH0_el : @AVLTree.elements (Fin n) lo0 H₀ = T.visibleFinset P t0 := by
    rw [hins.2.2, @AVLTree.elements_nil (Fin n) lo0, Finset.empty_union]
    exact hinit_v.symm
  have hq0 := queryStrictMinM_spec d t0 hins.2.1
  set p0 := (queryStrictMinM d t0 H₀).ret
  have hp0 : p0 = T.metricVorVisOwner P d t0 := by
    have hiff : ∀ i : Fin n, p0 = some i ↔ t0 ∈ T.metricVoronoiViewshed P d i := by
      intro i
      rw [hq0.2 i, hH0_el, T.mem_metricVoronoiViewshed_iff, T.mem_visibleFinset]
      constructor
      · rintro ⟨⟨hiP, hvi⟩, hall⟩
        exact ⟨hiP, hvi, fun j hjP hji hvj ↦ hall j (T.mem_visibleFinset.mpr ⟨hjP, hvj⟩) hji⟩
      · rintro ⟨hiP, hvi, hall⟩
        refine ⟨⟨hiP, hvi⟩, fun j hj hji ↦ ?_⟩
        obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
        exact hall j hjP hji hvj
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
  have hloop := T.vorVisSweepLoop_spec P d batches hconst_v hstep_v hmetric batches H₀ T.xMin p0
    (fun _ h ↦ h) hpair le_rfl (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).1)
    (fun b hb ↦ (T.mem_openDomain_iff.mp (hopen b hb)).2) hno0 (fun bt hbt _ ↦ ⟨bt, hbt, rfl⟩)
    hins.2.1 hH0_el hp0
  dsimp only at hloop
  unfold runVorVisSweep
  simp only [TimeM.time_bind, TimeM.ret_bind]
  change (@avlInsertListM n lo0 vInit .nil).time +
    ((queryStrictMinM d t0 H₀).time + (T.vorVisSweepLoop d H₀ T.xMin t0 p0 batches).time) ≤ _ ∧ _
  exact ⟨by
    have h1 := hins.1; have h2 := hq0.1
    have h3 : (T.vorVisSweepLoop d H₀ T.xMin t0 p0 batches).time ≤
        (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
        batches.length * (4 * Nat.clog 2 n + 8) + 1 := hloop.1
    omega,
    hloop.2.1, hloop.2.2.1, hloop.2.2.2⟩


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
    TimeM ℕ (List (ℝ × ℝ × Option (Fin n))) :=
  T.buildRayShooter >>= fun rs ↦
    T.computeColVis rs pList >>= fun (vInit, evs) ↦
      T.bisectorCandidates rs pList >>= fun cands ↦
        T.sortAndGroupEvents evs cands >>= fun batches ↦
          T.runVorVisSweep (fun i t ↦ dist (T.vertices i) (T.point t)) vInit batches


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
    -- 2. Space bound: `O(m^2 + k_c)` output segments (with `O(n)` ray-shooting structure)
    res.ret.length ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 + 1 ∧
    -- 3. Time bound: `O(n + (m^2 + k_c) log n)`
    res.time ≤ 4814 * n +
      (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
      (300 * Nat.clog 2 n + 390) * P.card ^ 2 + (4 * Nat.clog 2 n + 20) := by
  set P := pList.toFinset
  have hP_card : P.card = pList.length := List.toFinset_card_of_nodup hnodup
  have hP_le_n : P.card ≤ n := by
    have := Finset.card_le_univ P; simpa [Fintype.card_fin] using this
  have hm_le_sq : P.card ≤ P.card ^ 2 := Nat.le_self_pow (by decide) P.card
  have hrs := T.buildRayShooter_spec
  set rs := T.buildRayShooter.ret
  have hcc := T.computeColVis_spec hntc hrs.2 pList hnodup
  dsimp only at hcc
  set vInit := (T.computeColVis rs pList).ret.1
  set evs := (T.computeColVis rs pList).ret.2
  have hbc := T.bisectorCandidates_spec hrs.2 pList hnodup
  set cands := (T.bisectorCandidates rs pList).ret
  have hsg := T.sortAndGroupEvents_spec evs cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents evs cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs.2 pList hnodup cands
  dsimp only at hbv
  have hmv := T.metricBatchValid_euclidean hntc hrs.2 pList hnodup
  dsimp only at hmv
  have hsw := T.runVorVisSweep_spec P (fun i t ↦ dist (T.vertices i) (T.point t)) vInit batches
    hbv hmv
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
  unfold computeVorVis
  simp only [TimeM.time_bind, TimeM.ret_bind]
  change _ ∧ _ ∧
    (T.runVorVisSweep (fun i t ↦ dist (T.vertices i) (T.point t)) vInit batches).ret.length ≤ _ ∧
    T.buildRayShooter.time + ((T.computeColVis rs pList).time +
      ((T.bisectorCandidates rs pList).time +
      ((T.sortAndGroupEvents evs cands).time +
        (T.runVorVisSweep (fun i t ↦ dist (T.vertices i) (T.point t)) vInit batches).time))) ≤ _
  refine ⟨hsw.2.2.1, fun seg hseg t ht ↦ ?_, by
    have h1 := hsw.2.1; have h2 := hsg.2.1; omega, ?_⟩
  · rw [← T.metricVorVisOwner_euclidean, hsw.2.2.2 seg hseg t ht]
  · have h1 := hrs.1
    have h2 : (T.computeColVis rs pList).time ≤ 2414 * n +
        (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 := hcc.1
    have h3 : (T.bisectorCandidates rs pList).time ≤
        P.card ^ 2 * (82 * Nat.clog 2 n + 38) + P.card := by
      simpa [← hP_card] using hbc.1
    have h4 : (T.sortAndGroupEvents evs cands).time ≤ L * Nat.clog 2 L + 2 * L + 2 := hsg.1
    have h5 := hsw.1
    have h6 : vInit.length ≤ P.card := hcc.2.1
    have h7 : batches.length ≤ L := hsg.2.1
    have h8 : (batches.map EventBatch.size).sum ≤ L := hsg.2.2.1
    have hmul_sg : L * Nat.clog 2 L ≤ L * (2 * Nat.clog 2 n + 5) :=
      Nat.mul_le_mul_left L hclogL
    have hmul_b1 : (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) ≤
        L * (12 * Nat.clog 2 n + 18) := Nat.mul_le_mul_right _ h8
    have hmul_b2 : batches.length * (4 * Nat.clog 2 n + 8) ≤ L * (4 * Nat.clog 2 n + 8) :=
      Nat.mul_le_mul_right _ h7
    have hmul_v : vInit.length * (2 * Nat.clog 2 n + 3) ≤ P.card * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ h6
    have hmul_L : L * (18 * Nat.clog 2 n + 33) ≤
        (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) :=
      Nat.mul_le_mul_right _ hL_bound
    have hmul_m : P.card * (2 * Nat.clog 2 n + 3) ≤ P.card ^ 2 * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ hm_le_sq
    nlinarith only [h1, h2, h3, h4, h5, hmul_sg, hmul_b1, hmul_b2, hmul_v, hmul_L, hmul_m,
      hm_le_sq]

end Terrain

end Papers.arxiv_2301_05049
