module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.StageIExact
import Mathlib.Tactic.Linarith

/-!
# Stage II Path Builders and `TimeM` Scanning Primitives

This module provides the path-surgery helpers, explicit `O(1)` 1-, 2-, 3-, and 4-link subpath
constructors, and `Cslib.Algorithms.Lean.TimeM` scanning primitives used by Algorithm 1
(`recoveryStepM`) and Stage II (`runStageIIM`) in `StageII.lean`.

## Main definitions

* `mkPath1`, `mkPath2`, `mkPath3`, `mkPath4`: Explicit `O(1)` $C$-oriented subpath builders.
* `mkPath3OfDelta`, `mkPath3OfNonAdj`, `mkPath4OfClaim5`: Geometric 3-link (Δ and Lemma 4.2) and
  4-link (Claim 5) subpath builders.
* `findPtInListM`, `findPsiInListM`, `findPsiAcrossDirsM`, `findDeltaInListM`,
  `findDeltaAcrossDirsM`, `findNonAdjNonemptyDirM`, `findNonemptyDirM`: Linear-scan `TimeM`
  primitives for Stage II backward recovery.

## Main results

* `concat_head_dir`, `concat_visitsInOrder_cons`, `minLinkDist_last_le_of_isTour`: Path surgery
  invariants for backward tour assembly.
* `mkPath1_spec` through `mkPath4OfClaim5_spec` and `findPtInListM_spec` through
  `findNonemptyDirM_spec`: Exact functional and tick-bound specifications.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-! ### Path concatenation head-direction and start-position helpers -/

/-- `pushLink` preserves the head direction of any nonempty path. -/
public theorem pushLink_head_dir {C : OrientationSet} (π : COrientedPath C) (l : Link C)
    (hne : π.links ≠ []) :
    ((π.pushLink l).links.head (π.pushLink_links_ne_nil l)).dir = (π.links.head hne).dir := by
  have hpos : 0 < π.links.length := List.length_pos_of_ne_nil hne
  have hpos' : 0 < (π.pushLink l).links.length :=
    List.length_pos_of_ne_nil (π.pushLink_links_ne_nil l)
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
  by_cases hdir : (π.links.getLast hne).dir = l.dir
  · have hlinks := π.pushLink_links_of_eq l hne hdir
    have hdl_len : π.links.dropLast.length = π.links.length - 1 := List.length_dropLast
    by_cases h1 : π.links.length = 1
    · have hdl_nil : π.links.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hgl_eq : π.links.getLast hne = π.links[0]'hpos := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h0 : (π.pushLink l).links[0]'hpos' =
          ⟨(π.links.getLast hne).dir, (π.links.getLast hne).len + l.len,
            (π.links.getLast hne).dir_mem,
            add_nonneg (π.links.getLast hne).len_nonneg l.len_nonneg⟩ := by
        simp [hlinks, hdl_nil]
      rw [h0, hgl_eq]
    · have h0_lt : 0 < π.links.dropLast.length := by omega
      have h0 : (π.pushLink l).links[0]'hpos' = π.links[0]'hpos := by
        have h' : (π.pushLink l).links[0]'hpos' =
            (π.links.dropLast ++
              [⟨(π.links.getLast hne).dir, (π.links.getLast hne).len + l.len,
                (π.links.getLast hne).dir_mem,
                add_nonneg (π.links.getLast hne).len_nonneg l.len_nonneg⟩])[0]'(by
              rw [← hlinks]; exact hpos') := by simp only [hlinks]
        rw [h', List.getElem_append_left h0_lt, List.getElem_dropLast]
      rw [h0]
  · have hlinks := π.pushLink_links_of_ne l hne hdir
    have h0 : (π.pushLink l).links[0]'hpos' = π.links[0]'hpos := by
      have h' : (π.pushLink l).links[0]'hpos' =
          (π.links ++ [l])[0]'(by rw [← hlinks]; exact hpos') := by simp only [hlinks]
      rw [h', List.getElem_append_left hpos]
    rw [h0]

/-- `appendLinks` preserves nonemptiness and head direction of a nonempty prefix path. -/
public theorem appendLinks_head_dir {C : OrientationSet} (π : COrientedPath C) (ls : List (Link C))
    (hne : π.links ≠ []) :
    ∃ hne' : (π.appendLinks ls).links ≠ [],
      ((π.appendLinks ls).links.head hne').dir = (π.links.head hne).dir := by
  induction ls generalizing π with
  | nil =>
    refine ⟨by rw [COrientedPath.appendLinks_nil]; exact hne, ?_⟩
    simp only [COrientedPath.appendLinks_nil]
  | cons l rest ih =>
    obtain ⟨hne', hhd⟩ := ih (π.pushLink l) (π.pushLink_links_ne_nil l)
    refine ⟨by simpa only [COrientedPath.appendLinks_cons] using hne', ?_⟩
    have h1 := pushLink_head_dir π l hne
    simpa only [COrientedPath.appendLinks_cons] using hhd.trans h1

/-- `concat` preserves nonemptiness and head direction of a nonempty prefix path. -/
public theorem concat_head_dir {C : OrientationSet} (π₁ π₂ : COrientedPath C)
    (hne : π₁.links ≠ []) :
    ∃ hne' : (π₁.concat π₂).links ≠ [],
      ((π₁.concat π₂).links.head hne').dir = (π₁.links.head hne).dir := by
  rw [COrientedPath.concat_eq_appendLinks]
  exact appendLinks_head_dir π₁ π₂.links hne

/-- The starting position (`idx = 0`, `param = 0`) of any `COrientedPath`. -/
private def startPos {C : OrientationSet} (π : COrientedPath C) : COrientedPath.PathPos π where
  idx := 0
  param := 0
  idx_bound :=
    if h0 : π.links.length = 0 then Or.inr ⟨h0, rfl⟩
    else Or.inl (by change 0 < π.links.length; omega)
  param_nonneg := le_rfl
  param_le := fun h ↦ (π.links[0]'h).len_nonneg
  param_zero_of_empty := fun _ ↦ rfl

private theorem evalPos_startPos {C : OrientationSet} (π : COrientedPath C) :
    π.evalPos (startPos π) = π.start := by
  by_cases hlt : (startPos π).idx < π.links.length
  · rw [COrientedPath.evalPos_of_lt _ hlt, COrientedPath.vertex_eq_add_take]
    simp [startPos]
  · rw [COrientedPath.evalPos_of_not_lt _ hlt]

/-- Prepending a segment path `π₁` (starting on `e_k`) to a suffix `π₂` visiting `e_{k+1}..e_n`
yields a path visiting `e_k, e_{k+1}, ..., e_n` in order. -/
public theorem concat_visitsInOrder_cons {C : OrientationSet} {n k : ℕ}
    (inst : ProblemInstance C n) (hk : k ≤ n) {π₁ π₂ : COrientedPath C}
    (hjoin : π₂.start = π₁.endpoint)
    (hs1 : π₁.start ∈ (inst.extSeg ⟨k, by omega⟩).toSet)
    (hvis2 : π₂.VisitsInOrder (fun j : Fin (n - k) ↦ inst.extSeg ⟨k + 1 + j.1, by omega⟩)) :
    (π₁.concat π₂).VisitsInOrder
      (fun j : Fin (n + 1 - k) ↦ inst.extSeg ⟨k + j.1, by omega⟩) := by
  obtain ⟨pos2, hmono2, hmem2⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis2
  obtain ⟨p0, hp0_i, hp0_p, hp0_e⟩ := π₁.exists_liftPos_concat_left π₂ (startPos π₁)
  obtain ⟨liftR, hR_mono, hR_dom, _, hR_eval⟩ := π₁.exists_liftPos_concat_right π₂ hjoin
  rw [COrientedPath.visitsInOrder_iff]
  refine ⟨fun j ↦ if hj : j.1 = 0 then p0 else liftR (pos2 ⟨j.1 - 1, by omega⟩), ?_, ?_⟩
  · intro j₁ j₂ hj
    dsimp only; split_ifs with h1 h2 h2
    · exact COrientedPath.PathPos.le_refl _
    · exact hR_dom (startPos π₁) p0 hp0_i hp0_p _
    · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
    · exact hR_mono _ _ (hmono2 ⟨j₁.1 - 1, by omega⟩ ⟨j₂.1 - 1, by omega⟩
        (Fin.mk_le_mk.2 (by omega)))
  · intro j
    dsimp only; split_ifs with hj
    · rw [hp0_e, evalPos_startPos]
      have hseg : inst.extSeg ⟨k + j.1, by omega⟩ = inst.extSeg ⟨k, by omega⟩ := by
        congr 1; ext; dsimp; omega
      rwa [hseg]
    · rw [hR_eval]
      have hseg : inst.extSeg ⟨k + j.1, by omega⟩ =
          inst.extSeg ⟨k + 1 + (j.1 - 1), by omega⟩ := by
        congr 1; ext; dsimp; omega
      rw [hseg]; exact hmem2 ⟨j.1 - 1, by omega⟩

/-- Helper: there exists a direction `w ∈ C.dirs` distinct from any two given vectors. -/
private theorem exists_dir_ne_two' (C : OrientationSet) (u v : Plane) :
    ∃ w ∈ C.dirs, w ≠ u ∧ w ≠ v := by
  classical
  have hcard : 2 < C.dirs.card := by have h4 : 4 ≤ C.dirs.card := C.four_le_card; omega
  have hpos : 0 < ((C.dirs.erase u).erase v).card := by
    have h1 : C.dirs.card - 1 ≤ (C.dirs.erase u).card := Finset.pred_card_le_card_erase
    have h2 : (C.dirs.erase u).card - 1 ≤ ((C.dirs.erase u).erase v).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
  exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩

/-- Every tour of `inst` has length at least `inst.minLinkDist (n + 1) le_rfl`. -/
public theorem minLinkDist_last_le_of_isTour {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) {π : COrientedPath C} (hπ : π.IsTour inst.s inst.t inst.segs) :
    inst.minLinkDist (n + 1) le_rfl ≤ π.length := by
  rw [COrientedPath.isTour_iff] at hπ
  apply inst.minLinkDist_le_of_path le_rfl π hπ.1 (by rw [inst.extSeg_last_toSet, hπ.2.1]; rfl)
  rw [COrientedPath.visitsInOrder_iff]
  obtain ⟨pos', hm', hmem'⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hπ.2.2
  refine ⟨fun j ↦ if hj : j.1 < n then pos' ⟨j.1, hj⟩ else π.endPos, ?_, ?_⟩
  · intro i j hij
    dsimp only; split_ifs with hi hj hj
    · exact hm' ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · exact COrientedPath.PathPos.le_endPos _
    · exfalso; have : i.1 ≤ j.1 := hij; omega
    · exact COrientedPath.PathPos.le_refl _
  · intro j
    dsimp only; split_ifs with hj
    · have hseg : inst.prefixSegs (n + 1) le_rfl j = inst.segs ⟨j.1, hj⟩ := by
        rw [inst.prefixSegs_apply]; exact inst.extSeg_succ_cast ⟨j.1, hj⟩
      rw [hseg]; exact hmem' ⟨j.1, hj⟩
    · have hseg : inst.prefixSegs (n + 1) le_rfl j = inst.extSeg ⟨n + 1, by omega⟩ := by
        rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
      rw [hseg, inst.extSeg_last_toSet, COrientedPath.evalPos_endPos, hπ.2.1]
      exact Set.mem_singleton _

/-! ### Explicit `O(1)` segment-path constructors (1, 2, 3, and 4 links) -/

/-- Build a 1-link `COrientedPath` from `p` to `p + t • c` along `c`. -/
public def mkPath1 {C : OrientationSet} (p c : Plane) (t : ℝ) (hc : c ∈ C.dirs) (ht : 0 ≤ t) :
    COrientedPath C :=
  { start := p
    links := [⟨c, t, hc, ht⟩]
    adj_ne := fun _ h ↦ by simp at h }

/-- Specification of `mkPath1`. -/
public theorem mkPath1_spec {C : OrientationSet} (p c : Plane) (t : ℝ)
    (hc : c ∈ C.dirs) (ht : 0 ≤ t) :
    let π := mkPath1 p c t hc ht
    π.start = p ∧ π.endpoint = p + t • c ∧ π.length = 1 ∧
    ∃ hne : π.links ≠ [], (π.links.head hne).dir = c ∧ (π.links.getLast hne).dir = c := by
  refine ⟨rfl, ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
  rw [COrientedPath.endpoint_eq_add_displacement]
  simp [mkPath1]

/-- Build a 2-link `COrientedPath` from `p` to `p + t₁ • c₁ + t₂ • c₂` (`c₁ ≠ c₂`). -/
public def mkPath2 {C : OrientationSet} (p c₁ c₂ : Plane) (t₁ t₂ : ℝ)
    (hc1 : c₁ ∈ C.dirs) (hc2 : c₂ ∈ C.dirs) (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hne : c₁ ≠ c₂) :
    COrientedPath C :=
  { start := p
    links := [⟨c₁, t₁, hc1, ht1⟩, ⟨c₂, t₂, hc2, ht2⟩]
    adj_ne := fun i hi ↦ by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using hne }

/-- Specification of `mkPath2`. -/
public theorem mkPath2_spec {C : OrientationSet} (p c₁ c₂ : Plane) (t₁ t₂ : ℝ)
    (hc1 : c₁ ∈ C.dirs) (hc2 : c₂ ∈ C.dirs) (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hne : c₁ ≠ c₂) :
    let π := mkPath2 p c₁ c₂ t₁ t₂ hc1 hc2 ht1 ht2 hne
    π.start = p ∧ π.endpoint = p + t₁ • c₁ + t₂ • c₂ ∧ π.length = 2 ∧
    ∃ hne' : π.links ≠ [], (π.links.head hne').dir = c₁ ∧ (π.links.getLast hne').dir = c₂ := by
  refine ⟨rfl, ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
  rw [COrientedPath.endpoint_eq_add_displacement]
  simp [mkPath2, add_assoc]

/-- Build a 3-link `COrientedPath` from `p` with adjacent distinct links `l0, l1, l2`. -/
public def mkPath3 {C : OrientationSet} (p : Plane) (l0 l1 l2 : Link C)
    (h01 : l0.dir ≠ l1.dir) (h12 : l1.dir ≠ l2.dir) : COrientedPath C :=
  { start := p
    links := [l0, l1, l2]
    adj_ne := fun i hi ↦ by
      have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi' with rfl | rfl
      · simpa using h01
      · simpa using h12 }

/-- Specification of `mkPath3`. -/
public theorem mkPath3_spec {C : OrientationSet} (p : Plane) (l0 l1 l2 : Link C)
    (h01 : l0.dir ≠ l1.dir) (h12 : l1.dir ≠ l2.dir) :
    let π := mkPath3 p l0 l1 l2 h01 h12
    π.start = p ∧ π.endpoint = p + l0.len • l0.dir + l1.len • l1.dir + l2.len • l2.dir ∧
    π.length = 3 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = l0.dir ∧ (π.links.getLast hne').dir = l2.dir := by
  refine ⟨rfl, ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
  rw [COrientedPath.endpoint_eq_add_displacement]
  simp [mkPath3, add_assoc]

/-- Build a 4-link `COrientedPath` from `p` with adjacent distinct links `l0, l1, l2, l3`. -/
public def mkPath4 {C : OrientationSet} (p : Plane) (l0 l1 l2 l3 : Link C)
    (h01 : l0.dir ≠ l1.dir) (h12 : l1.dir ≠ l2.dir) (h23 : l2.dir ≠ l3.dir) : COrientedPath C :=
  { start := p
    links := [l0, l1, l2, l3]
    adj_ne := fun i hi ↦ by
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi' with rfl | rfl | rfl
      · simpa using h01
      · simpa using h12
      · simpa using h23 }

/-- Specification of `mkPath4`. -/
public theorem mkPath4_spec {C : OrientationSet} (p : Plane) (l0 l1 l2 l3 : Link C)
    (h01 : l0.dir ≠ l1.dir) (h12 : l1.dir ≠ l2.dir) (h23 : l2.dir ≠ l3.dir) :
    let π := mkPath4 p l0 l1 l2 l3 h01 h12 h23
    π.start = p ∧
    π.endpoint = p + l0.len • l0.dir + l1.len • l1.dir + l2.len • l2.dir + l3.len • l3.dir ∧
    π.length = 4 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = l0.dir ∧ (π.links.getLast hne').dir = l3.dir := by
  refine ⟨rfl, ?_, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
  rw [COrientedPath.endpoint_eq_add_displacement]
  simp [mkPath4, add_assoc]

/-- Construct a 3-link `COrientedPath` from `p` (starting in `c_d`) to `p + t₁ • c_d + t₂ • c_m`
(ending in `c_cur`), given `c_m ≠ c_d`. -/
public noncomputable def mkPath3OfDelta {C : OrientationSet} (p c_d c_m c_cur : Plane)
    (t₁ t₂ : ℝ) (hcd : c_d ∈ C.dirs) (hcm : c_m ∈ C.dirs) (hccur : c_cur ∈ C.dirs)
    (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hcm_ne : c_m ≠ c_d) : COrientedPath C :=
  let _ := Classical.propDecidable (c_m ≠ c_cur)
  if hmj : c_m ≠ c_cur then
    mkPath3 p ⟨c_d, t₁, hcd, ht1⟩ ⟨c_m, t₂, hcm, ht2⟩ ⟨c_cur, 0, hccur, le_rfl⟩ hcm_ne.symm hmj
  else
    let h := exists_dir_ne_two' C c_d c_cur
    let w := Classical.choose h
    let hw := Classical.choose_spec h
    mkPath3 p ⟨c_d, t₁, hcd, ht1⟩ ⟨w, 0, hw.1, le_rfl⟩ ⟨c_cur, t₂, hccur, ht2⟩ hw.2.1.symm hw.2.2

/-- Specification of `mkPath3OfDelta`. -/
public theorem mkPath3OfDelta_spec {C : OrientationSet} (p c_d c_m c_cur : Plane)
    (t₁ t₂ : ℝ) (hcd : c_d ∈ C.dirs) (hcm : c_m ∈ C.dirs) (hccur : c_cur ∈ C.dirs)
    (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hcm_ne : c_m ≠ c_d) :
    let π := mkPath3OfDelta p c_d c_m c_cur t₁ t₂ hcd hcm hccur ht1 ht2 hcm_ne
    π.start = p ∧ π.endpoint = p + t₁ • c_d + t₂ • c_m ∧ π.length = 3 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = c_d ∧ (π.links.getLast hne').dir = c_cur := by
  unfold mkPath3OfDelta
  split_ifs with hmj
  · obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
      mkPath3_spec p ⟨c_d, t₁, hcd, ht1⟩ ⟨c_m, t₂, hcm, ht2⟩ ⟨c_cur, 0, hccur, le_rfl⟩
        hcm_ne.symm hmj
    exact ⟨hs, by simpa using he, hl, hne, hhd, hgl⟩
  · push Not at hmj
    let h := exists_dir_ne_two' C c_d c_cur
    let w := Classical.choose h
    let hw := Classical.choose_spec h
    obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
      mkPath3_spec p ⟨c_d, t₁, hcd, ht1⟩ ⟨w, 0, hw.1, le_rfl⟩ ⟨c_cur, t₂, hccur, ht2⟩
        hw.2.1.symm hw.2.2
    exact ⟨hs, by simpa [hmj] using he, hl, hne, hhd, hgl⟩

/-- Helper: given `q = p + t₁ • c_a + t₂ • c + t₃ • c_cur` (`t₁, t₂, t₃ ≥ 0`), construct a 3-link
path from `p` (starting in `c_a`) to `q` (ending in `c_cur`). -/
private noncomputable def mkPath3FromDecomp {C : OrientationSet} (p c_a c c_cur : Plane)
    (t₁ t₂ t₃ : ℝ) (hca : c_a ∈ C.dirs) (hc : c ∈ C.dirs) (hccur : c_cur ∈ C.dirs)
    (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (ht3 : 0 ≤ t₃) : COrientedPath C :=
  let _ := Classical.propDecidable (c = c_a)
  let _ := Classical.propDecidable (c = c_cur)
  if _hca_eq : c = c_a then
    let hw_ex := exists_dir_ne_two' C c_a c_cur
    let w := Classical.choose hw_ex
    let hw := Classical.choose_spec hw_ex
    mkPath3 p ⟨c_a, t₁ + t₂, hca, add_nonneg ht1 ht2⟩
      ⟨w, 0, hw.1, le_rfl⟩ ⟨c_cur, t₃, hccur, ht3⟩ hw.2.1.symm hw.2.2
  else if _hcc_eq : c = c_cur then
    let hw_ex := exists_dir_ne_two' C c_a c_cur
    let w := Classical.choose hw_ex
    let hw := Classical.choose_spec hw_ex
    mkPath3 p ⟨c_a, t₁, hca, ht1⟩
      ⟨w, 0, hw.1, le_rfl⟩ ⟨c_cur, t₂ + t₃, hccur, add_nonneg ht2 ht3⟩ hw.2.1.symm hw.2.2
  else
    mkPath3 p ⟨c_a, t₁, hca, ht1⟩ ⟨c, t₂, hc, ht2⟩ ⟨c_cur, t₃, hccur, ht3⟩
      (Ne.symm _hca_eq) _hcc_eq

private theorem mkPath3FromDecomp_spec {C : OrientationSet} (p c_a c c_cur : Plane)
    (t₁ t₂ t₃ : ℝ) (hca : c_a ∈ C.dirs) (hc : c ∈ C.dirs) (hccur : c_cur ∈ C.dirs)
    (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (ht3 : 0 ≤ t₃) :
    let π := mkPath3FromDecomp p c_a c c_cur t₁ t₂ t₃ hca hc hccur ht1 ht2 ht3
    π.start = p ∧ π.endpoint = p + t₁ • c_a + t₂ • c + t₃ • c_cur ∧ π.length = 3 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = c_a ∧ (π.links.getLast hne').dir = c_cur := by
  unfold mkPath3FromDecomp
  by_cases hca_eq : c = c_a
  · rw [dite_eq_left hca_eq]
    let hw_ex := exists_dir_ne_two' C c_a c_cur
    obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
      mkPath3_spec p ⟨c_a, t₁ + t₂, hca, add_nonneg ht1 ht2⟩
        ⟨Classical.choose hw_ex, 0, (Classical.choose_spec hw_ex).1, le_rfl⟩
        ⟨c_cur, t₃, hccur, ht3⟩
        (Classical.choose_spec hw_ex).2.1.symm (Classical.choose_spec hw_ex).2.2
    dsimp only at he
    refine ⟨hs, ?_, hl, hne, hhd, hgl⟩
    rw [he, hca_eq]; simp only [zero_smul, add_zero, add_smul, add_assoc]
  · rw [dite_eq_right hca_eq]
    by_cases hcc_eq : c = c_cur
    · rw [dite_eq_left hcc_eq]
      let hw_ex := exists_dir_ne_two' C c_a c_cur
      obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
        mkPath3_spec p ⟨c_a, t₁, hca, ht1⟩
          ⟨Classical.choose hw_ex, 0, (Classical.choose_spec hw_ex).1, le_rfl⟩
          ⟨c_cur, t₂ + t₃, hccur, add_nonneg ht2 ht3⟩
          (Classical.choose_spec hw_ex).2.1.symm (Classical.choose_spec hw_ex).2.2
      dsimp only at he
      refine ⟨hs, ?_, hl, hne, hhd, hgl⟩
      rw [he, hcc_eq]; simp only [zero_smul, add_zero, add_smul, add_assoc]
    · rw [dite_eq_right hcc_eq]
      obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
        mkPath3_spec p ⟨c_a, t₁, hca, ht1⟩ ⟨c, t₂, hc, ht2⟩ ⟨c_cur, t₃, hccur, ht3⟩
          (Ne.symm hca_eq) hcc_eq
      exact ⟨hs, he, hl, hne, hhd, hgl⟩

/-- Construct a 3-link `COrientedPath` from `p` (starting in `c_a`) to any `q : Plane`
(ending in `c_cur`) when `¬ IsAdjDir C c_a c_cur` (Lemma 4.2). -/
public noncomputable def mkPath3OfNonAdj {C : OrientationSet} (p q c_a c_cur : Plane)
    (hca : c_a ∈ C.dirs) (hccur : c_cur ∈ C.dirs) (hna : ¬ IsAdjDir C c_a c_cur) :
    COrientedPath C :=
  let h1 : c_cur ≠ C.cwPrev c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_cur).2 (Or.inl h))
  let h2 : c_cur ≠ c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_cur).2 (Or.inr (Or.inl h)))
  let h3 : c_cur ≠ C.cwNext c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_cur).2 (Or.inr (Or.inr h)))
  let hex := lemma4_2_two_turn_covers_plane (a := {p}) (Set.singleton_nonempty p)
    hca hccur h1 h2 h3 q
  let c := Classical.choose hex
  let hex1 := Classical.choose_spec hex
  let hqm := Classical.choose_spec hex1.2.2
  let hpsi := mem_psi_iff.1 hqm.1
  let hp1_spec := Classical.choose_spec hpsi
  let t₁ := Classical.choose hp1_spec.2
  let ht1_spec := Classical.choose_spec hp1_spec.2
  let t₂ := Classical.choose ht1_spec
  let ht2_spec := Classical.choose_spec ht1_spec
  let hray := mem_Ray_iff.1 hqm.2
  let t₃ := Classical.choose hray
  let ht3_spec := Classical.choose_spec hray
  mkPath3FromDecomp p c_a c c_cur t₁ t₂ t₃ hca hex1.1 hccur ht2_spec.1 ht2_spec.2.1 ht3_spec.1

/-- Specification of `mkPath3OfNonAdj`. -/
public theorem mkPath3OfNonAdj_spec {C : OrientationSet} (p q c_a c_cur : Plane)
    (hca : c_a ∈ C.dirs) (hccur : c_cur ∈ C.dirs) (hna : ¬ IsAdjDir C c_a c_cur) :
    let π := mkPath3OfNonAdj p q c_a c_cur hca hccur hna
    π.start = p ∧ π.endpoint = q ∧ π.length = 3 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = c_a ∧ (π.links.getLast hne').dir = c_cur := by
  unfold mkPath3OfNonAdj
  dsimp only
  let h1 : c_cur ≠ C.cwPrev c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_cur).2 (Or.inl h))
  let h2 : c_cur ≠ c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_cur).2 (Or.inr (Or.inl h)))
  let h3 : c_cur ≠ C.cwNext c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_cur).2 (Or.inr (Or.inr h)))
  let hex := lemma4_2_two_turn_covers_plane (a := {p}) (Set.singleton_nonempty p)
    hca hccur h1 h2 h3 q
  let hex1 := Classical.choose_spec hex
  let hqm := Classical.choose_spec hex1.2.2
  let hpsi := mem_psi_iff.1 hqm.1
  let hp1_spec := Classical.choose_spec hpsi
  let ht1_spec := Classical.choose_spec hp1_spec.2
  let ht2_spec := Classical.choose_spec ht1_spec
  let hray := mem_Ray_iff.1 hqm.2
  let ht3_spec := Classical.choose_spec hray
  obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
    mkPath3FromDecomp_spec p c_a (Classical.choose hex) c_cur (Classical.choose hp1_spec.2)
      (Classical.choose ht1_spec) (Classical.choose hray) hca hex1.1 hccur
      ht2_spec.1 ht2_spec.2.1 ht3_spec.1
  have hp1_eq : Classical.choose hpsi = p := Set.mem_singleton_iff.1 hp1_spec.1
  have hqm_eq : Classical.choose hex1.2.2 =
      p + Classical.choose hp1_spec.2 • c_a +
        Classical.choose ht1_spec • Classical.choose hex :=
    ht2_spec.2.2.trans (congrArg (fun x ↦
      x + Classical.choose hp1_spec.2 • c_a +
        Classical.choose ht1_spec • Classical.choose hex) hp1_eq)
  have hq_eq : q = p + Classical.choose hp1_spec.2 • c_a +
      Classical.choose ht1_spec • Classical.choose hex + Classical.choose hray • c_cur :=
    ht3_spec.2.trans (congrArg (fun x ↦ x + Classical.choose hray • c_cur) hqm_eq)
  exact ⟨hs, he.trans hq_eq.symm, hl, hne, hhd, hgl⟩

/-- Helper: given `α : ℝ`, `b ≥ 0`, `v' ∈ C.dirs` (`v' ≠ c_a`, `v' ≠ -c_a`), construct a 4-link
path from `p` (starting in `c_a`) to `p + α • c_a + b • v'` (ending in `c_cur`). -/
private noncomputable def mkPath4FromCramer {C : OrientationSet} (p c_a v' c_cur : Plane)
    (α b : ℝ) (hca : c_a ∈ C.dirs) (hv' : v' ∈ C.dirs) (hccur : c_cur ∈ C.dirs)
    (hb : 0 ≤ b) (hne1 : v' ≠ c_a) (hne2 : v' ≠ -c_a) : COrientedPath C :=
  let _ := Classical.propDecidable (0 ≤ α)
  let _ := Classical.propDecidable (v' ≠ c_cur)
  if hα : 0 ≤ α then
    let hw_ex := exists_dir_ne_two' C v' c_cur
    let w := Classical.choose hw_ex
    let hw := Classical.choose_spec hw_ex
    mkPath4 p ⟨c_a, α, hca, hα⟩ ⟨v', b, hv', hb⟩ ⟨w, 0, hw.1, le_rfl⟩
      ⟨c_cur, 0, hccur, le_rfl⟩ hne1.symm hw.2.1.symm hw.2.2
  else if hvj : v' ≠ c_cur then
    mkPath4 p ⟨c_a, 0, hca, le_rfl⟩ ⟨-c_a, -α, C.neg_mem c_a hca, by linarith⟩
      ⟨v', b, hv', hb⟩ ⟨c_cur, 0, hccur, le_rfl⟩
      (C.neg_ne_self_of_mem hca).symm hne2.symm hvj
  else
    mkPath4 p ⟨c_a, 0, hca, le_rfl⟩ ⟨v', 0, hv', le_rfl⟩
      ⟨-c_a, -α, C.neg_mem c_a hca, by linarith⟩ ⟨c_cur, b, hccur, hb⟩
      hne1.symm hne2 (show -c_a ≠ c_cur by
        push Not at hvj; rw [← hvj]; exact hne2.symm)

private theorem mkPath4FromCramer_spec {C : OrientationSet} (p c_a v' c_cur : Plane)
    (α b : ℝ) (hca : c_a ∈ C.dirs) (hv' : v' ∈ C.dirs) (hccur : c_cur ∈ C.dirs)
    (hb : 0 ≤ b) (hne1 : v' ≠ c_a) (hne2 : v' ≠ -c_a) :
    let π := mkPath4FromCramer p c_a v' c_cur α b hca hv' hccur hb hne1 hne2
    π.start = p ∧ π.endpoint = p + α • c_a + b • v' ∧ π.length = 4 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = c_a ∧ (π.links.getLast hne').dir = c_cur := by
  unfold mkPath4FromCramer
  by_cases hα : 0 ≤ α
  · rw [dite_eq_left hα]
    obtain ⟨hs, he, hl, hne, hhd, hgl⟩ := mkPath4_spec p _ _ _ _ _ _ _
    refine ⟨hs, ?_, hl, hne, hhd, hgl⟩
    rw [he]; simp only [zero_smul, add_zero]
  · rw [dite_eq_right hα]
    by_cases hvj : v' ≠ c_cur
    · rw [dite_eq_left hvj]
      obtain ⟨hs, he, hl, hne, hhd, hgl⟩ := mkPath4_spec p _ _ _ _ _ _ _
      refine ⟨hs, ?_, hl, hne, hhd, hgl⟩
      rw [he]; simp only [zero_smul, add_zero, neg_smul, smul_neg, neg_neg]
    · rw [dite_eq_right hvj]
      push Not at hvj
      obtain ⟨hs, he, hl, hne, hhd, hgl⟩ := mkPath4_spec p _ _ _ _ _ _ _
      refine ⟨hs, ?_, hl, hne, hhd, hgl⟩
      rw [he]; simp only [zero_smul, add_zero, neg_smul, smul_neg, neg_neg, hvj]

/-- Construct a 4-link `COrientedPath` from `p` (starting in `c_a`) to any `q : Plane`
(ending in `c_cur`) using the Claim 5 decomposition. -/
public noncomputable def mkPath4OfClaim5 {C : OrientationSet} (p q c_a c_cur : Plane)
    (hca : c_a ∈ C.dirs) (hccur : c_cur ∈ C.dirs) : COrientedPath C :=
  let v := C.cwNext c_a
  let hv : v ∈ C.dirs := C.cwNext_mem c_a
  let hdet : det2 c_a v ≠ 0 := ne_of_lt (C.det2_cwNext_neg hca)
  let α := det2 (q - p) v / det2 c_a v
  let β := det2 c_a (q - p) / det2 c_a v
  let _ := Classical.propDecidable (0 ≤ β)
  let v' : Plane := if 0 ≤ β then v else -v
  let b : ℝ := if 0 ≤ β then β else -β
  let hv'_mem : v' ∈ C.dirs := by
    dsimp only [v']; split_ifs
    · exact hv
    · exact C.neg_mem v hv
  let hb_nn : 0 ≤ b := by dsimp only [b]; split_ifs <;> linarith
  let hv'_ne_ca : v' ≠ c_a := fun h ↦ by
    have h0 : det2 c_a v' = 0 := by rw [h, det2_self]
    dsimp only [v'] at h0; split_ifs at h0
    · exact hdet h0
    · rw [det2_neg_right, neg_eq_zero] at h0; exact hdet h0
  let hv'_ne_neg_ca : v' ≠ -c_a := fun h ↦ by
    have h0 : det2 c_a v' = 0 := by rw [h, det2_neg_right, det2_self, neg_zero]
    dsimp only [v'] at h0; split_ifs at h0
    · exact hdet h0
    · rw [det2_neg_right, neg_eq_zero] at h0; exact hdet h0
  mkPath4FromCramer p c_a v' c_cur α b hca hv'_mem hccur hb_nn hv'_ne_ca hv'_ne_neg_ca

/-- Specification of `mkPath4OfClaim5`. -/
public theorem mkPath4OfClaim5_spec {C : OrientationSet} (p q c_a c_cur : Plane)
    (hca : c_a ∈ C.dirs) (hccur : c_cur ∈ C.dirs) :
    let π := mkPath4OfClaim5 p q c_a c_cur hca hccur
    π.start = p ∧ π.endpoint = q ∧ π.length = 4 ∧
    ∃ hne' : π.links ≠ [],
      (π.links.head hne').dir = c_a ∧ (π.links.getLast hne').dir = c_cur := by
  unfold mkPath4OfClaim5
  dsimp only
  let v := C.cwNext c_a
  have hdet : det2 c_a v ≠ 0 := ne_of_lt (C.det2_cwNext_neg hca)
  let α := det2 (q - p) v / det2 c_a v
  let β := det2 c_a (q - p) / det2 c_a v
  obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
    mkPath4FromCramer_spec p c_a (if 0 ≤ β then v else -v) c_cur α (if 0 ≤ β then β else -β)
      hca _ hccur _ _ _
  have hqp : q = p + α • c_a + β • v := by
    have hcr := cramer_plane hdet (q - p)
    calc q = p + (q - p) := by abel
      _ = p + (α • c_a + β • v) := by rw [hcr]
      _ = p + α • c_a + β • v := by abel
  have hbv' : (if 0 ≤ β then β else -β) • (if 0 ≤ β then v else -v) = β • v := by
    split_ifs
    · rfl
    · simp
  refine ⟨hs, ?_, hl, hne, hhd, hgl⟩
  rw [he, hbv', ← hqp]

/-! ### `TimeM` scanning primitives for Algorithm 1 -/

/-- Scan a list of subintervals on `e` for `p_cur ∈ PT (iv.toSet e) c` (`O(|ivs|)` ticks). -/
public noncomputable def findPtInListM {C : OrientationSet} (e : OrientedSegment C)
    (c p_cur : Plane) : List (SubInterval e.len) → TimeM ℕ (Option (Plane × ℝ))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | iv :: rest =>
    let _ := Classical.propDecidable (p_cur ∈ PT (iv.toSet e) c)
    do
      let _ ← TimeM.tick 1
      if h : p_cur ∈ PT (iv.toSet e) c then
        let hex := mem_PT_iff.1 h
        let p' := Classical.choose hex
        let hp' := Classical.choose_spec hex
        let t := Classical.choose hp'.2
        pure (some (p', t))
      else
        findPtInListM e c p_cur rest

/-- Specification of `findPtInListM`. -/
public theorem findPtInListM_spec {C : OrientationSet} (e : OrientedSegment C) (c p_cur : Plane)
    (ivs : List (SubInterval e.len)) :
    (findPtInListM e c p_cur ivs).time ≤ ivs.length + 1 ∧
    (∀ p' t, (findPtInListM e c p_cur ivs).ret = some (p', t) →
      (∃ iv ∈ ivs, p' ∈ iv.toSet e) ∧ 0 ≤ t ∧ p_cur = p' + t • c) ∧
    ((findPtInListM e c p_cur ivs).ret = none →
      ∀ iv ∈ ivs, p_cur ∉ PT (iv.toSet e) c) := by
  induction ivs with
  | nil =>
    unfold findPtInListM
    simp [TimeM.time_tick]
  | cons iv rest ih =>
    unfold findPtInListM
    dsimp only
    by_cases h : p_cur ∈ PT (iv.toSet e) c
    · simp only [h, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      refine ⟨by omega, fun p' t heq ↦ ?_, fun h0 ↦ by simp at h0⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hsp := Classical.choose_spec (mem_PT_iff.1 h)
      have htsp := Classical.choose_spec hsp.2
      exact ⟨⟨iv, List.mem_cons_self, hsp.1⟩, htsp.1, htsp.2⟩
    · simp only [h, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      refine ⟨by omega, fun p' t heq ↦ ?_, fun hnone iv' hiv' ↦ ?_⟩
      · obtain ⟨⟨iv', hiv', hp'⟩, ht, hpeq⟩ := ih.2.1 p' t heq
        exact ⟨⟨iv', List.mem_cons_of_mem iv hiv', hp'⟩, ht, hpeq⟩
      · rcases List.mem_cons.1 hiv' with rfl | hmem
        · exact h
        · exact ih.2.2 hnone iv' hmem

/-- Scan a list of subintervals on `e` for `p_cur ∈ psi (iv.toSet e) c_a c_cur` (`O(|ivs|)`). -/
public noncomputable def findPsiInListM {C : OrientationSet} (e : OrientedSegment C)
    (c_a c_cur p_cur : Plane) : List (SubInterval e.len) → TimeM ℕ (Option (Plane × ℝ × ℝ))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | iv :: rest =>
    let _ := Classical.propDecidable (p_cur ∈ psi (iv.toSet e) c_a c_cur)
    do
      let _ ← TimeM.tick 1
      if h : p_cur ∈ psi (iv.toSet e) c_a c_cur then
        let hex := mem_psi_iff.1 h
        let p' := Classical.choose hex
        let hp' := Classical.choose_spec hex
        let t₁ := Classical.choose hp'.2
        let ht₁ := Classical.choose_spec hp'.2
        let t₂ := Classical.choose ht₁
        pure (some (p', t₁, t₂))
      else
        findPsiInListM e c_a c_cur p_cur rest

/-- Specification of `findPsiInListM`. -/
public theorem findPsiInListM_spec {C : OrientationSet} (e : OrientedSegment C)
    (c_a c_cur p_cur : Plane) (ivs : List (SubInterval e.len)) :
    (findPsiInListM e c_a c_cur p_cur ivs).time ≤ ivs.length + 1 ∧
    (∀ p' t₁ t₂, (findPsiInListM e c_a c_cur p_cur ivs).ret = some (p', t₁, t₂) →
      (∃ iv ∈ ivs, p' ∈ iv.toSet e) ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ p_cur = p' + t₁ • c_a + t₂ • c_cur) ∧
    ((findPsiInListM e c_a c_cur p_cur ivs).ret = none →
      ∀ iv ∈ ivs, p_cur ∉ psi (iv.toSet e) c_a c_cur) := by
  induction ivs with
  | nil =>
    unfold findPsiInListM
    simp [TimeM.time_tick]
  | cons iv rest ih =>
    unfold findPsiInListM
    dsimp only
    by_cases h : p_cur ∈ psi (iv.toSet e) c_a c_cur
    · simp only [h, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      refine ⟨by omega, fun p' t₁ t₂ heq ↦ ?_, fun h0 ↦ by simp at h0⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hsp := Classical.choose_spec (mem_psi_iff.1 h)
      have ht1sp := Classical.choose_spec hsp.2
      have ht2sp := Classical.choose_spec ht1sp
      exact ⟨⟨iv, List.mem_cons_self, hsp.1⟩, ht2sp.1, ht2sp.2.1, ht2sp.2.2⟩
    · simp only [h, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      refine ⟨by omega, fun p' t₁ t₂ heq ↦ ?_, fun hnone iv' hiv' ↦ ?_⟩
      · obtain ⟨⟨iv', hiv', hp'⟩, ht1, ht2, hpeq⟩ := ih.2.1 p' t₁ t₂ heq
        exact ⟨⟨iv', List.mem_cons_of_mem iv hiv', hp'⟩, ht1, ht2, hpeq⟩
      · rcases List.mem_cons.1 hiv' with rfl | hmem
        · exact h
        · exact ih.2.2 hnone iv' hmem

/-- Scan directions `c_a ∈ ds` (`c_a ≠ c_cur`) for `p_cur ∈ psi ((f c_a).unionSet e) c_a c_cur`. -/
public noncomputable def findPsiAcrossDirsM {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (c_cur p_cur : Plane) :
    List Plane → TimeM ℕ (Option (Plane × Plane × ℝ × ℝ))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | c_a :: rest =>
    let _ := Classical.propDecidable (c_a = c_cur)
    do
      let _ ← TimeM.tick 1
      if c_a = c_cur then
        findPsiAcrossDirsM e f c_cur p_cur rest
      else
        let res ← findPsiInListM e c_a c_cur p_cur (f c_a).list
        match res with
        | some (p', t₁, t₂) => pure (some (c_a, p', t₁, t₂))
        | none => findPsiAcrossDirsM e f c_cur p_cur rest

/-- Specification of `findPsiAcrossDirsM`. -/
public theorem findPsiAcrossDirsM_spec {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (c_cur p_cur : Plane) (M : ℕ) (ds : List Plane)
    (hcard : ∀ c ∈ ds, (f c).card ≤ M) :
    (findPsiAcrossDirsM e f c_cur p_cur ds).time ≤ ds.length * (M + 2) + 1 ∧
    (∀ c_a p' t₁ t₂, (findPsiAcrossDirsM e f c_cur p_cur ds).ret = some (c_a, p', t₁, t₂) →
      c_a ∈ ds ∧ c_a ≠ c_cur ∧ p' ∈ (f c_a).unionSet e ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧ p_cur = p' + t₁ • c_a + t₂ • c_cur) ∧
    ((findPsiAcrossDirsM e f c_cur p_cur ds).ret = none →
      ∀ c_a ∈ ds, c_a ≠ c_cur → p_cur ∉ psi ((f c_a).unionSet e) c_a c_cur) := by
  induction ds with
  | nil =>
    unfold findPsiAcrossDirsM
    simp [TimeM.time_tick]
  | cons c_a rest ih =>
    have ih' := ih (fun c hc ↦ hcard c (List.mem_cons_of_mem c_a hc))
    have hc_le : (f c_a).list.length ≤ M := hcard c_a List.mem_cons_self
    unfold findPsiAcrossDirsM
    by_cases hceq : c_a = c_cur
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      rw [ite_eq_left hceq]
      refine ⟨by nlinarith, fun c' p' t₁ t₂ heq ↦ ?_, fun hnone c' hc' hne' ↦ ?_⟩
      · obtain ⟨hmem, hne, hp', ht1, ht2, hpeq⟩ := ih'.2.1 c' p' t₁ t₂ heq
        exact ⟨List.mem_cons_of_mem c_a hmem, hne, hp', ht1, ht2, hpeq⟩
      · rcases List.mem_cons.1 hc' with rfl | hmem
        · exact absurd hceq hne'
        · exact ih'.2.2 hnone c' hmem hne'
    · have hsub := findPsiInListM_spec e c_a c_cur p_cur (f c_a).list
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      rw [ite_eq_right hceq]
      simp only [TimeM.time_bind, TimeM.ret_bind]
      cases hres : (findPsiInListM e c_a c_cur p_cur (f c_a).list).ret with
      | some val =>
        rcases val with ⟨p', t₁, t₂⟩
        simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
        refine ⟨by nlinarith, fun c' p'' t₁' t₂' heq ↦ ?_, fun h0 ↦ by simp at h0⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain ⟨⟨iv, hiv, hp'⟩, ht1, ht2, hpeq⟩ := hsub.2.1 p' t₁ t₂ hres
        exact ⟨List.mem_cons_self, hceq, (IntervalList.mem_unionSet_iff e (f c_a)).2 ⟨iv, hiv, hp'⟩,
          ht1, ht2, hpeq⟩
      | none =>
        refine ⟨by nlinarith, fun c' p'' t₁' t₂' heq ↦ ?_, fun hnone c' hc' hne' ↦ ?_⟩
        · obtain ⟨hmem, hne, hp', ht1, ht2, hpeq⟩ := ih'.2.1 c' p'' t₁' t₂' heq
          exact ⟨List.mem_cons_of_mem c_a hmem, hne, hp', ht1, ht2, hpeq⟩
        · rcases List.mem_cons.1 hc' with rfl | hmem
          · intro hpsi
            obtain ⟨p', hp', t₁, t₂, ht1, ht2, hpeq⟩ := mem_psi_iff.1 hpsi
            obtain ⟨iv, hiv, hp'_iv⟩ := (IntervalList.mem_unionSet_iff e (f c')).1 hp'
            exact hsub.2.2 hres iv hiv (mem_psi_iff.2 ⟨p', hp'_iv, t₁, t₂, ht1, ht2, hpeq⟩)
          · exact ih'.2.2 hnone c' hmem hne'

/-- Scan a list of subintervals on `e` for `p_cur ∈ deltaRegion C (iv.toSet e) c_d` (`O(|ivs|)`). -/
public noncomputable def findDeltaInListM {C : OrientationSet} (e : OrientedSegment C)
    (c_d p_cur : Plane) : List (SubInterval e.len) → TimeM ℕ (Option (Plane × Plane × ℝ × ℝ))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | iv :: rest =>
    let _ := Classical.propDecidable (p_cur ∈ psi (iv.toSet e) c_d (C.cwNext (-c_d)))
    let _ := Classical.propDecidable (p_cur ∈ psi (iv.toSet e) c_d (C.cwPrev (-c_d)))
    do
      let _ ← TimeM.tick 1
      if hL : p_cur ∈ psi (iv.toSet e) c_d (C.cwNext (-c_d)) then
        let hex := mem_psi_iff.1 hL
        let p' := Classical.choose hex
        let hp' := Classical.choose_spec hex
        let t₁ := Classical.choose hp'.2
        let ht₁ := Classical.choose_spec hp'.2
        let t₂ := Classical.choose ht₁
        pure (some (C.cwNext (-c_d), p', t₁, t₂))
      else if hR : p_cur ∈ psi (iv.toSet e) c_d (C.cwPrev (-c_d)) then
        let hex := mem_psi_iff.1 hR
        let p' := Classical.choose hex
        let hp' := Classical.choose_spec hex
        let t₁ := Classical.choose hp'.2
        let ht₁ := Classical.choose_spec hp'.2
        let t₂ := Classical.choose ht₁
        pure (some (C.cwPrev (-c_d), p', t₁, t₂))
      else
        findDeltaInListM e c_d p_cur rest

/-- Specification of `findDeltaInListM`. -/
public theorem findDeltaInListM_spec {C : OrientationSet} (e : OrientedSegment C)
    {c_d : Plane} (hcd : c_d ∈ C.dirs) (p_cur : Plane) (ivs : List (SubInterval e.len)) :
    (findDeltaInListM e c_d p_cur ivs).time ≤ ivs.length + 1 ∧
    (∀ c_m p' t₁ t₂, (findDeltaInListM e c_d p_cur ivs).ret = some (c_m, p', t₁, t₂) →
      c_m ∈ C.dirs ∧ c_m ≠ c_d ∧ (∃ iv ∈ ivs, p' ∈ iv.toSet e) ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧ p_cur = p' + t₁ • c_d + t₂ • c_m) ∧
    ((findDeltaInListM e c_d p_cur ivs).ret = none →
      ∀ iv ∈ ivs, p_cur ∉ deltaRegion C (iv.toSet e) c_d) := by
  induction ivs with
  | nil =>
    unfold findDeltaInListM
    simp [TimeM.time_tick]
  | cons iv rest ih =>
    unfold findDeltaInListM
    dsimp only
    by_cases hL : p_cur ∈ psi (iv.toSet e) c_d (C.cwNext (-c_d))
    · simp only [hL, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      refine ⟨by omega, fun c_m p' t₁ t₂ heq ↦ ?_, fun h0 ↦ by simp at h0⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hsp := Classical.choose_spec (mem_psi_iff.1 hL)
      have ht1sp := Classical.choose_spec hsp.2
      have ht2sp := Classical.choose_spec ht1sp
      have hne : C.cwNext (-c_d) ≠ c_d := fun he ↦ by
        have := det2_self_cwNext_neg_pos hcd; rw [he, det2_self] at this; linarith
      exact ⟨C.cwNext_mem _, hne, ⟨iv, List.mem_cons_self, hsp.1⟩, ht2sp.1, ht2sp.2.1, ht2sp.2.2⟩
    · by_cases hR : p_cur ∈ psi (iv.toSet e) c_d (C.cwPrev (-c_d))
      · simp only [hL, hR, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          add_zero, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        refine ⟨by omega, fun c_m p' t₁ t₂ heq ↦ ?_, fun h0 ↦ by simp at h0⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        have hsp := Classical.choose_spec (mem_psi_iff.1 hR)
        have ht1sp := Classical.choose_spec hsp.2
        have ht2sp := Classical.choose_spec ht1sp
        have hne : C.cwPrev (-c_d) ≠ c_d := fun he ↦ by
          have := det2_self_cwPrev_neg_neg hcd; rw [he, det2_self] at this; linarith
        exact ⟨C.cwPrev_mem _, hne, ⟨iv, List.mem_cons_self, hsp.1⟩, ht2sp.1, ht2sp.2.1, ht2sp.2.2⟩
      · simp only [hL, hR, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
          List.length_cons]
        refine ⟨by omega, fun c_m p' t₁ t₂ heq ↦ ?_, fun hnone iv' hiv' ↦ ?_⟩
        · obtain ⟨hcm, hne, ⟨iv', hiv', hp'⟩, ht1, ht2, hpeq⟩ := ih.2.1 c_m p' t₁ t₂ heq
          exact ⟨hcm, hne, ⟨iv', List.mem_cons_of_mem iv hiv', hp'⟩, ht1, ht2, hpeq⟩
        · rcases List.mem_cons.1 hiv' with rfl | hmem
          · intro hdel
            rcases (mem_deltaRegion_iff).1 hdel with h1 | h2
            · exact hL h1
            · exact hR h2
          · exact ih.2.2 hnone iv' hmem

/-- Scan directions `c_d ∈ ds` for `p_cur ∈ deltaRegion C ((f c_d).unionSet e) c_d`. -/
public noncomputable def findDeltaAcrossDirsM {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (p_cur : Plane) :
    List Plane → TimeM ℕ (Option (Plane × Plane × Plane × ℝ × ℝ))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | c_d :: rest => do
    let _ ← TimeM.tick 1
    let res ← findDeltaInListM e c_d p_cur (f c_d).list
    match res with
    | some (c_m, p', t₁, t₂) => pure (some (c_d, c_m, p', t₁, t₂))
    | none => findDeltaAcrossDirsM e f p_cur rest

/-- Specification of `findDeltaAcrossDirsM`. -/
public theorem findDeltaAcrossDirsM_spec {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (p_cur : Plane) (M : ℕ) (ds : List Plane)
    (hds : ∀ c ∈ ds, c ∈ C.dirs) (hcard : ∀ c ∈ ds, (f c).card ≤ M) :
    (findDeltaAcrossDirsM e f p_cur ds).time ≤ ds.length * (M + 2) + 1 ∧
    (∀ c_d c_m p' t₁ t₂,
      (findDeltaAcrossDirsM e f p_cur ds).ret = some (c_d, c_m, p', t₁, t₂) →
      c_d ∈ ds ∧ c_m ∈ C.dirs ∧ c_m ≠ c_d ∧ p' ∈ (f c_d).unionSet e ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧ p_cur = p' + t₁ • c_d + t₂ • c_m) ∧
    ((findDeltaAcrossDirsM e f p_cur ds).ret = none →
      ∀ c_d ∈ ds, p_cur ∉ deltaRegion C ((f c_d).unionSet e) c_d) := by
  induction ds with
  | nil =>
    unfold findDeltaAcrossDirsM
    simp [TimeM.time_tick]
  | cons c_d rest ih =>
    have ih' := ih (fun c hc ↦ hds c (List.mem_cons_of_mem c_d hc))
      (fun c hc ↦ hcard c (List.mem_cons_of_mem c_d hc))
    have hcd : c_d ∈ C.dirs := hds c_d List.mem_cons_self
    have hc_le : (f c_d).list.length ≤ M := hcard c_d List.mem_cons_self
    have hsub := findDeltaInListM_spec e hcd p_cur (f c_d).list
    unfold findDeltaAcrossDirsM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    cases hres : (findDeltaInListM e c_d p_cur (f c_d).list).ret with
    | some val =>
      rcases val with ⟨c_m, p', t₁, t₂⟩
      simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨by nlinarith, fun c_d' c_m' p'' t₁' t₂' heq ↦ ?_, fun h0 ↦ by simp at h0⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      obtain ⟨hcm, hne, ⟨iv, hiv, hp'⟩, ht1, ht2, hpeq⟩ := hsub.2.1 c_m p' t₁ t₂ hres
      exact ⟨List.mem_cons_self, hcm, hne,
        (IntervalList.mem_unionSet_iff e (f c_d)).2 ⟨iv, hiv, hp'⟩, ht1, ht2, hpeq⟩
    | none =>
      refine ⟨by nlinarith, fun c_d' c_m' p'' t₁' t₂' heq ↦ ?_, fun hnone c_d' hc_d' ↦ ?_⟩
      · obtain ⟨hmem, hcm, hne, hp', ht1, ht2, hpeq⟩ := ih'.2.1 c_d' c_m' p'' t₁' t₂' heq
        exact ⟨List.mem_cons_of_mem c_d hmem, hcm, hne, hp', ht1, ht2, hpeq⟩
      · rcases List.mem_cons.1 hc_d' with rfl | hmem
        · intro hdel
          rcases (mem_deltaRegion_iff).1 hdel with hL | hR
          · obtain ⟨p', hp', t₁, t₂, ht1, ht2, hpeq⟩ := mem_psi_iff.1 hL
            obtain ⟨iv, hiv, hp'_iv⟩ := (IntervalList.mem_unionSet_iff e (f c_d')).1 hp'
            exact hsub.2.2 hres iv hiv ((mem_deltaRegion_iff).2
              (Or.inl (mem_psi_iff.2 ⟨p', hp'_iv, t₁, t₂, ht1, ht2, hpeq⟩)))
          · obtain ⟨p', hp', t₁, t₂, ht1, ht2, hpeq⟩ := mem_psi_iff.1 hR
            obtain ⟨iv, hiv, hp'_iv⟩ := (IntervalList.mem_unionSet_iff e (f c_d')).1 hp'
            exact hsub.2.2 hres iv hiv ((mem_deltaRegion_iff).2
              (Or.inr (mem_psi_iff.2 ⟨p', hp'_iv, t₁, t₂, ht1, ht2, hpeq⟩)))
        · exact ih'.2.2 hnone c_d' hmem

/-- Scan directions `c_a ∈ ds` for a nonempty `(f c_a)` with `¬ IsAdjDir C c_a c_cur`. -/
public noncomputable def findNonAdjNonemptyDirM {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (c_cur : Plane) :
    List Plane → TimeM ℕ (Option (Plane × Plane))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | c_a :: rest =>
    let _ := Classical.propDecidable (IsAdjDir C c_a c_cur)
    do
      let _ ← TimeM.tick 1
      match (f c_a).list with
      | iv :: _ =>
        if ¬ IsAdjDir C c_a c_cur then
          pure (some (c_a, e.point iv.lo))
        else
          findNonAdjNonemptyDirM e f c_cur rest
      | [] => findNonAdjNonemptyDirM e f c_cur rest

/-- Specification of `findNonAdjNonemptyDirM`. -/
public theorem findNonAdjNonemptyDirM_spec {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (c_cur : Plane) (ds : List Plane) :
    (findNonAdjNonemptyDirM e f c_cur ds).time ≤ ds.length + 1 ∧
    (∀ c_a p', (findNonAdjNonemptyDirM e f c_cur ds).ret = some (c_a, p') →
      c_a ∈ ds ∧ ¬ IsAdjDir C c_a c_cur ∧ p' ∈ (f c_a).unionSet e) ∧
    ((findNonAdjNonemptyDirM e f c_cur ds).ret = none →
      ∀ c_a ∈ ds, (f c_a).list ≠ [] → IsAdjDir C c_a c_cur) := by
  induction ds with
  | nil =>
    unfold findNonAdjNonemptyDirM
    simp [TimeM.time_tick]
  | cons c_a rest ih =>
    unfold findNonAdjNonemptyDirM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    cases hls : (f c_a).list with
    | nil =>
      dsimp only
      refine ⟨by omega, fun c' p' heq ↦ ?_, fun hnone c' hc' hne' ↦ ?_⟩
      · obtain ⟨hmem, hna, hp'⟩ := ih.2.1 c' p' heq
        exact ⟨List.mem_cons_of_mem c_a hmem, hna, hp'⟩
      · rcases List.mem_cons.1 hc' with rfl | hmem
        · exact absurd hls hne'
        · exact ih.2.2 hnone c' hmem hne'
    | cons iv tl =>
      dsimp only
      by_cases hadj : IsAdjDir C c_a c_cur
      · simp only [hadj, not_true_eq_false, ↓reduceIte]
        refine ⟨by omega, fun c' p' heq ↦ ?_, fun hnone c' hc' hne' ↦ ?_⟩
        · obtain ⟨hmem, hna, hp'⟩ := ih.2.1 c' p' heq
          exact ⟨List.mem_cons_of_mem c_a hmem, hna, hp'⟩
        · rcases List.mem_cons.1 hc' with rfl | hmem
          · exact hadj
          · exact ih.2.2 hnone c' hmem hne'
      · simp only [hadj, not_false_eq_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
        refine ⟨by omega, fun c' p' heq ↦ ?_, fun h0 ↦ by simp at h0⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨List.mem_cons_self, hadj,
          (IntervalList.mem_unionSet_iff e (f c_a)).2
            ⟨iv, by rw [hls]; exact List.mem_cons_self, iv.point_lo_mem_toSet e⟩⟩

/-- Scan directions `c_a ∈ ds` for any nonempty `(f c_a)`. -/
public noncomputable def findNonemptyDirM {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) : List Plane → TimeM ℕ (Option (Plane × Plane))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | c_a :: rest => do
    let _ ← TimeM.tick 1
    match (f c_a).list with
    | iv :: _ => pure (some (c_a, e.point iv.lo))
    | [] => findNonemptyDirM e f rest

/-- Specification of `findNonemptyDirM`. -/
public theorem findNonemptyDirM_spec {C : OrientationSet} (e : OrientedSegment C)
    (f : Plane → IntervalList e.len) (ds : List Plane) :
    (findNonemptyDirM e f ds).time ≤ ds.length + 1 ∧
    (∀ c_a p', (findNonemptyDirM e f ds).ret = some (c_a, p') →
      c_a ∈ ds ∧ p' ∈ (f c_a).unionSet e) ∧
    ((findNonemptyDirM e f ds).ret = none → ∀ c_a ∈ ds, (f c_a).list = []) := by
  induction ds with
  | nil =>
    unfold findNonemptyDirM
    simp [TimeM.time_tick]
  | cons c_a rest ih =>
    unfold findNonemptyDirM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    cases hls : (f c_a).list with
    | nil =>
      dsimp only
      refine ⟨by omega, fun c' p' heq ↦ ?_, fun hnone c' hc' ↦ ?_⟩
      · obtain ⟨hmem, hp'⟩ := ih.2.1 c' p' heq
        exact ⟨List.mem_cons_of_mem c_a hmem, hp'⟩
      · rcases List.mem_cons.1 hc' with rfl | hmem
        · exact hls
        · exact ih.2.2 hnone c' hmem
    | cons iv tl =>
      dsimp only
      simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨by omega, fun c' p' heq ↦ ?_, fun h0 ↦ by simp at h0⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨List.mem_cons_self,
        (IntervalList.mem_unionSet_iff e (f c_a)).2
          ⟨iv, by rw [hls]; exact List.mem_cons_self, iv.point_lo_mem_toSet e⟩⟩

end Papers.arxiv_2302_06776
