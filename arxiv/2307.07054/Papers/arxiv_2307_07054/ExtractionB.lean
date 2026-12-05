module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.CompressedTours

/-!
# Extraction Theorem B: External Segment Decomposition of Tours in a Path-Ordering Class

This module proves **Extraction Theorem B** (`extractExternalSegmentSystem`) from Section 1.2
(lines 192–207) of Cook, Helsgaun, Hougardy, and Schroeder (`arXiv:2307.07054v1`): every tour
`T ∈ P.orderingClass ord` for a non-empty path system `P : PathSystem G m` ($m \ge 1$) decomposes
into the oriented paths of `P` in order `ord` alternating with an external segment system
`extSeg : ExternalSegmentSystem P ord G` whose edge set is `T.edgeSet \ P.edgeSet`.

All results in this module are proved under standard Lean axioms.

## Source correspondence

* Section 1.2 (`\label{section_nowhere}`, lines 192–207): traversal of a tour
  $T \in {\cal C}(\sigma, \mathbf{b})$ along the ordered path system
  $[\vv{p}_1, \overline{p}_{\sigma(2)}, \ldots, \overline{p}_{\sigma(m)}]$ and decomposition into
  internal paths and external connecting segments.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

section ExtractionB

variable {V : Type*}

private lemma walk_support_eq_cons_tail {H : SimpleGraph V} {u v : V} (w : H.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

private lemma walk_support_dropLast_concat_last {H : SimpleGraph V} {u v : V} (w : H.Walk u v) :
    w.support.dropLast ++ [v] = w.support :=
  (congrArg (w.support.dropLast ++ [·]) w.getLast_support.symm).trans
    (List.dropLast_append_getLast w.support_ne_nil)

private lemma walk_snd_copy {H : SimpleGraph V} {u v u' v' : V}
    (w : H.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).snd = w.snd := by
  subst hu hv; rfl

private lemma walk_isCycle_copy {H : SimpleGraph V} {u u' : V}
    (w : H.Walk u u) (hu : u = u') : (w.copy hu hu).IsCycle ↔ w.IsCycle := by
  subst hu; rfl

private lemma walk_length_pos_of_ne {H : SimpleGraph V} {u v : V} (w : H.Walk u v) (h : u ≠ v) :
    0 < w.length := by
  cases w
  · exact (h rfl).elim
  · simp

private lemma exists_cons_of_ne_nil {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v), ¬w.Nil →
      ∃ (x : V) (h : H.Adj u x) (w' : H.Walk x v), w = Walk.cons h w'
  | _, _, Walk.nil, h => (h Walk.Nil.nil).elim
  | _, _, Walk.cons h w', _ => ⟨_, h, w', rfl⟩

private lemma walk_support_append_dropLast_right {H : SimpleGraph V} {a u b : V}
    (w₁ : H.Walk a u) (w₂ : H.Walk u b) :
    (w₁.append w₂).support = w₁.support.dropLast ++ w₂.support := by
  rw [Walk.support_append]
  conv_lhs =>
    rw [← walk_support_dropLast_concat_last w₁, List.append_assoc, List.singleton_append,
      ← walk_support_eq_cons_tail w₂]

private lemma exists_append_of_isPath_edges_subset {H : SimpleGraph V} :
    ∀ {a b c : V} (q : H.Walk a b) (p : H.Walk a c),
      q.IsPath → p.IsPath → (∀ e ∈ p.edges, e ∈ q.edges) →
      ∃ r : H.Walk c b, q = p.append r
  | _, _, _, q, Walk.nil, _, _, _ => ⟨q, rfl⟩
  | a, _, _, Walk.nil, @Walk.cons _ _ _ y _ _ _, _, _, hsub => by
    have := hsub s(a, y) (by simp); simp at this
  | a, _, _, @Walk.cons _ _ _ z _ h_az q', @Walk.cons _ _ _ y _ h_ay p', hq, hp, hsub => by
    rw [Walk.cons_isPath_iff] at hq hp
    have hyz : y = z := by
      rcases List.mem_cons.mp (hsub s(a, y) (by simp)) with hEq | hmem
      · rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (h_az.ne h).elim
      · exact (hq.2 (q'.fst_mem_support_of_mem_edges hmem)).elim
    subst hyz
    have hsub' : ∀ e ∈ p'.edges, e ∈ q'.edges := fun e he ↦
      (List.mem_cons.mp (hsub e (List.mem_cons_of_mem _ he))).resolve_left fun hEq ↦
        hp.2 (by rw [hEq] at he; exact p'.fst_mem_support_of_mem_edges he)
    obtain ⟨r, rfl⟩ := exists_append_of_isPath_edges_subset q' p' hq.1 hp.1 hsub'
    exact ⟨r, rfl⟩

private lemma walk_edges_subset_of_notMem_left {H : SimpleGraph V} {u a b : V}
    (w₁ : H.Walk a u) (w₂ : H.Walk u b)
    (h_inter : ∀ z, z ∈ w₁.support → z ∈ w₂.support → z = u) :
    ∀ {z v : V} (q : H.Walk z v),
      z ∉ w₁.support → u ∉ q.support →
      (∀ e ∈ q.edges, e ∈ w₁.edges ∨ e ∈ w₂.edges) → ∀ e ∈ q.edges, e ∈ w₂.edges
  | _, _, Walk.nil, _, _, _, _, he => by simp at he
  | z, _, @Walk.cons _ _ _ z' _ _ q', hz, hu, hq, e, he => by
    have hzz' : s(z, z') ∈ w₂.edges :=
      (hq s(z, z') (by simp)).resolve_left fun h1 ↦ hz (w₁.fst_mem_support_of_mem_edges h1)
    have hz'_not1 : z' ∉ w₁.support := fun hz'1 ↦
      hu ((h_inter z' hz'1 (w₂.snd_mem_support_of_mem_edges hzz')) ▸
        List.mem_cons_of_mem z q'.start_mem_support)
    exact (List.mem_cons.mp he).elim (fun h ↦ h ▸ hzz') fun he' ↦
      walk_edges_subset_of_notMem_left w₁ w₂ h_inter q' hz'_not1
        (fun huq ↦ hu (List.mem_cons_of_mem z huq))
        (fun e' he'' ↦ hq e' (List.mem_cons_of_mem _ he'')) e he'

private lemma exists_append_right_of_first_edge {H : SimpleGraph V} {a u b y v : V}
    (w₁ : H.Walk a u) (w₂ : H.Walk u b) (hw₂ : w₂.IsPath)
    (h_inter : ∀ z, z ∈ w₁.support → z ∈ w₂.support → z = u)
    (h_uy : H.Adj u y) (p' : H.Walk y v) (hp : (Walk.cons h_uy p').IsPath)
    (h_edges : ∀ e ∈ (Walk.cons h_uy p').edges, e ∈ w₁.edges ∨ e ∈ w₂.edges)
    (he2 : s(u, y) ∈ w₂.edges) :
    ∃ r : H.Walk v b, w₂ = (Walk.cons h_uy p').append r := by
  have hy_not1 : y ∉ w₁.support := fun hy1 ↦
    h_uy.ne (h_inter y hy1 (w₂.snd_mem_support_of_mem_edges he2)).symm
  have hp'_edges := walk_edges_subset_of_notMem_left w₁ w₂ h_inter p' hy_not1
    ((Walk.cons_isPath_iff h_uy p').mp hp).2 (fun e he ↦ h_edges e (List.mem_cons_of_mem _ he))
  exact exists_append_of_isPath_edges_subset w₂ (Walk.cons h_uy p') hw₂ hp fun e he ↦
    (List.mem_cons.mp he).elim (fun h ↦ h ▸ he2) (hp'_edges e)

private lemma isPath_subwalk_cases_of_edges_subset {H : SimpleGraph V}
    {a b u v : V} (w : H.Walk a b) (hw : w.IsPath)
    (p : H.Walk u v) (hp : p.IsPath) (huv : u ≠ v) (hsub : ∀ e ∈ p.edges, e ∈ w.edges) :
    (∃ (w₁ : H.Walk a u) (w₂ : H.Walk v b), w = w₁.append (p.append w₂)) ∨
    (∃ (w₁ : H.Walk a v) (w₂ : H.Walk u b), w = w₁.append (p.reverse.append w₂)) := by
  classical
  rcases p with _ | @⟨_, y, _, h_uy, p'⟩
  · exact (huv rfl).elim
  have hu : u ∈ w.support := w.fst_mem_support_of_mem_edges (hsub s(u, y) (by simp))
  let w₁ := w.takeUntil u hu; let w₂ := w.dropUntil u hu
  have hw_eq : w = w₁.append w₂ := (w.take_spec hu).symm
  have hnodup : (w₁.support ++ w₂.support.tail).Nodup :=
    (hw_eq ▸ Walk.support_append w₁ w₂) ▸ hw.support_nodup
  have h_inter : ∀ z, z ∈ w₁.support → z ∈ w₂.support → z = u := fun z hz₁ hz₂ ↦
    (List.mem_cons.mp (walk_support_eq_cons_tail w₂ ▸ hz₂)).elim id fun hz₂' ↦
      ((List.nodup_append.mp hnodup).2.2 z hz₁ z hz₂' rfl).elim
  have h_edges : ∀ e ∈ (Walk.cons h_uy p').edges, e ∈ w₁.edges ∨ e ∈ w₂.edges := fun e he ↦
    List.mem_append.mp (Walk.edges_append w₁ w₂ ▸ hw_eq ▸ hsub e he)
  rcases h_edges s(u, y) (by simp) with he1 | he2
  · right
    have h_inter_rev : ∀ z, z ∈ w₂.reverse.support → z ∈ w₁.reverse.support → z = u :=
      fun z hz2 hz1 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz2 hz1; exact h_inter z hz1 hz2
    obtain ⟨r', hr'⟩ := exists_append_right_of_first_edge w₂.reverse w₁.reverse
      (hw.takeUntil hu).reverse h_inter_rev h_uy p' hp
      (fun e he ↦ by simpa only [Walk.edges_reverse, List.mem_reverse] using (h_edges e he).symm)
      (by rw [Walk.edges_reverse, List.mem_reverse]; exact he1)
    refine ⟨r'.reverse, w₂, ?_⟩
    have hw₁_eq : w₁ = r'.reverse.append (Walk.cons h_uy p').reverse := by
      simpa [Walk.reverse_append, Walk.append_assoc] using congrArg Walk.reverse hr'
    rw [hw_eq, hw₁_eq, Walk.append_assoc]
  · left
    obtain ⟨r, hr⟩ := exists_append_right_of_first_edge w₁ w₂ (hw.dropUntil hu)
      h_inter h_uy p' hp h_edges he2
    exact ⟨w₁, r, by rw [hw_eq, hr]⟩

private lemma subwalk_support_decomp {H : SimpleGraph V} {a b x y : V}
    {w : H.Walk a b} {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) :
    w.support = w₁.support.dropLast ++ (q.support ++ w₃.support.tail) := by
  subst hw_eq; rw [walk_support_append_dropLast_right, Walk.support_append]

private lemma subwalk_isPath {H : SimpleGraph V} {a b x y : V}
    {w : H.Walk a b} (hw : w.IsPath) {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) : q.IsPath :=
  Walk.IsPath.mk' (List.nodup_append.mp (List.nodup_append.mp
    (subwalk_support_decomp hw_eq ▸ hw.support_nodup)).2.1).1

private lemma subwalk_idxOf_eq [DecidableEq V] {H : SimpleGraph V} {a b x y : V}
    {w : H.Walk a b} (hw : w.IsPath) {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) {z : V} (hz : z ∈ q.support) :
    w.support.idxOf z = w₁.support.dropLast.length + q.support.idxOf z := by
  have hdecomp := subwalk_support_decomp hw_eq
  have hz_not1 : z ∉ w₁.support.dropLast := fun hz1 ↦
    (List.nodup_append.mp (hdecomp ▸ hw.support_nodup)).2.2 z hz1 z (List.mem_append_left _ hz) rfl
  rw [hdecomp, List.idxOf_append_of_notMem hz_not1, List.idxOf_append_of_mem hz]

private lemma path_idxOf_start {H : SimpleGraph V} [DecidableEq V] {x y : V} (q : H.Walk x y) :
    q.support.idxOf x = 0 := by cases q <;> simp

private lemma path_idxOf_end {H : SimpleGraph V} [DecidableEq V] {x y : V}
    (q : H.Walk x y) (hq : q.IsPath) : q.support.idxOf y = q.length := by
  have hnot_drop : q.support.getLast q.support_ne_nil ∉ q.support.dropLast := fun hmem ↦ by
    have hnd := hq.support_nodup
    rw [← walk_support_dropLast_concat_last q, List.nodup_append] at hnd
    exact hnd.2.2 _ hmem _ (List.mem_singleton_self y) q.getLast_support
  have hidx := List.idxOf_getLast q.support_ne_nil hnot_drop
  rw [q.getLast_support, Walk.length_support] at hidx; lia

private lemma subwalk_idxOf_endpoints [DecidableEq V] {H : SimpleGraph V} {a b x y : V}
    {w : H.Walk a b} (hw : w.IsPath) {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) :
    w.support.idxOf x = w₁.support.dropLast.length ∧
    w.support.idxOf y = w.support.idxOf x + q.length := by
  have hx := subwalk_idxOf_eq hw hw_eq q.start_mem_support
  have hy := subwalk_idxOf_eq hw hw_eq q.end_mem_support
  rw [path_idxOf_start] at hx; rw [path_idxOf_end q (subwalk_isPath hw hw_eq)] at hy
  exact ⟨by lia, by lia⟩

private lemma mem_subwalk_support_iff_idxOf [DecidableEq V] {H : SimpleGraph V} {a b x y : V}
    {w : H.Walk a b} (hw : w.IsPath) {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) {z : V} (hz : z ∈ w.support) :
    z ∈ q.support ↔
      w.support.idxOf x ≤ w.support.idxOf z ∧ w.support.idxOf z ≤ w.support.idxOf y := by
  have hdecomp := subwalk_support_decomp hw_eq
  have hnodup : (w₁.support.dropLast ++ (q.support ++ w₃.support.tail)).Nodup :=
    hdecomp ▸ hw.support_nodup
  obtain ⟨hx_idx, hy_idx⟩ := subwalk_idxOf_endpoints hw hw_eq
  refine ⟨fun hzq ↦ ?_, fun ⟨hle1, hle2⟩ ↦ ?_⟩
  · have := subwalk_idxOf_eq hw hw_eq hzq
    have : q.support.idxOf z < q.length + 1 := by
      simpa [Walk.length_support] using List.idxOf_lt_length_of_mem hzq
    lia
  · rcases List.mem_append.mp (hdecomp ▸ hz) with hz1 | hz23
    · have : w.support.idxOf z = w₁.support.dropLast.idxOf z := by
        rw [hdecomp, List.idxOf_append_of_mem hz1]
      have := List.idxOf_lt_length_of_mem hz1; lia
    · refine (List.mem_append.mp hz23).resolve_right fun hz3 ↦ ?_
      have hz_not1 : z ∉ w₁.support.dropLast := fun h1 ↦
        (List.nodup_append.mp hnodup).2.2 z h1 z hz23 rfl
      have hz_notq : z ∉ q.support := fun hq' ↦
        (List.nodup_append.mp (List.nodup_append.mp hnodup).2.1).2.2 z hq' z hz3 rfl
      have hidx3 : w.support.idxOf z =
          w₁.support.dropLast.length + (q.support.length + w₃.support.tail.idxOf z) := by
        rw [hdecomp, List.idxOf_append_of_notMem hz_not1, List.idxOf_append_of_notMem hz_notq]
      rw [Walk.length_support] at hidx3; lia

private lemma mem_subwalk_interior_iff_idxOf [DecidableEq V] {H : SimpleGraph V} {a b x y : V}
    {w : H.Walk a b} (hw : w.IsPath) {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) {z : V} (hz : z ∈ w.support) :
    z ∈ q.support.tail.dropLast ↔
      w.support.idxOf x < w.support.idxOf z ∧ w.support.idxOf z < w.support.idxOf y := by
  have hq : q.IsPath := subwalk_isPath hw hw_eq
  by_cases hxy : x = y
  · subst hxy; cases Walk.isPath_iff_nil.mp hq
    exact ⟨fun h ↦ by simp at h, fun ⟨h1, h2⟩ ↦ by lia⟩
  · have hq_decomp : q.support = x :: (q.support.tail.dropLast ++ [y]) := by
      rcases q with _ | @⟨_, _, _, _, q'⟩
      · exact (hxy rfl).elim
      · simp [Walk.support_cons]
    refine ⟨fun hz_int ↦ ?_, fun ⟨hlt1, hlt2⟩ ↦ ?_⟩
    · have hnd := hq.support_nodup
      rw [hq_decomp, List.nodup_cons, List.nodup_append] at hnd
      have hzx : z ≠ x := fun hEq ↦ by subst hEq; exact hnd.1 (List.mem_append_left _ hz_int)
      have hzy : z ≠ y := fun hEq ↦ by
        subst hEq; exact hnd.2.2.2 z hz_int z (List.mem_singleton_self z) rfl
      have := (mem_subwalk_support_iff_idxOf hw hw_eq hz).mp (by rw [hq_decomp]; simp [hz_int])
      have : w.support.idxOf z ≠ w.support.idxOf x := fun h ↦ hzx ((List.idxOf_inj hz).mp h)
      have : w.support.idxOf z ≠ w.support.idxOf y := fun h ↦ hzy ((List.idxOf_inj hz).mp h)
      lia
    · have hzq := (mem_subwalk_support_iff_idxOf hw hw_eq hz).mpr ⟨le_of_lt hlt1, le_of_lt hlt2⟩
      rw [hq_decomp, List.mem_cons, List.mem_append, List.mem_singleton] at hzq
      rcases hzq with rfl | hz_int | rfl
      · lia
      · exact hz_int
      · lia

private lemma mem_subwalk_edges_of_idxOf_bounds [DecidableEq V] {H : SimpleGraph V}
    {a b x y u v : V}
    {w : H.Walk a b} (hw : w.IsPath) {w₁ : H.Walk a x} {q : H.Walk x y} {w₃ : H.Walk y b}
    (hw_eq : w = w₁.append (q.append w₃)) (he : s(u, v) ∈ w.edges)
    (hu_lo : w.support.idxOf x ≤ w.support.idxOf u) (hu_hi : w.support.idxOf u ≤ w.support.idxOf y)
    (hv_lo : w.support.idxOf x ≤ w.support.idxOf v) (hv_hi : w.support.idxOf v ≤
      w.support.idxOf y) :
    s(u, v) ∈ q.edges := by
  have huv : u ≠ v := (w.adj_of_mem_edges he).ne
  have hu_w := w.fst_mem_support_of_mem_edges he; have hv_w := w.snd_mem_support_of_mem_edges he
  have hw_left : w = Walk.nil.append (w₁.append (q.append w₃)) := hw_eq
  have hw_right : w = (w₁.append q).append (w₃.append Walk.nil) := by
    rw [hw_eq, Walk.append_nil, Walk.append_assoc]
  have hedges : w.edges = w₁.edges ++ (q.edges ++ w₃.edges) := by
    conv_lhs => rw [hw_eq]
    rw [Walk.edges_append, Walk.edges_append]
  rcases List.mem_append.mp (hedges ▸ he) with he1 | he23
  · have := (mem_subwalk_support_iff_idxOf hw hw_left hu_w).mp (w₁.fst_mem_support_of_mem_edges he1)
    have := (mem_subwalk_support_iff_idxOf hw hw_left hv_w).mp (w₁.snd_mem_support_of_mem_edges he1)
    exact (huv ((List.idxOf_inj hu_w).mp (by lia))).elim
  · refine (List.mem_append.mp he23).resolve_right fun he3 ↦ ?_
    have := (mem_subwalk_support_iff_idxOf hw hw_right hu_w).mp
      (w₃.fst_mem_support_of_mem_edges he3)
    have := (mem_subwalk_support_iff_idxOf hw hw_right hv_w).mp
      (w₃.snd_mem_support_of_mem_edges he3)
    exact huv ((List.idxOf_inj hu_w).mp (by lia))

private lemma takeUntil_dropUntil_idxOf [DecidableEq V] {H : SimpleGraph V} {a b x : V}
    (w : H.Walk a b) (hw : w.IsPath) (hx : x ∈ w.support) :
    w.support = (w.takeUntil x hx).support.dropLast ++ (w.dropUntil x hx).support ∧
    w.support.idxOf x = (w.takeUntil x hx).support.dropLast.length ∧
    ∀ z ∈ w.support, w.support.idxOf x ≤ w.support.idxOf z → z ∈ (w.dropUntil x hx).support := by
  have hdecomp : w.support = (w.takeUntil x hx).support.dropLast ++ (w.dropUntil x hx).support := by
    conv_lhs => rw [← w.take_spec hx]
    exact walk_support_append_dropLast_right (w.takeUntil x hx) (w.dropUntil x hx)
  have hx_idx : w.support.idxOf x = (w.takeUntil x hx).support.dropLast.length := by
    have hx_not1 : x ∉ (w.takeUntil x hx).support.dropLast := fun h1 ↦
      (List.nodup_append.mp (hdecomp ▸ hw.support_nodup)).2.2 x h1 x
        (w.dropUntil x hx).start_mem_support rfl
    rw [hdecomp, List.idxOf_append_of_notMem hx_not1, path_idxOf_start, Nat.add_zero]
  refine ⟨hdecomp, hx_idx,
    fun z hz hle ↦ (List.mem_append.mp (hdecomp ▸ hz)).resolve_left fun h1 ↦ ?_⟩
  have : w.support.idxOf z = (w.takeUntil x hx).support.dropLast.idxOf z := by
    rw [hdecomp, List.idxOf_append_of_mem h1]
  have := List.idxOf_lt_length_of_mem h1; lia

private lemma path_edge_idxOf_succ [DecidableEq V] {H : SimpleGraph V} {a b u v : V}
    (w : H.Walk a b) (hw : w.IsPath) (he : s(u, v) ∈ w.edges)
    (hlt : w.support.idxOf u < w.support.idxOf v) :
    w.support.idxOf v = w.support.idxOf u + 1 := by
  have hu : u ∈ w.support := w.fst_mem_support_of_mem_edges he
  obtain ⟨hdecomp, hu_idx, _⟩ := takeUntil_dropUntil_idxOf w hw hu
  let w₁ := w.takeUntil u hu; let w₂ := w.dropUntil u hu
  have hv_not1 : v ∉ w₁.support.dropLast := fun hv1 ↦ by
    have : w.support.idxOf v = w₁.support.dropLast.idxOf v := by
      rw [hdecomp, List.idxOf_append_of_mem hv1]
    have := List.idxOf_lt_length_of_mem hv1; lia
  have he2 : s(u, v) ∈ w₂.edges := by
    have he' : s(u, v) ∈ w₁.edges ++ w₂.edges := by
      rw [← Walk.edges_append, w.take_spec hu]; exact he
    exact (List.mem_append.mp he').resolve_left fun he1 ↦ by
      have hv1 := w₁.snd_mem_support_of_mem_edges he1
      rw [← walk_support_dropLast_concat_last w₁, List.mem_append, List.mem_singleton] at hv1
      exact hv1.elim hv_not1 fun hEq ↦ by subst hEq; lia
  have hw₂_nnil : ¬w₂.Nil := fun hnil ↦ by
    have := Walk.length_eq_zero_iff.mpr hnil
    have := List.length_pos_of_mem he2; rw [Walk.length_edges] at this; lia
  obtain ⟨x, h_ux, w₂', hw₂_eq⟩ := exists_cons_of_ne_nil w₂ hw₂_nnil
  have hw₂ := (Walk.cons_isPath_iff h_ux w₂').mp (hw₂_eq ▸ hw.dropUntil hu)
  rcases List.mem_cons.mp (hw₂_eq ▸ he2) with hEq | he2'
  · have hvx : v = x := by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (h_ux.ne h).elim
    subst hvx
    rw [hu_idx, hdecomp]
    change List.idxOf v (w₁.support.dropLast ++ w₂.support) = w₁.support.dropLast.length + 1
    rw [hw₂_eq, List.idxOf_append_of_notMem hv_not1, Walk.support_cons,
      List.idxOf_cons_ne _ h_ux.ne, path_idxOf_start]
  · exact (hw₂.2 (w₂'.fst_mem_support_of_mem_edges he2')).elim

private lemma exists_subwalk_between_idxOf [DecidableEq V] {H : SimpleGraph V} {a b x y : V}
    (w : H.Walk a b) (hw : w.IsPath) (hx : x ∈ w.support) (hy : y ∈ w.support)
    (hle : w.support.idxOf x ≤ w.support.idxOf y) :
    ∃ (w₁ : H.Walk a x) (sub : H.Walk x y) (w₃ : H.Walk y b),
      w = w₁.append (sub.append w₃) := by
  have hy2 := (takeUntil_dropUntil_idxOf w hw hx).2.2 y hy hle
  exact ⟨w.takeUntil x hx, (w.dropUntil x hx).takeUntil y hy2,
    (w.dropUntil x hx).dropUntil y hy2, by rw [(w.dropUntil x hx).take_spec hy2, w.take_spec hx]⟩

private lemma exists_interval_gap {m : ℕ} (hm : 1 ≤ m) {entryIdx exitIdx : Fin m → ℕ} {L : ℕ}
    (hexit0 : exitIdx ⟨0, hm⟩ = 0) (hentry0 : entryIdx ⟨0, hm⟩ = L)
    (k : ℕ) (strict : Bool)
    (hk_lo : if strict then 0 < k else True) (hk_hi : if strict then k < L else k + 1 ≤ L)
    (havoid : ∀ r' : Fin m, r' ≠ ⟨0, hm⟩ →
      if strict then ¬(entryIdx r' ≤ k ∧ k ≤ exitIdx r')
      else ¬(entryIdx r' ≤ k ∧ k + 1 ≤ exitIdx r')) :
    ∃ r : Fin m,
      if strict then exitIdx r < k ∧ k < entryIdx (nextFin r)
      else exitIdx r ≤ k ∧ k + 1 ≤ entryIdx (nextFin r) := by
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun r ↦ if strict then exitIdx r < k else exitIdx r ≤ k)
  have hS : S.Nonempty := ⟨⟨0, hm⟩, mem_filter.mpr ⟨mem_univ _, by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, hexit0]; exact Nat.zero_le _
    · simp only [↓reduceIte, hexit0] at hk_lo ⊢; exact hk_lo⟩⟩
  let r := S.max' hS
  have hr_mem := (mem_filter.mp (max'_mem S hS)).2
  refine ⟨r, ?_⟩
  by_cases hlt_m : r.val + 1 < m
  · have hnext_gt : r < nextFin r := by rw [Fin.lt_def, val_nextFin_of_lt r hlt_m]; lia
    have hnext_notS : nextFin r ∉ S := fun h ↦ not_lt_of_ge (le_max' S _ h) hnext_gt
    have hnext_ne0 : nextFin r ≠ ⟨0, hm⟩ := fun hEq ↦ by
      have : (nextFin r).val = 0 := congrArg Fin.val hEq
      rw [val_nextFin_of_lt r hlt_m] at this; lia
    have hav := havoid (nextFin r) hnext_ne0
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr_mem hav ⊢
      have : k < exitIdx (nextFin r) := by
        by_contra h; exact hnext_notS (mem_filter.mpr ⟨mem_univ _, le_of_not_gt h⟩)
      lia
    · simp only [↓reduceIte] at hr_mem hav ⊢
      have : k ≤ exitIdx (nextFin r) := by
        by_contra h; exact hnext_notS (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h⟩)
      lia
  · have hlast : r.val + 1 = m := by have := r.isLt; lia
    have hnext0 : nextFin r = ⟨0, hm⟩ := Fin.ext (by simp [val_nextFin, hlast])
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, hnext0,
      hentry0] at hr_mem hk_hi ⊢ <;> exact ⟨hr_mem, hk_hi⟩

/-- **Extraction Theorem B** (Section 1.2, lines 192–207): every tour `T` in the path-ordering
class `P.orderingClass ord` ($m \ge 1$) decomposes into the oriented paths of `P` in order `ord`
alternating with an external segment system `extSeg : ExternalSegmentSystem P ord G` whose edge
set is `T.edgeSet \ P.edgeSet`. -/
theorem extractExternalSegmentSystem [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m) {ord : PathOrdering m} {T : Tour G}
    (hT : T ∈ P.orderingClass ord) :
    ∃ extSeg : ExternalSegmentSystem P ord G, extSeg.edgeSet = T.edgeSet \ P.edgeSet := by
  obtain ⟨hP, hord⟩ := PathSystem.mem_orderingClass_iff.mp hT
  let R := T.canonicalFor P; let i₀ : Fin m := ⟨0, hm⟩
  let s₀ := P.startVert i₀; let t₀ := P.endVert i₀
  have hbase : R.base = s₀ := T.base_canonicalFor_of_pos P hm
  have hsnd : R.walk.snd = (P.path i₀).snd := T.walk_snd_canonicalFor_of_mem_edgeSet P hm hP
  have hR_edges : R.edgeSet = T.edgeSet := T.edgeSet_canonicalFor P
  let c₀ : G.Walk s₀ s₀ := R.walk.copy hbase hbase
  have hc₀_supp : c₀.support = R.walk.support := Walk.support_copy _ _ _
  have hc₀_edges : c₀.edges = R.walk.edges := Walk.edges_copy _ _ _
  have hc₀_snd : c₀.snd = (P.path i₀).snd := (walk_snd_copy R.walk hbase hbase).trans hsnd
  have hc₀_cyc : c₀.IsCycle := (walk_isCycle_copy R.walk hbase).mpr R.isHamiltonianCycle.isCycle
  obtain ⟨x, hstep, q_tail, hc₀_eq⟩ := exists_cons_of_ne_nil c₀ hc₀_cyc.not_nil
  rw [hc₀_eq] at hc₀_snd hc₀_supp hc₀_edges hc₀_cyc
  rw [Walk.snd_cons] at hc₀_snd; subst x
  have hq_tail_path : q_tail.IsPath := ((Walk.cons_isCycle_iff q_tail hstep).mp hc₀_cyc).1
  have hs₀_not_q : s₀ ∉ q_tail.support.dropLast := fun hmem ↦ by
    have hnd := hq_tail_path.support_nodup
    rw [← walk_support_dropLast_concat_last q_tail, List.nodup_append] at hnd
    exact hnd.2.2 s₀ hmem s₀ (List.mem_singleton_self s₀) rfl
  obtain ⟨x₀, hp₀_step, p₀_tail, hp₀_eq⟩ :=
    exists_cons_of_ne_nil (P.path i₀) (Walk.not_nil_of_ne (P.start_ne_end i₀))
  have hx₀ : x₀ = (P.path i₀).snd := by rw [hp₀_eq, Walk.snd_cons]
  subst hx₀
  have hp₀_cons := (Walk.cons_isPath_iff hp₀_step p₀_tail).mp (hp₀_eq ▸ P.isPath i₀)
  have hp₀_tail_edges : ∀ e ∈ p₀_tail.edges, e ∈ q_tail.edges := fun e he ↦ by
    have he_c₀ : e ∈ (Walk.cons hstep q_tail).edges := by
      rw [hc₀_edges, ← Tour.mem_edgeSet_iff, hR_edges]
      exact hP (PathSystem.mem_edgeSet_iff.mpr
        ⟨i₀, PathSystem.mem_pathEdges_iff.mpr (by rw [hp₀_eq]; exact List.mem_cons_of_mem _ he)⟩)
    exact (List.mem_cons.mp he_c₀).resolve_left fun hEq ↦
      hp₀_cons.2 (by rw [hEq] at he; exact p₀_tail.fst_mem_support_of_mem_edges he)
  obtain ⟨R_rest, hq_tail_eq⟩ :=
    exists_append_of_isPath_edges_subset q_tail p₀_tail hq_tail_path hp₀_cons.1 hp₀_tail_edges
  have hR_rest_path : R_rest.IsPath := (hq_tail_eq ▸ hq_tail_path).of_append_right
  have hc₀_decomp : Walk.cons hstep q_tail = (P.path i₀).append R_rest := by
    rw [hq_tail_eq]; conv_rhs => rw [hp₀_eq]
    rfl
  have hc₀_supp_decomp : R.walk.support = (P.path i₀).support.dropLast ++ R_rest.support := by
    rw [← hc₀_supp, hc₀_decomp, walk_support_append_dropLast_right]
  have hc₀_nodup : ((P.path i₀).support.dropLast ++ R_rest.support.dropLast).Nodup := by
    have hdrop : (Walk.cons hstep q_tail).support.dropLast =
        (P.path i₀).support.dropLast ++ R_rest.support.dropLast := by
      rw [hc₀_supp, hc₀_supp_decomp, List.dropLast_append_of_ne_nil R_rest.support_ne_nil]
    rw [← hdrop, Walk.support_cons, List.dropLast_cons_of_ne_nil q_tail.support_ne_nil,
      List.nodup_cons]
    exact ⟨hs₀_not_q, hq_tail_path.support_nodup.sublist (List.dropLast_sublist _)⟩
  have hnot_drop0 : ∀ z ∈ R_rest.support, z ≠ s₀ → z ∉ (P.path i₀).support.dropLast :=
    fun z hz hzs hz1 ↦ by
      rw [← walk_support_dropLast_concat_last R_rest, List.mem_append, List.mem_singleton] at hz
      exact (List.nodup_append.mp hc₀_nodup).2.2 z hz1 z (hz.resolve_right hzs) rfl
  have hvisit_rest : ∀ z ∈ R_rest.support, z ≠ s₀ →
      T.visitIndex P z = (P.path i₀).length + R_rest.support.idxOf z := fun z hz hzs ↦ by
    rw [Tour.visitIndex_def, hc₀_supp_decomp, List.idxOf_append_of_notMem (hnot_drop0 z hz hzs)]
    have : (P.path i₀).support.dropLast.length = (P.path i₀).length := by
      rw [List.length_dropLast, Walk.length_support]; lia
    rw [this]
  have hrest_idx_s₀ : R_rest.support.idxOf s₀ = R_rest.length := path_idxOf_end R_rest hR_rest_path
  have h_other_path : ∀ i : Fin m, i ≠ i₀ →
      (∀ z ∈ (P.path i).support, z ∈ R_rest.support ∧ z ≠ s₀) ∧
      (∃ (w₁ : G.Walk t₀ (P.entryVert i (ord.orient i)))
         (w₂ : G.Walk (P.exitVert i (ord.orient i)) s₀),
        R_rest = w₁.append ((P.orientedWalk i (ord.orient i)).append w₂)) := fun i hi ↦ by
    have hdisj := P.pairwise_disjoint_support i i₀ hi
    have hz_in : ∀ z ∈ (P.path i).support, z ∈ R_rest.support ∧ z ≠ s₀ := fun z hz ↦ by
      have hz_not0 : z ∉ (P.path i₀).support := fun h0 ↦
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr h0)
      rcases List.mem_append.mp (hc₀_supp_decomp ▸ R.isHamiltonianCycle.mem_support z) with h1 | h2
      · exact (hz_not0 (List.dropLast_subset _ h1)).elim
      · exact ⟨h2, fun hEq ↦ hz_not0 (hEq ▸ (P.path i₀).start_mem_support)⟩
    have hedges_rest : ∀ e ∈ (P.path i).edges, e ∈ R_rest.edges := fun e he ↦ by
      have he_c₀ : e ∈ ((P.path i₀).append R_rest).edges := by
        rw [← hc₀_decomp, hc₀_edges, ← Tour.mem_edgeSet_iff, hR_edges]
        exact hP (PathSystem.mem_edgeSet_iff.mpr ⟨i, PathSystem.mem_pathEdges_iff.mpr he⟩)
      exact (List.mem_append.mp (Walk.edges_append _ _ ▸ he_c₀)).resolve_left fun he0 ↦ by
        induction e with
        | h u v =>
          exact Finset.disjoint_left.mp hdisj
            (List.mem_toFinset.mpr ((P.path i).fst_mem_support_of_mem_edges he))
            (List.mem_toFinset.mpr ((P.path i₀).fst_mem_support_of_mem_edges he0))
    refine ⟨hz_in, ?_⟩
    have hs_in := hz_in _ (P.path i).start_mem_support; have ht_in :=
      hz_in _ (P.path i).end_mem_support
    have hs_vis := hvisit_rest _ hs_in.1 hs_in.2; have ht_vis := hvisit_rest _ ht_in.1 ht_in.2
    rcases isPath_subwalk_cases_of_edges_subset R_rest hR_rest_path (P.path i) (P.isPath i)
      (P.start_ne_end i) hedges_rest with ⟨w₁, w₂, hw_eq⟩ | ⟨w₁, w₂, hw_eq⟩
    · obtain ⟨_, hlt⟩ := subwalk_idxOf_endpoints hR_rest_path hw_eq
      have := walk_length_pos_of_ne (P.path i) (P.start_ne_end i)
      have hor : ord.orient i = false := by
        rw [← hord, Tour.orient_pathOrdering, decide_eq_false_iff_not, not_lt]; lia
      exact (show ∀ c, c = false → ∃ (w₁' : G.Walk t₀ (P.entryVert i c))
          (w₂' : G.Walk (P.exitVert i c) s₀), R_rest = w₁'.append ((P.orientedWalk i c).append w₂')
        from by rintro _ rfl; exact ⟨w₁, w₂, by rw [PathSystem.orientedWalk_false]; exact hw_eq⟩)
        (ord.orient i) hor
    · obtain ⟨_, hlt⟩ := subwalk_idxOf_endpoints hR_rest_path hw_eq
      have := walk_length_pos_of_ne (P.path i).reverse (P.start_ne_end i).symm
      have hor : ord.orient i = true := by
        rw [← hord, Tour.orient_pathOrdering, decide_eq_true_iff]; lia
      exact (show ∀ c, c = true → ∃ (w₁' : G.Walk t₀ (P.entryVert i c))
          (w₂' : G.Walk (P.exitVert i c) s₀), R_rest = w₁'.append ((P.orientedWalk i c).append w₂')
        from by rintro _ rfl; exact ⟨w₁, w₂, by rw [PathSystem.orientedWalk_true]; exact hw_eq⟩)
        (ord.orient i) hor
  let π := ord.perm; let b := fun i ↦ ord.orient i
  have hπ0 : π i₀ = i₀ := ord.perm_zero hm; have hb0 : b i₀ = false := ord.orient_zero hm
  have hπ_ne0 : ∀ {r : Fin m}, r ≠ i₀ → π r ≠ i₀ := fun hr hEq ↦
    hr (ord.perm.injective (hEq.trans hπ0.symm))
  have h_sub_r : ∀ r : Fin m, r ≠ i₀ →
      ∃ (w₁ : G.Walk t₀ (P.entryVert (π r) (b (π r))))
        (w₂ : G.Walk (P.exitVert (π r) (b (π r))) s₀),
        R_rest = w₁.append ((P.orientedWalk (π r) (b (π r))).append w₂) :=
    fun r hr ↦ (h_other_path (π r) (hπ_ne0 hr)).2
  let idxR : V → ℕ := fun z ↦ R_rest.support.idxOf z
  let entryIdx : Fin m → ℕ := fun r ↦ idxR (P.entryVert (π r) (b (π r)))
  let exitIdx : Fin m → ℕ := fun r ↦ idxR (P.exitVert (π r) (b (π r)))
  have hexit_mem : ∀ r : Fin m, P.exitVert (π r) (b (π r)) ∈ R_rest.support := fun r ↦ by
    by_cases hr : r = i₀
    · subst hr; simp [hπ0, hb0, R_rest.start_mem_support]
    · exact ((h_other_path (π r) (hπ_ne0 hr)).1 _ (P.exitVert_mem_support _ _)).1
  have hentry_mem : ∀ r : Fin m, P.entryVert (π r) (b (π r)) ∈ R_rest.support := fun r ↦ by
    by_cases hr : r = i₀
    · subst hr; simp [hπ0, hb0, s₀, R_rest.end_mem_support]
    · exact ((h_other_path (π r) (hπ_ne0 hr)).1 _ (P.entryVert_mem_support _ _)).1
  have hexit0 : exitIdx i₀ = 0 := by simp [exitIdx, idxR, hπ0, hb0, path_idxOf_start]
  have hentry0 : entryIdx i₀ = R_rest.length := by simp [entryIdx, idxR, hπ0, hb0, s₀, hrest_idx_s₀]
  have hkey_eq : ∀ r : Fin m, r ≠ i₀ →
      T.pathOrderKey P (π r) = (P.path i₀).length + entryIdx r + 1 := fun r hr ↦ by
    have hπr := hπ_ne0 hr
    rw [Tour.pathOrderKey_def, ite_eq_right_iff.mpr fun h0 ↦ (hπr (Fin.ext h0)).elim]
    have hz_in := (h_other_path (π r) hπr).1
    have hs_in := hz_in _ (P.path (π r)).start_mem_support
    have ht_in := hz_in _ (P.path (π r)).end_mem_support
    have hs_vis := hvisit_rest _ hs_in.1 hs_in.2; have ht_vis := hvisit_rest _ ht_in.1 ht_in.2
    obtain ⟨_, _, hw_eq⟩ := h_sub_r r hr
    obtain ⟨_, hlen⟩ := subwalk_idxOf_endpoints hR_rest_path hw_eq
    have hle_idx : idxR (P.entryVert (π r) (b (π r))) ≤ idxR (P.exitVert (π r) (b (π r))) := by
      change R_rest.support.idxOf _ ≤ R_rest.support.idxOf _; lia
    dsimp only [entryIdx, idxR]
    cases hb : b (π r)
    · rw [hb, PathSystem.entryVert_false, PathSystem.exitVert_false] at hle_idx
      rw [PathSystem.entryVert_false, Nat.min_eq_left (by change _ ≤ _ at hle_idx; lia), hs_vis]
    · rw [hb, PathSystem.entryVert_true, PathSystem.exitVert_true] at hle_idx
      rw [PathSystem.entryVert_true, Nat.min_eq_right (by change _ ≤ _ at hle_idx; lia), ht_vis]
  have hentry_lt_exit : ∀ r : Fin m, r ≠ i₀ → entryIdx r < exitIdx r := fun r hr ↦ by
    obtain ⟨_, _, hw_eq⟩ := h_sub_r r hr
    obtain ⟨_, hlen⟩ := subwalk_idxOf_endpoints hR_rest_path hw_eq
    have := walk_length_pos_of_ne (P.orientedWalk (π r) (b (π r)))
      (P.entryVert_ne_exitVert (π r) (b (π r)))
    change idxR (P.entryVert (π r) (b (π r))) < idxR (P.exitVert (π r) (b (π r))); lia
  have hexit_lt_entry : ∀ r : Fin m, exitIdx r < entryIdx (nextFin r) := fun r ↦ by
    by_cases hlt_m : r.val + 1 < m
    · have hnext_val := val_nextFin_of_lt r hlt_m
      have hnext_ne0 : nextFin r ≠ i₀ := fun hEq ↦ by
        have : (nextFin r).val = 0 := congrArg Fin.val hEq; lia
      by_cases hr0 : r = i₀
      · subst hr0; rw [hexit0]
        have hne_t₀ : P.entryVert (π (nextFin i₀)) (b (π (nextFin i₀))) ≠ t₀ := fun hEq ↦
          hπ_ne0 hnext_ne0 (P.mem_path_support_unique (P.entryVert_mem_support _ _)
            (by rw [hEq]; exact (P.path i₀).end_mem_support))
        have : entryIdx (nextFin i₀) ≠ idxR t₀ :=
          fun h ↦ hne_t₀ ((List.idxOf_inj (hentry_mem (nextFin i₀))).mp h)
        have : idxR t₀ = 0 := path_idxOf_start R_rest; lia
      · have hmono : T.pathOrderKey P (π r) ≤ T.pathOrderKey P (π (nextFin r)) := by
          have hsort : π = Tuple.sort (T.pathOrderKey P) := by
            dsimp only [π]; rw [← hord, Tour.perm_pathOrdering]
          change T.pathOrderKey P (π r) ≤ T.pathOrderKey P (π (nextFin r))
          rw [hsort]
          exact Tuple.monotone_sort (T.pathOrderKey P) (by rw [Fin.le_def, hnext_val]; lia)
        rw [hkey_eq r hr0, hkey_eq (nextFin r) hnext_ne0] at hmono
        have hne_perm : π r ≠ π (nextFin r) := fun hEq ↦ by
          have : r.val = (nextFin r).val := congrArg Fin.val (ord.perm.injective hEq); lia
        have : entryIdx r ≠ entryIdx (nextFin r) := fun h ↦
          hne_perm (P.entryVert_eq_iff.mp ((List.idxOf_inj (hentry_mem r)).mp h)).1
        obtain ⟨_, _, hw_eq⟩ := h_sub_r r hr0
        have hnot_q : P.entryVert (π (nextFin r)) (b (π (nextFin r))) ∉
            (P.orientedWalk (π r) (b (π r))).support := fun hmem_q ↦ by
          rw [← List.mem_toFinset, P.support_toFinset_orientedWalk, List.mem_toFinset] at hmem_q
          exact hne_perm (P.mem_path_support_unique hmem_q (P.entryVert_mem_support _ _))
        have hnot_bounds := mt (mem_subwalk_support_iff_idxOf hR_rest_path hw_eq
          (hentry_mem (nextFin r))).mpr hnot_q
        change ¬(entryIdx r ≤ entryIdx (nextFin r) ∧ entryIdx (nextFin r) ≤ exitIdx r)
          at hnot_bounds; lia
    · have hlast : r.val + 1 = m := by have := r.isLt; lia
      have hnext0 : nextFin r = i₀ := Fin.ext (by simp [val_nextFin, hlast, i₀])
      rw [hnext0, hentry0]
      by_cases hr0 : r = i₀
      · subst hr0; rw [hexit0]; exact walk_length_pos_of_ne R_rest (P.start_ne_end i₀).symm
      · have hne_s₀ :=
          ((h_other_path (π r) (hπ_ne0 hr0)).1 _ (P.exitVert_mem_support (π r) (b (π r)))).2
        have : exitIdx r < R_rest.length + 1 := by
          simpa [Walk.length_support] using List.idxOf_lt_length_of_mem (hexit_mem r)
        have : exitIdx r ≠ R_rest.length := fun h ↦
          hne_s₀ ((List.idxOf_inj (hexit_mem r)).mp (h.trans hrest_idx_s₀.symm))
        lia
  have hexit_lt_entry_of_lt : ∀ {r₁ r₂ : Fin m}, r₁ < r₂ → exitIdx r₁ < entryIdx r₂ := by
    intro r₁ r₂ hlt
    suffices ∀ d : ℕ, ∀ (r₂ : Fin m), r₂.val = r₁.val + 1 + d → exitIdx r₁ < entryIdx r₂ from
      this (r₂.val - (r₁.val + 1)) r₂ (by have : r₁.val < r₂.val := hlt; lia)
    intro d; induction d with
    | zero =>
      intro r₂ hr₂
      have hnext : nextFin r₁ = r₂ := Fin.ext (by
        rw [val_nextFin_of_lt r₁ (by have := r₂.isLt; lia)]; lia)
      exact hnext ▸ hexit_lt_entry r₁
    | succ d ih =>
      intro r₂ hr₂
      let r' : Fin m := ⟨r₁.val + 1 + d, by have := r₂.isLt; lia⟩
      have hnext : nextFin r' = r₂ := Fin.ext (by
        rw [val_nextFin_of_lt r' (by have := r₂.isLt; lia)]; simp [r']; lia)
      have := ih r' rfl
      have := hentry_lt_exit r' (fun hEq ↦ by have : r'.val = 0 := congrArg Fin.val hEq; lia)
      have h3 := hexit_lt_entry r'; rw [hnext] at h3; lia
  have hseg_ex : ∀ r : Fin m,
      ∃ (w₁ : G.Walk t₀ (P.exitVert (π r) (b (π r))))
        (seg : G.Walk (P.exitVert (π r) (b (π r)))
          (P.entryVert (π (nextFin r)) (b (π (nextFin r)))))
        (w₃ : G.Walk (P.entryVert (π (nextFin r)) (b (π (nextFin r)))) s₀),
        R_rest = w₁.append (seg.append w₃) := fun r ↦
    exists_subwalk_between_idxOf R_rest hR_rest_path (hexit_mem r) (hentry_mem (nextFin r))
      (le_of_lt (hexit_lt_entry r))
  choose seg_w₁ seg seg_w₃ hseg_eq using hseg_ex
  have hseg_supp_sub : ∀ (r : Fin m) (z : V), z ∈ (seg r).support → z ∈ R_rest.support :=
    fun r z hz ↦ by
      rw [subwalk_support_decomp (hseg_eq r)]
      exact List.mem_append_right _ (List.mem_append_left _ hz)
  have hdisj_int_path : ∀ (r r' : Fin m), r' ≠ i₀ →
      exitIdx r' ≤ exitIdx r ∨ entryIdx (nextFin r) ≤ entryIdx r' := fun r r' hr' ↦ by
    by_cases hle : r' ≤ r
    · left
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((hexit_lt_entry_of_lt hlt).trans (hentry_lt_exit r fun hEq ↦ by
          have : r'.val < r.val := hlt; rw [hEq] at this; simp [i₀] at this))
    · right
      have hlt : r < r' := lt_of_not_ge hle
      have hlt_m : r.val + 1 < m := by have : r.val < r'.val := hlt; have := r'.isLt; lia
      have hle_next : nextFin r ≤ r' := by
        rw [Fin.le_def, val_nextFin_of_lt r hlt_m]; have : r.val < r'.val := hlt; lia
      rcases eq_or_lt_of_le hle_next with hEq | hlt2
      · rw [hEq]
      · exact le_of_lt ((hentry_lt_exit (nextFin r) fun hEq ↦ by
          have : (nextFin r).val = 0 := congrArg Fin.val hEq
          rw [val_nextFin_of_lt r hlt_m] at this; lia).trans (hexit_lt_entry_of_lt hlt2))
  let extSeg : ExternalSegmentSystem P ord G :=
    { seg := seg
      isPath := fun r ↦ subwalk_isPath hR_rest_path (hseg_eq r)
      interior_disjoint_vertexSet := fun r v hv hvP ↦ by
        have hv_rest := hseg_supp_sub r v (List.tail_subset _ (List.dropLast_subset _ hv))
        obtain ⟨hlt1, hlt2⟩ :=
          (mem_subwalk_interior_iff_idxOf hR_rest_path (hseg_eq r) hv_rest).mp hv
        obtain ⟨j, hj⟩ := PathSystem.mem_vertexSet_iff.mp hvP
        by_cases hj0 : j = i₀
        · subst hj0
          have hv_ne_s₀ : v ≠ s₀ := fun hEq ↦ by
            subst hEq
            have := List.idxOf_lt_length_of_mem (hentry_mem (nextFin r))
            rw [Walk.length_support] at this; change _ < _ at hlt2; lia
          rw [← walk_support_dropLast_concat_last (P.path i₀), List.mem_append,
            List.mem_singleton] at hj
          have hvt : v = t₀ := hj.resolve_left (hnot_drop0 v hv_rest hv_ne_s₀)
          subst hvt; have : idxR t₀ = 0 := path_idxOf_start R_rest; change _ < _ at hlt1; lia
        · let r' := π.symm j
          have hπr' : π r' = j := ord.perm.apply_symm_apply j
          have hr'_ne0 : r' ≠ i₀ := fun hEq ↦ hj0 (by rw [← hπr', hEq, hπ0])
          obtain ⟨_, _, hw_eq⟩ := h_sub_r r' hr'_ne0
          have hv_or : v ∈ (P.orientedWalk (π r') (b (π r'))).support := by
            rw [← List.mem_toFinset, P.support_toFinset_orientedWalk, hπr', List.mem_toFinset]
            exact hj
          obtain ⟨hlo, hhi⟩ := (mem_subwalk_support_iff_idxOf hR_rest_path hw_eq hv_rest).mp hv_or
          change entryIdx r' ≤ idxR v at hlo; change idxR v ≤ exitIdx r' at hhi
          change exitIdx r < idxR v at hlt1; change idxR v < entryIdx (nextFin r) at hlt2
          rcases hdisj_int_path r r' hr'_ne0 with h | h <;> lia
      interior_pairwise_disjoint := fun r₁ r₂ hne ↦ by
        rw [Finset.disjoint_left]; intro v hv₁ hv₂; rw [List.mem_toFinset] at hv₁ hv₂
        have hv_rest := hseg_supp_sub r₁ v (List.tail_subset _ (List.dropLast_subset _ hv₁))
        obtain ⟨h1a, h1b⟩ :=
          (mem_subwalk_interior_iff_idxOf hR_rest_path (hseg_eq r₁) hv_rest).mp hv₁
        obtain ⟨h2a, h2b⟩ :=
          (mem_subwalk_interior_iff_idxOf hR_rest_path (hseg_eq r₂) hv_rest).mp hv₂
        change exitIdx r₁ < idxR v at h1a; change idxR v < entryIdx (nextFin r₁) at h1b
        change exitIdx r₂ < idxR v at h2a; change idxR v < entryIdx (nextFin r₂) at h2b
        have hord_disj : ∀ a b' : Fin m, a < b' → entryIdx (nextFin a) ≤ exitIdx b' :=
          fun a b' hlt ↦ by
            have hb'_ne0 : b' ≠ i₀ := fun hEq ↦ by
              have : a.val < b'.val := hlt; rw [hEq] at this; simp [i₀] at this
            rcases hdisj_int_path a b' hb'_ne0 with h | h
            · have := hexit_lt_entry_of_lt hlt; have := hentry_lt_exit b' hb'_ne0; lia
            · exact le_of_lt (lt_of_le_of_lt h (hentry_lt_exit b' hb'_ne0))
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hord_disj r₁ r₂ hlt; lia
        · have := hord_disj r₂ r₁ hlt; lia
      cover_univ := fun v ↦ by
        by_cases hvP : v ∈ P.vertexSet
        · exact Or.inl hvP
        · right
          have hv_rest : v ∈ R_rest.support :=
            (List.mem_append.mp (hc₀_supp_decomp ▸ R.isHamiltonianCycle.mem_support v)).resolve_left
              fun hdrop ↦ hvP (PathSystem.mem_vertexSet_iff.mpr ⟨i₀, List.dropLast_subset _ hdrop⟩)
          have hpos : 0 < idxR v := by
            have hne_t₀ : v ≠ t₀ := fun hEq ↦
              hvP (PathSystem.mem_vertexSet_iff.mpr ⟨i₀,
                by rw [hEq]; exact (P.path i₀).end_mem_support⟩)
            have : idxR v ≠ idxR t₀ := fun h ↦ hne_t₀ ((List.idxOf_inj hv_rest).mp h)
            have : idxR t₀ = 0 := path_idxOf_start R_rest; lia
          have hlt_len : idxR v < R_rest.length := by
            have hne_s₀ : v ≠ s₀ := fun hEq ↦
              hvP (PathSystem.mem_vertexSet_iff.mpr ⟨i₀,
                by rw [hEq]; exact (P.path i₀).start_mem_support⟩)
            have : idxR v < R_rest.length + 1 := by
              simpa [Walk.length_support] using List.idxOf_lt_length_of_mem hv_rest
            have : idxR v ≠ R_rest.length := fun h ↦
              hne_s₀ ((List.idxOf_inj hv_rest).mp (h.trans hrest_idx_s₀.symm))
            lia
          obtain ⟨r, hr⟩ := exists_interval_gap hm hexit0 hentry0 (idxR v) true hpos hlt_len
            fun r' hr' hbounds ↦ by
              obtain ⟨_, _, hw_eq⟩ := h_sub_r r' hr'
              have hv_or := (mem_subwalk_support_iff_idxOf hR_rest_path hw_eq hv_rest).mpr hbounds
              rw [← List.mem_toFinset, P.support_toFinset_orientedWalk, List.mem_toFinset] at hv_or
              exact hvP (PathSystem.mem_vertexSet_iff.mpr ⟨π r', hv_or⟩)
          exact ⟨r, (mem_subwalk_interior_iff_idxOf hR_rest_path (hseg_eq r) hv_rest).mpr hr⟩ }
  refine ⟨extSeg, ?_⟩
  ext e
  simp only [ExternalSegmentSystem.mem_edgeSet_iff, mem_sdiff, extSeg]
  constructor
  · rintro ⟨r, he_seg⟩
    have he_rest : e ∈ R_rest.edges := by
      rw [hseg_eq r, Walk.edges_append, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_left _ he_seg)
    have he_T : e ∈ T.edgeSet := by
      rw [← hR_edges, Tour.mem_edgeSet_iff, ← hc₀_edges, hc₀_decomp, Walk.edges_append]
      exact List.mem_append_right _ he_rest
    refine ⟨he_T, fun heP ↦ ?_⟩
    obtain ⟨j, hj⟩ := PathSystem.mem_edgeSet_iff.mp heP
    have he_j : e ∈ (P.path j).edges := PathSystem.mem_pathEdges_iff.mp hj
    by_cases hj0 : j = i₀
    · subst hj0
      have hnd := hc₀_cyc.isTrail.edges_nodup
      rw [hc₀_decomp, Walk.edges_append, List.nodup_append] at hnd
      exact hnd.2.2 e he_j e he_rest rfl
    · let r' := π.symm j
      have hπr' : π r' = j := ord.perm.apply_symm_apply j
      have hr'_ne0 : r' ≠ i₀ := fun hEq ↦ hj0 (by rw [← hπr', hEq, hπ0])
      obtain ⟨_, _, hw_eq⟩ := h_sub_r r' hr'_ne0
      have he_or : e ∈ (P.orientedWalk (π r') (b (π r'))).edges := by
        rw [← List.mem_toFinset, P.edges_toFinset_orientedWalk, hπr', PathSystem.mem_pathEdges_iff]
        exact he_j
      induction e with
      | h u v =>
        have hu_rest := R_rest.fst_mem_support_of_mem_edges he_rest
        have hv_rest := R_rest.snd_mem_support_of_mem_edges he_rest
        have hu_seg := (mem_subwalk_support_iff_idxOf hR_rest_path (hseg_eq r) hu_rest).mp
          ((seg r).fst_mem_support_of_mem_edges he_seg)
        have hv_seg := (mem_subwalk_support_iff_idxOf hR_rest_path (hseg_eq r) hv_rest).mp
          ((seg r).snd_mem_support_of_mem_edges he_seg)
        have hu_or := (mem_subwalk_support_iff_idxOf hR_rest_path hw_eq hu_rest).mp
          ((P.orientedWalk (π r') (b (π r'))).fst_mem_support_of_mem_edges he_or)
        have hv_or := (mem_subwalk_support_iff_idxOf hR_rest_path hw_eq hv_rest).mp
          ((P.orientedWalk (π r') (b (π r'))).snd_mem_support_of_mem_edges he_or)
        change exitIdx r ≤ idxR u ∧ idxR u ≤ entryIdx (nextFin r) at hu_seg
        change exitIdx r ≤ idxR v ∧ idxR v ≤ entryIdx (nextFin r) at hv_seg
        change entryIdx r' ≤ idxR u ∧ idxR u ≤ exitIdx r' at hu_or
        change entryIdx r' ≤ idxR v ∧ idxR v ≤ exitIdx r' at hv_or
        exact (R_rest.adj_of_mem_edges he_rest).ne ((List.idxOf_inj hu_rest).mp (by
          rcases hdisj_int_path r r' hr'_ne0 with h | h <;> lia))
  · rintro ⟨he_T, he_notP⟩
    have he_c₀ : e ∈ ((P.path i₀).append R_rest).edges := by
      rw [← hc₀_decomp, hc₀_edges, ← Tour.mem_edgeSet_iff, hR_edges]; exact he_T
    have he_rest : e ∈ R_rest.edges :=
      (List.mem_append.mp (Walk.edges_append _ _ ▸ he_c₀)).resolve_left fun he0 ↦
        he_notP (PathSystem.mem_edgeSet_iff.mpr ⟨i₀, PathSystem.mem_pathEdges_iff.mpr he0⟩)
    have hcover_edge : ∀ u v : V, s(u, v) ∈ R_rest.edges → s(u, v) ∉ P.edgeSet →
        idxR u < idxR v → ∃ r : Fin m, s(u, v) ∈ (seg r).edges :=
      fun u v huv_rest huv_notP hlt_uv ↦ by
        have hsucc := path_edge_idxOf_succ R_rest hR_rest_path huv_rest hlt_uv
        have hv_le : idxR u + 1 ≤ R_rest.length := by
          have := List.idxOf_lt_length_of_mem (R_rest.snd_mem_support_of_mem_edges huv_rest)
          rw [Walk.length_support] at this; lia
        obtain ⟨r, hr_lo, hr_hi⟩ :=
          exists_interval_gap hm hexit0 hentry0 (idxR u) false trivial hv_le
            fun r' hr' ⟨hlo, hhi⟩ ↦ by
              obtain ⟨_, _, hw_eq⟩ := h_sub_r r' hr'
              have he_or := mem_subwalk_edges_of_idxOf_bounds hR_rest_path hw_eq huv_rest
                hlo (by lia) (by lia) (by lia)
              exact huv_notP (PathSystem.mem_edgeSet_iff.mpr ⟨π r', by
                rw [← P.edges_toFinset_orientedWalk (π r') (b (π r')), List.mem_toFinset]
                exact he_or⟩)
        exact ⟨r, mem_subwalk_edges_of_idxOf_bounds hR_rest_path (hseg_eq r) huv_rest
          hr_lo (by lia) (by lia) (by lia)⟩
    induction e with
    | h u v =>
      have hne_idx : idxR u ≠ idxR v := fun h ↦
        (R_rest.adj_of_mem_edges he_rest).ne
          ((List.idxOf_inj (R_rest.fst_mem_support_of_mem_edges he_rest)).mp h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact hcover_edge u v he_rest he_notP hlt
      · obtain ⟨r, hr⟩ := hcover_edge v u (Sym2.eq_swap ▸ he_rest) (Sym2.eq_swap ▸ he_notP) hgt
        exact ⟨r, Sym2.eq_swap ▸ hr⟩

end ExtractionB

end Papers.arxiv_2307_07054
