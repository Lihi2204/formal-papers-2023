module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusBlocks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cactus Graph Section 3 Lemmas 3 and 4 (`arXiv:2307.08505`)

Formalizes Lemmas 3 and 4 from Section 3 of `arXiv:2307.08505`:

* **Lemma 3** (`\label{lemma3}`, `main.tex:305-315`): `exists_pairwise_far_arcs_of_cycles`.
* **Lemma 4** (`\label{lemma4}`, `main.tex:317-326`): `lt_burningNumber_of_cycles_ge_three_mul`,
  proved unconditionally via a leaf-cycle weight induction.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

/-! ### Lemma 3: pairwise-far arcs of length `b` -/

section Lemma3

variable {V : Type*}

private lemma fin_sub_val' {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · have heq : n - b.val + a.val = n + (a.val - b.val) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have heq : n - b.val + a.val = n + a.val - b.val := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_val' {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a.val + b.val = n + (a.val + b.val - n) := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycleArc_adj {L : ℕ} (hL3 : 3 ≤ L) (q0 : Fin L) (b t : ℕ) :
    (cycleGraph L).Adj
      (q0 + ⟨(b + t) % L, Nat.mod_lt _ (by omega)⟩)
      (q0 + ⟨(b + (t + 1)) % L, Nat.mod_lt _ (by omega)⟩) := by
  rw [cycleGraph_adj']
  right
  have hq := q0.isLt
  have hlt1 : (b + t) % L < L := Nat.mod_lt _ (by omega)
  have hstep : (b + (t + 1)) % L = if (b + t) % L + 1 = L then 0 else (b + t) % L + 1 := by
    have hm : (b + (t + 1)) % L = ((b + t) % L + 1) % L := by
      rw [show b + (t + 1) = (b + t) + 1 by omega, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : 1 < L)]
    split_ifs with h
    · rw [hm, h, Nat.mod_self]
    · rw [hm, Nat.mod_eq_of_lt (by omega)]
  rw [fin_sub_val', fin_add_val', fin_add_val']
  simp only [hstep]
  split_ifs <;> omega

private def cycleArcWalk {L : ℕ} (hL3 : 3 ≤ L) (q0 : Fin L) (b : ℕ) :
    (m : ℕ) → (cycleGraph L).Walk
      (q0 + ⟨(b + 0) % L, Nat.mod_lt _ (by omega)⟩)
      (q0 + ⟨(b + m) % L, Nat.mod_lt _ (by omega)⟩)
  | 0 => Walk.nil
  | m + 1 => (cycleArcWalk hL3 q0 b m).concat (cycleArc_adj hL3 q0 b m)

private lemma cycleArcWalk_length {L : ℕ} (hL3 : 3 ≤ L) (q0 : Fin L) (b m : ℕ) :
    (cycleArcWalk hL3 q0 b m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cycleArcWalk, ih]

private lemma mem_support_cycleArcWalk {L : ℕ} (hL3 : 3 ≤ L) (q0 : Fin L) (b m : ℕ)
    {x : Fin L} (hx : x ∈ (cycleArcWalk hL3 q0 b m).support) :
    ∃ t ≤ m, x = q0 + ⟨(b + t) % L, Nat.mod_lt _ (by omega)⟩ := by
  induction m with
  | zero =>
    simp only [cycleArcWalk, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, le_rfl, hx⟩
  | succ m ih =>
    simp only [cycleArcWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · obtain ⟨t, ht, rfl⟩ := ih h
      exact ⟨t, by omega, rfl⟩
    · exact ⟨m + 1, le_rfl, rfl⟩

private lemma cycleArcWalk_isPath {L : ℕ} (hL3 : 3 ≤ L) (q0 : Fin L) (b m : ℕ)
    (hm : m ≤ b) (hL : 3 * b ≤ L) : (cycleArcWalk hL3 q0 b m).IsPath := by
  induction m with
  | zero => exact Walk.IsPath.nil
  | succ m ih =>
    refine (ih (by omega)).concat ?_ (cycleArc_adj hL3 q0 b m)
    intro hmem
    obtain ⟨t, ht, heq⟩ := mem_support_cycleArcWalk hL3 q0 b m hmem
    have hq := q0.isLt
    have hv := congrArg Fin.val heq
    rw [fin_add_val', fin_add_val'] at hv
    simp only [Nat.mod_eq_of_lt (by omega : b + (m + 1) < L),
      Nat.mod_eq_of_lt (by omega : b + t < L)] at hv
    split_ifs at hv <;> omega

/-- **Lemma 3 (`\label{lemma3}`, `main.tex:305-315`)**:
In a finite connected cactus graph `G`, if there are `k` distinct cycle blocks each of length at
least `3 * b` (`b ≥ 1`), then there exist `k` simple paths (arcs) of length `b` inside the `k`
cycles such that every pair of vertices from distinct arcs has distance at least `b`. -/
theorem exists_pairwise_far_arcs_of_cycles [Finite V] {G : SimpleGraph V}
    (hG_conn : G.Connected) (hG_cac : IsCactus G) {b k : ℕ} (hb : 1 ≤ b)
    (C : Fin k → {B : Set V // G.IsBlock B ∧ 3 * b ≤ B.ncard})
    (hC_inj : Function.Injective C) :
    ∃ (u v : Fin k → V) (P : ∀ i, G.Walk (u i) (v i)),
      (∀ i, (P i).IsPath ∧ (P i).length = b ∧ ∀ x ∈ (P i).support, x ∈ (C i).1) ∧
      (∀ i j, i ≠ j → ∀ x ∈ (P i).support, ∀ y ∈ (P j).support, b ≤ G.dist x y) := by
  classical
  have hne : Nonempty V := hG_conn.nonempty
  obtain ⟨r₀⟩ := hne
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hG_conn
  obtain ⟨B₀, hB₀, hr₀B₀⟩ := G.exists_isBlock_mem r₀
  let rootBC : G.BlockCutVertex := .inl ⟨B₀, hB₀⟩
  have hproj : ∀ i : Fin k, ∃ p ∈ (C i).1, ∀ x ∈ (C i).1, Separates G p r₀ x :=
    fun i ↦ exists_unique_proj_to_block hG_conn (C i).2.1 r₀
  choose p hp_mem hp_sep using hproj
  have hsep_pair : ∀ i j : Fin k, i ≠ j →
      (∀ x ∈ (C i).1, ∀ y ∈ (C j).1, Separates G (p i) x y) ∨
      (∀ x ∈ (C i).1, ∀ y ∈ (C j).1, Separates G (p j) x y) := by
    intro i j hij
    let Bi : G.BlockVertex := ⟨(C i).1, (C i).2.1⟩
    let Bj : G.BlockVertex := ⟨(C j).1, (C j).2.1⟩
    suffices hdir : ∀ (a b : Fin k), a ≠ b →
        G.blockCutGraph.dist rootBC (.inl ⟨(C b).1, (C b).2.1⟩) ≤
          G.blockCutGraph.dist rootBC (.inl ⟨(C a).1, (C a).2.1⟩) →
        ∀ x ∈ (C a).1, ∀ y ∈ (C b).1, Separates G (p a) x y by
      rcases le_total (G.blockCutGraph.dist rootBC (.inl Bj))
          (G.blockCutGraph.dist rootBC (.inl Bi)) with h | h
      · exact Or.inl (hdir i j hij h)
      · exact Or.inr fun x hx y hy ↦ (hdir j i hij.symm h y hy x hx).symm
    intro a b hab hdist_le x hx y hy
    let Ba : G.BlockVertex := ⟨(C a).1, (C a).2.1⟩
    let Bb : G.BlockVertex := ⟨(C b).1, (C b).2.1⟩
    have hBab : Ba ≠ Bb := fun h ↦
      hab (hC_inj (Subtype.ext (congrArg (Subtype.val : G.BlockVertex → Set V) h)))
    by_cases hxpa : x = p a
    · exact hxpa ▸ separates_self_left G (p a) y
    by_cases hypa : y = p a
    · exact hypa ▸ separates_self_right G x (p a)
    have hpa_cut : G.IsCutVertex (p a) := by
      by_cases hcut : G.IsCutVertex (p a)
      · exact hcut
      · have hr0_pa : r₀ = p a := by
          by_contra hne_r
          exact hcut (isCutVertex_iff_exists_forall_walk_mem_support.mpr
            ⟨r₀, x, hne_r, hxpa, hG_conn.preconnected _ _, (hp_sep a x hx).mem_support⟩)
        have huniq := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hcut
        have hEqB0 : B₀ = (C a).1 := (huniq.unique ⟨hB₀, hr0_pa ▸ hr₀B₀⟩ ⟨(C a).2.1, hp_mem a⟩)
        have hBa_eq : Ba = ⟨B₀, hB₀⟩ := Subtype.ext hEqB0.symm
        have h0 : G.blockCutGraph.dist rootBC (.inl Bb) = 0 := by
          change G.blockCutGraph.dist rootBC (.inl Bb) ≤
            G.blockCutGraph.dist rootBC (.inl Ba) at hdist_le
          rw [hBa_eq, SimpleGraph.dist_self] at hdist_le
          omega
        have hBb_eq : (Sum.inl Bb : G.BlockCutVertex) = rootBC :=
          (SimpleGraph.Reachable.dist_eq_zero_iff (htree.1.preconnected _ _)).mp h0 |>.symm
        exact absurd (hBa_eq.trans (Sum.inl.inj hBb_eq).symm) hBab
    let ca : G.CutVertex := ⟨p a, hpa_cut⟩
    rw [separates_iff, ca.forall_mem_support_iff_blockCutGraph Ba Bb hx hy hxpa hypa]
    have hBa_ne_root : (.inl Ba : G.BlockCutVertex) ≠ rootBC := by
      intro hEq
      have h0 : G.blockCutGraph.dist rootBC (.inl Bb) = 0 := by
        change G.blockCutGraph.dist rootBC (.inl Bb) ≤
          G.blockCutGraph.dist rootBC (.inl Ba) at hdist_le
        rw [hEq, SimpleGraph.dist_self] at hdist_le
        omega
      have hBb_eq :=
        (SimpleGraph.Reachable.dist_eq_zero_iff (htree.1.preconnected rootBC (.inl Bb))).mp h0
      exact hBab (Sum.inl.inj (hEq.trans hBb_eq))
    obtain ⟨p0a, hp0a⟩ := (htree.existsUnique_path rootBC (.inl Ba)).exists
    have hca_in_p0a : (.inr ca : G.BlockCutVertex) ∈ p0a.support := by
      by_cases hr0_ca : r₀ = p a
      · have h1 : G.blockCutGraph.Adj rootBC (.inr ca) :=
          (G.blockCutGraph_adj_block_cutVertex ⟨B₀, hB₀⟩ ca).mpr (by
            change p a ∈ B₀; exact hr0_ca ▸ hr₀B₀)
        have h2 : G.blockCutGraph.Adj (.inr ca) (.inl Ba) :=
          (G.blockCutGraph_adj_cutVertex_block ca Ba).mpr (hp_mem a)
        let w2 : G.blockCutGraph.Walk rootBC (.inl Ba) := Walk.cons h1 (Walk.cons h2 Walk.nil)
        have hw2 : w2.IsPath := by
          rw [Walk.isPath_def]
          simp [w2, hBa_ne_root.symm]
        have heq := (htree.existsUnique_path rootBC (.inl Ba)).unique hp0a hw2
        rw [heq]; simp [w2]
      · have hsep_bc :=
          (ca.forall_mem_support_iff_blockCutGraph ⟨B₀, hB₀⟩ Ba hr₀B₀ hx hr0_ca hxpa).mp
            (hp_sep a x hx).mem_support
        exact hsep_bc p0a
    have hpen_ca : p0a.getVert (p0a.length - 1) = .inr ca := by
      have hadj_ca : G.blockCutGraph.Adj (.inr ca) (.inl Ba) :=
        (G.blockCutGraph_adj_cutVertex_block ca Ba).mpr (hp_mem a)
      let p_prefix := (p0a.takeUntil (.inr ca) hca_in_p0a).concat hadj_ca
      have hnot_Ba : (.inl Ba : G.BlockCutVertex) ∉
          (p0a.takeUntil (.inr ca) hca_in_p0a).support := by
        intro hBa_in
        have hlen_tu := Walk.length_takeUntil_le_length p0a hca_in_p0a
        have hca_ne_Ba : (.inr ca : G.BlockCutVertex) ≠ .inl Ba := by simp
        have hlt_tu : (p0a.takeUntil (.inr ca) hca_in_p0a).length < p0a.length := by
          by_contra hge
          have heq : (p0a.takeUntil (.inr ca) hca_in_p0a).length = p0a.length := by omega
          have hgv := Walk.getVert_takeUntil (p := p0a) hca_in_p0a
            (n := (p0a.takeUntil (.inr ca) hca_in_p0a).length) le_rfl
          rw [Walk.getVert_length, heq, Walk.getVert_length] at hgv
          exact hca_ne_Ba hgv
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hBa_in
        have hlen_s := Walk.length_support (p0a.takeUntil (.inr ca) hca_in_p0a)
        have h1 : p0a.support[k]'(by rw [Walk.length_support]; omega) = .inl Ba := by
          rw [← Walk.getVert_eq_support_getElem p0a (by omega)]
          rw [← Walk.getVert_takeUntil (p := p0a) hca_in_p0a (n := k) (by omega)]
          rw [Walk.getVert_eq_support_getElem _ (by omega)]
          exact hk_eq
        have h2 : p0a.support[p0a.length]'(by rw [Walk.length_support]; omega) = .inl Ba := by
          rw [← Walk.getVert_eq_support_getElem p0a le_rfl, Walk.getVert_length]
        have hinj := (List.nodup_iff_injective_getElem.mp hp0a.support_nodup)
          (a₁ := ⟨k, by rw [Walk.length_support]; omega⟩)
          (a₂ := ⟨p0a.length, by rw [Walk.length_support]; omega⟩)
          (show p0a.support[k]'(by rw [Walk.length_support]; omega) =
            p0a.support[p0a.length]'(by rw [Walk.length_support]; omega) from h1.trans h2.symm)
        have : k = p0a.length := congrArg Fin.val hinj
        omega
      have hpp_path : p_prefix.IsPath := (hp0a.takeUntil hca_in_p0a).concat hnot_Ba hadj_ca
      have heq_p := (htree.existsUnique_path rootBC (.inl Ba)).unique hp0a hpp_path
      rw [heq_p]
      simp only [p_prefix, Walk.length_concat, Nat.add_sub_cancel]
      have hcat : ((p0a.takeUntil (.inr ca) hca_in_p0a).concat hadj_ca).getVert
          (p0a.takeUntil (.inr ca) hca_in_p0a).length =
          (p0a.takeUntil (.inr ca) hca_in_p0a).getVert
            (p0a.takeUntil (.inr ca) hca_in_p0a).length := by
        rw [Walk.concat_eq_append, Walk.getVert_append']
        simp
      rw [hcat, Walk.getVert_length]
    intro q
    suffices hmem : (.inr ca : G.BlockCutVertex) ∈ q.bypass.support from
      q.support_bypass_subset_support hmem
    by_contra hnot
    have hq_path : q.bypass.IsPath := q.bypass_isPath
    have hdisj : ∀ z ∈ p0a.support, z ∈ q.bypass.support → z = .inl Ba := by
      intro z hz1 hz2
      by_contra hzBa
      have h1 := hp0a.dropUntil hz1
      have h2 := (hq_path.takeUntil hz2).reverse
      have heq := (htree.existsUnique_path z (.inl Ba)).unique h1 h2
      have hdrop_pos : 0 < (p0a.dropUntil z hz1).length := by
        have aux : ∀ {u1 u2 : G.BlockCutVertex} (w : G.blockCutGraph.Walk u1 u2),
            u1 ≠ u2 → 0 < w.length := by
          intro u1 u2 w h; cases w with | nil => exact absurd rfl h | cons _ _ => simp
        exact aux (p0a.dropUntil z hz1) hzBa
      have hca_drop : (.inr ca : G.BlockCutVertex) ∈ (p0a.dropUntil z hz1).support := by
        have hlen_spec := congrArg Walk.length (p0a.take_spec hz1)
        simp only [Walk.length_append] at hlen_spec
        have hget : (p0a.dropUntil z hz1).getVert ((p0a.dropUntil z hz1).length - 1) =
            p0a.getVert (p0a.length - 1) := by
          have := Walk.getVert_append (p := p0a.takeUntil z hz1) (q := p0a.dropUntil z hz1)
            (i := p0a.length - 1)
          rw [p0a.take_spec hz1] at this
          rw [this]
          have hge : ¬ p0a.length - 1 < (p0a.takeUntil z hz1).length := by omega
          simp only [hge, ↓reduceIte]
          congr 1; omega
        rw [← hpen_ca, ← hget]
        exact Walk.getVert_mem_support _ _
      rw [heq, Walk.support_reverse, List.mem_reverse] at hca_drop
      exact hnot (Walk.support_takeUntil_subset_support _ _ hca_drop)
    have happ_path : (p0a.append q.bypass).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp0a.support_nodup, hq_path.support_nodup.tail, fun z hz1 w hw hzw ↦ ?_⟩
      subst hzw
      have hzBa : z = .inl Ba := hdisj z hz1 (List.mem_of_mem_tail hw)
      subst hzBa
      have hhead : q.bypass.support = (.inl Ba) :: q.bypass.support.tail := by
        have aux : ∀ {u1 u2 : G.BlockCutVertex} (w : G.blockCutGraph.Walk u1 u2),
            w.support = u1 :: w.support.tail := by
          intro _ _ w; cases w <;> simp
        exact aux q.bypass
      have hnod := hq_path.support_nodup
      rw [hhead, List.nodup_cons] at hnod
      exact hnod.1 hw
    have hq_pos : 0 < q.bypass.length := by
      have aux : ∀ {u1 u2 : G.BlockCutVertex} (w : G.blockCutGraph.Walk u1 u2),
          u1 ≠ u2 → 0 < w.length := by
        intro u1 u2 w h; cases w with | nil => exact absurd rfl h | cons _ _ => simp
      exact aux q.bypass (fun h ↦ hBab (Sum.inl.inj h))
    have hd0a := isTree_dist_eq_length htree hp0a
    have hd0b := isTree_dist_eq_length htree happ_path
    change G.blockCutGraph.dist rootBC (.inl Bb) ≤
      G.blockCutGraph.dist rootBC (.inl Ba) at hdist_le
    rw [hd0a, hd0b, Walk.length_append] at hdist_le
    omega
  -- Construct for each `i : Fin k` a simple path `P i` of length `b` inside `C i` at distance `≥ b`
  -- from `p i`.
  have harc : ∀ i : Fin k, ∃ (ui vi : V) (Pi : G.Walk ui vi),
      Pi.IsPath ∧ Pi.length = b ∧ (∀ x ∈ Pi.support, x ∈ (C i).1) ∧
      (∀ x ∈ Pi.support, b ≤ G.dist (p i) x) := by
    intro i
    have hL : 3 * b ≤ (C i).1.ncard := (C i).2.2
    have hL3 : 3 ≤ (C i).1.ncard := by omega
    obtain ⟨iso⟩ := hG_cac.isCycleBlock (C i).2.1 hL3
    set L := (C i).1.ncard
    let q0 : Fin L := iso.symm ⟨p i, hp_mem i⟩
    let emb : G.induce (C i).1 ↪g G := Embedding.induce (C i).1
    let fHom : cycleGraph L →g G := emb.toHom.comp iso.toHom
    have hfInj : Function.Injective fHom := emb.injective.comp iso.injective
    let wG := (cycleArcWalk hL3 q0 b b).map fHom
    refine ⟨fHom _, fHom _, wG, ?_, ?_, ?_, ?_⟩
    · exact (cycleArcWalk_isPath hL3 q0 b b le_rfl hL).map hfInj
    · rw [Walk.length_map, cycleArcWalk_length]
    · intro x hx
      change x ∈ ((cycleArcWalk hL3 q0 b b).map fHom).support at hx
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨z, -, rfl⟩ := hx
      exact (iso z).2
    · intro x hx
      change x ∈ ((cycleArcWalk hL3 q0 b b).map fHom).support at hx
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := mem_support_cycleArcWalk hL3 q0 b b hz
      have hdist_eq : G.dist (p i) (fHom (q0 + ⟨(b + t) % L, Nat.mod_lt _ (by omega)⟩)) =
          (cycleGraph L).dist q0 (q0 + ⟨(b + t) % L, Nat.mod_lt _ (by omega)⟩) := by
        change G.dist (p i) (iso (q0 + ⟨(b + t) % L, Nat.mod_lt _ (by omega)⟩)).1 = _
        rw [← dist_induce_eq_of_isBlock (C i).2.1 ⟨p i, hp_mem i⟩]
        have hq0 : iso q0 = ⟨p i, hp_mem i⟩ := by simp [q0]
        rw [← hq0]
        exact iso.dist_eq q0 _
      rw [hdist_eq, dist_cycleGraph_eq hL3]
      have hq := q0.isLt
      rw [fin_sub_val', fin_sub_val', fin_add_val']
      simp only [Nat.mod_eq_of_lt (by omega : b + t < L)]
      split_ifs <;> omega
  choose u v P hP using harc
  refine ⟨u, v, P, fun i ↦ ⟨(hP i).1, (hP i).2.1, (hP i).2.2.1⟩, fun i j hij x hx y hy ↦ ?_⟩
  have hxi : x ∈ (C i).1 := (hP i).2.2.1 x hx
  have hyj : y ∈ (C j).1 := (hP j).2.2.1 y hy
  rcases hsep_pair i j hij with hsepi | hsepj
  · have hadd := dist_eq_add_of_separates hG_conn (hsepi x hxi y hyj)
    have h1 := (hP i).2.2.2 x hx
    rw [SimpleGraph.dist_comm] at h1
    omega
  · have hadd := dist_eq_add_of_separates hG_conn (hsepj x hxi y hyj)
    have h1 := (hP j).2.2.2 y hy
    omega

end Lemma3

/-! ### Lemma 4: `0.75 * b + 1` cycles of length `≥ 3 * b` imply `b(G) > b` -/

section Lemma4

variable {V : Type*}

/-- Radius weight `w(r) = 2` if `2 * r ≥ b` else `1`, used in the leaf-cycle induction proving
Lemma 4. -/
private def cycleWeight (b r : ℕ) : ℕ :=
  if b ≤ 2 * r then 2 else 1

private lemma cycleWeight_mono {b r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    cycleWeight b r₁ ≤ cycleWeight b r₂ := by
  unfold cycleWeight
  split_ifs <;> omega

private lemma two_mul_add_one_le_mul_cycleWeight {b r : ℕ} (hb : 1 ≤ b) (hr : r ≤ b - 1) :
    2 * r + 1 ≤ b * cycleWeight b r := by
  unfold cycleWeight
  split_ifs <;> omega

private lemma sum_cycleWeight_range (b : ℕ) :
    ∑ t : Fin b, cycleWeight b (b - 1 - t.val) = b + b / 2 := by
  have hrev : ∑ t : Fin b, cycleWeight b (b - 1 - t.val) =
      ∑ r ∈ Finset.range b, cycleWeight b r := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun t _ ↦ ⟨b - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ c _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨b - 1 - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro _ _; rfl
  rw [hrev]
  have hsplit : ∑ r ∈ Finset.range b, cycleWeight b r =
      ∑ r ∈ Finset.range b, (1 + if b ≤ 2 * r then 1 else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    unfold cycleWeight; split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id]
  have hcard_big : (Finset.filter (fun r ↦ b ≤ 2 * r) (Finset.range b)).card = b / 2 := by
    have heq : Finset.filter (fun r ↦ b ≤ 2 * r) (Finset.range b) =
        Finset.Ico ((b + 1) / 2) b := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [heq, Nat.card_Ico]
    omega
  exact hcard_big

private lemma card_filter_block_ball_le [Fintype V] {G : SimpleGraph V}
    (hG : IsCactus G) {B : Set V} (hB : G.IsBlock B) (hcard : 3 ≤ B.ncard)
    {q : V} (hq : q ∈ B) (r : ℕ) [DecidablePred (fun u : V ↦ u ∈ B ∧ G.dist q u ≤ r)] :
    (Finset.univ.filter fun u : V ↦ u ∈ B ∧ G.dist q u ≤ r).card ≤ 2 * r + 1 := by
  have hnc : (Finset.univ.filter fun u : V ↦ u ∈ B ∧ G.dist q u ≤ r).card =
      {u : V | u ∈ B ∧ G.dist q u ≤ r}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext u; simp
  rw [hnc]
  exact hG.card_block_inter_closedBall_le hB hcard hq r

/-- Core leaf-cycle induction for Lemma 4: any finite family of fire sources `(x t, r t)` with
`r t ≤ b - 1` covering the union of `k ≥ 1` distinct cycle blocks of length `≥ 3 * b` in a finite
connected cactus graph has total weight at least `2 * k + 1`. -/
private theorem two_mul_card_add_one_le_sum_cycleWeight [Finite V] {G : SimpleGraph V}
    (hG_conn : G.Connected) (hG_cac : IsCactus G) {b : ℕ} (hb : 1 ≤ b) :
    ∀ (k : ℕ) (S : Finset G.BlockVertex),
      S.card = k → 1 ≤ k →
      (∀ B ∈ S, 3 * b ≤ (B : Set V).ncard) →
      ∀ (m : ℕ) (x : Fin m → V) (r : Fin m → ℕ),
        (∀ t, r t ≤ b - 1) →
        (∀ B ∈ S, ∀ u ∈ (B : Set V), ∃ t : Fin m, G.dist (x t) u ≤ r t) →
        2 * k + 1 ≤ ∑ t : Fin m, cycleWeight b (r t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hScard hk1 hSlen m x r hr hcov
    by_cases hk_eq : k = 1
    · -- Base case `k = 1`: every source covers at most `b * cycleWeight b (r t)` vertices of `B`.
      obtain ⟨B, hBS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hBL : 3 * b ≤ (B : Set V).ncard := hSlen B hBS
      have hB3 : 3 ≤ (B : Set V).ncard := by omega
      let Bfin : Finset V := Finset.univ.filter (· ∈ (B : Set V))
      have hBfin_card : Bfin.card = (B : Set V).ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext u; simp [Bfin]
      have hcov_ball : ∀ t : Fin m,
          (Bfin.filter fun u ↦ G.dist (x t) u ≤ r t).card ≤ b * cycleWeight b (r t) := by
        intro t
        obtain ⟨q, hqB, hqsep⟩ := exists_unique_proj_to_block hG_conn B.2 (x t)
        have hsub : Bfin.filter (fun u ↦ G.dist (x t) u ≤ r t) ⊆
            Finset.univ.filter (fun u ↦ u ∈ (B : Set V) ∧ G.dist q u ≤ r t) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          have huB : u ∈ (B : Set V) := (Finset.mem_filter.mp hu.1).2
          have hadd := dist_eq_add_of_separates hG_conn (hqsep u huB)
          exact ⟨Finset.mem_univ _, huB, by omega⟩
        calc
          (Bfin.filter fun u ↦ G.dist (x t) u ≤ r t).card
            ≤ (Finset.univ.filter fun u ↦ u ∈ (B : Set V) ∧ G.dist q u ≤ r t).card :=
              Finset.card_le_card hsub
          _ ≤ 2 * r t + 1 := card_filter_block_ball_le hG_cac B.2 hB3 hqB (r t)
          _ ≤ b * cycleWeight b (r t) := two_mul_add_one_le_mul_cycleWeight hb (hr t)
      have hsub_all : Bfin ⊆ Finset.univ.biUnion (fun t : Fin m ↦
          Bfin.filter fun u ↦ G.dist (x t) u ≤ r t) := by
        intro u hu
        have huB : u ∈ (B : Set V) := (Finset.mem_filter.mp hu).2
        obtain ⟨t, ht⟩ := hcov B hBS u huB
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨hu, ht⟩⟩
      have hsum_ge : 3 * b ≤ b * ∑ t : Fin m, cycleWeight b (r t) := by
        calc
          3 * b ≤ Bfin.card := by rw [hBfin_card]; exact hBL
          _ ≤ (Finset.univ.biUnion fun t : Fin m ↦
                Bfin.filter fun u ↦ G.dist (x t) u ≤ r t).card := Finset.card_le_card hsub_all
          _ ≤ ∑ t : Fin m, (Bfin.filter fun u ↦ G.dist (x t) u ≤ r t).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ t : Fin m, b * cycleWeight b (r t) := Finset.sum_le_sum fun t _ ↦ hcov_ball t
          _ = b * ∑ t : Fin m, cycleWeight b (r t) := (Finset.mul_sum ..).symm
      have h3le : 3 ≤ ∑ t : Fin m, cycleWeight b (r t) :=
        Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hsum_ge) (by omega)
      omega
    · -- Induction step `k ≥ 2`: peel a leaf cycle block `B* ∈ S` with cut-vertex `p* ∈ B*`.
      have hk2 : 2 ≤ S.card := by omega
      obtain ⟨B, hBS, p, hpB, hleaf⟩ := exists_leaf_block_in_finset hG_conn S hk2
      let S' : Finset G.BlockVertex := S.erase B
      have hS'_card : S'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hBS, hScard]
      have hS'_len : ∀ C ∈ S', 3 * b ≤ (C : Set V).ncard :=
        fun C hC ↦ hSlen C (Finset.mem_of_mem_erase hC)
      have hBL : 3 * b ≤ (B : Set V).ncard := hSlen B hBS
      have hB3 : 3 ≤ (B : Set V).ncard := by omega
      -- Define `inSide v` = `¬ (∀ u ∈ B, Separates G p v u)`, equivalently `∃ u ∈ B, ¬ Separates G
      -- p v u`.
      -- Wait: even simpler! `outSide v := ∀ u ∈ B, Separates G p v u`.
      -- Note: `outSide p` holds; every `v ∈ C` (`C ∈ S'`) satisfies `outSide v`; and if `¬ outSide
      -- v`,
      -- then `Separates G p v w` for EVERY `w` with `outSide w` (and in particular every `w ∈ C`,
      -- `C ∈ S'`)!
      let outSide : V → Prop := fun v ↦ ∀ u ∈ (B : Set V), Separates G p v u
      have hout_C : ∀ C ∈ S', ∀ v ∈ (C : Set V), outSide v := by
        intro C hC v hv u huB
        exact (hleaf C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC) u huB v hv).symm
      have hsep_in_out : ∀ v w, ¬ outSide v → outSide w → Separates G p v w := by
        intro v w hvin hwout
        simp only [outSide, separates_iff, not_forall] at hvin
        obtain ⟨u, huB, qv, hqv⟩ := hvin
        rw [separates_iff]
        intro q
        by_contra hpq
        have hw := (hwout u huB).mem_support (q.reverse.append qv)
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
        exact hw.elim hpq hqv
      -- Partition `Fin m` into `Fin_in` (`¬ outSide (x t)`) and `Fin_out` (`outSide (x t)`).
      let F_in : Finset (Fin m) := Finset.univ.filter fun t ↦ ¬ outSide (x t)
      let F_out : Finset (Fin m) := Finset.univ.filter fun t ↦ outSide (x t)
      have hsum_part : ∑ t : Fin m, cycleWeight b (r t) =
          (∑ t ∈ F_out, cycleWeight b (r t)) + (∑ t ∈ F_in, cycleWeight b (r t)) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
        congr 1; ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        exact em _
      -- Helper: any subset `U ⊆ Fin m` covering at least `b + 1` vertices of `B` has weight ≥ 2!
      have hweight_ge_two : ∀ (U : Finset (Fin m)) (T : Finset V),
          (∀ u ∈ T, u ∈ (B : Set V)) → b + 1 ≤ T.card →
          (∀ u ∈ T, ∃ t ∈ U, G.dist (x t) u ≤ r t) →
          2 ≤ ∑ t ∈ U, cycleWeight b (r t) := by
        intro U T hTB hTcard hTcov
        have hcov_ball : ∀ t ∈ U,
            (T.filter fun u ↦ G.dist (x t) u ≤ r t).card ≤ b * cycleWeight b (r t) := by
          intro t _
          obtain ⟨q, hqB, hqsep⟩ := exists_unique_proj_to_block hG_conn B.2 (x t)
          have hsub : T.filter (fun u ↦ G.dist (x t) u ≤ r t) ⊆
              Finset.univ.filter (fun u ↦ u ∈ (B : Set V) ∧ G.dist q u ≤ r t) := by
            intro u hu
            rw [Finset.mem_filter] at hu ⊢
            have huB := hTB u hu.1
            have hadd := dist_eq_add_of_separates hG_conn (hqsep u huB)
            exact ⟨Finset.mem_univ _, huB, by omega⟩
          calc
            (T.filter fun u ↦ G.dist (x t) u ≤ r t).card
              ≤ (Finset.univ.filter fun u ↦ u ∈ (B : Set V) ∧ G.dist q u ≤ r t).card :=
                Finset.card_le_card hsub
            _ ≤ 2 * r t + 1 := card_filter_block_ball_le hG_cac B.2 hB3 hqB (r t)
            _ ≤ b * cycleWeight b (r t) := two_mul_add_one_le_mul_cycleWeight hb (hr t)
        have hsub_all : T ⊆ U.biUnion (fun t ↦ T.filter fun u ↦ G.dist (x t) u ≤ r t) := by
          intro u hu
          obtain ⟨t, htU, ht⟩ := hTcov u hu
          exact Finset.mem_biUnion.mpr ⟨t, htU, Finset.mem_filter.mpr ⟨hu, ht⟩⟩
        have hsum_ge : b + 1 ≤ b * ∑ t ∈ U, cycleWeight b (r t) := by
          calc
            b + 1 ≤ T.card := hTcard
            _ ≤ (U.biUnion fun t ↦ T.filter fun u ↦ G.dist (x t) u ≤ r t).card :=
                  Finset.card_le_card hsub_all
            _ ≤ ∑ t ∈ U, (T.filter fun u ↦ G.dist (x t) u ≤ r t).card := Finset.card_biUnion_le
            _ ≤ ∑ t ∈ U, b * cycleWeight b (r t) := Finset.sum_le_sum hcov_ball
            _ = b * ∑ t ∈ U, cycleWeight b (r t) := (Finset.mul_sum ..).symm
        by_contra hlt2
        have hle1 : ∑ t ∈ U, cycleWeight b (r t) ≤ 1 := by omega
        have : b * ∑ t ∈ U, cycleWeight b (r t) ≤ b * 1 := Nat.mul_le_mul_left b hle1
        omega
      -- Helper to invoke IH on a `Finset (Fin m)` (plus optional extra source).
      let F_leak : Finset (Fin m) := F_in.filter fun t ↦ G.dist (x t) p ≤ r t
      let F_out_reach : Finset (Fin m) := F_out.filter fun t ↦ G.dist (x t) p ≤ r t
      -- Case split: either `F_leak = ∅` or some `t_out ∈ F_out_reach` dominates `F_leak` at `p`,
      -- vs some `t₀ ∈ F_leak` strictly beats all `t_out ∈ F_out_reach` at `p`!
      by_cases hcaseA : F_leak = ∅ ∨
          ∃ t_out ∈ F_out_reach, ∀ t ∈ F_leak,
            r t - G.dist (x t) p ≤ r t_out - G.dist (x t_out) p
      · -- **Case A**: `F_out` alone covers all `C ∈ S'`, and `W(F_in) ≥ 2`!
        let eOut : Fin F_out.card ≃ F_out := (Fintype.equivFinOfCardEq (by simp)).symm
        have hIH := ih (k - 1) (by omega) S' hS'_card (by omega) hS'_len F_out.card
          (fun i ↦ x (eOut i).1) (fun i ↦ r (eOut i).1) (fun i ↦ hr (eOut i).1) ?_
        · have hsum_out : ∑ i : Fin F_out.card, cycleWeight b (r (eOut i).1) =
              ∑ t ∈ F_out, cycleWeight b (r t) := by
            rw [← Finset.sum_attach F_out (fun t ↦ cycleWeight b (r t))]
            exact Fintype.sum_equiv eOut _ _ fun _ ↦ rfl
          -- Show `W(F_in) ≥ 2` using `A* = B \ B(p, b - 1)`.
          let Bfin : Finset V := Finset.univ.filter (· ∈ (B : Set V))
          let Astar : Finset V := Bfin.filter fun u ↦ b ≤ G.dist p u
          have hAstar_card : b + 1 ≤ Astar.card := by
            have hBcard : 3 * b ≤ Bfin.card := by
              rw [← Set.ncard_coe_finset]
              have heq : (Bfin : Set V) = (B : Set V) := by ext u; simp [Bfin]
              rw [heq]; exact hBL
            have hball : (Bfin.filter fun u ↦ G.dist p u ≤ b - 1).card ≤ 2 * (b - 1) + 1 := by
              have hsub : Bfin.filter (fun u ↦ G.dist p u ≤ b - 1) ⊆
                  Finset.univ.filter (fun u ↦ u ∈ (B : Set V) ∧ G.dist p u ≤ b - 1) := by
                intro u hu
                rw [Finset.mem_filter] at hu ⊢
                exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu.1).2, hu.2⟩
              exact (Finset.card_le_card hsub).trans
                (card_filter_block_ball_le hG_cac B.2 hB3 hpB (b - 1))
            have hdisj : Disjoint Astar (Bfin.filter fun u ↦ G.dist p u ≤ b - 1) :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
            have hunion : Astar ∪ (Bfin.filter fun u ↦ G.dist p u ≤ b - 1) = Bfin := by
              ext u
              simp only [Finset.mem_union, Astar, Finset.mem_filter]
              by_cases hu : u ∈ Bfin <;> simp [hu]
              omega
            have hsum_c := Finset.card_union_of_disjoint hdisj
            rw [hunion] at hsum_c
            omega
          have hFin_ge2 : 2 ≤ ∑ t ∈ F_in, cycleWeight b (r t) := by
            refine hweight_ge_two F_in Astar
              (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2)
              hAstar_card (fun u hu ↦ ?_)
            have huB : u ∈ (B : Set V) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have hdu : b ≤ G.dist p u := (Finset.mem_filter.mp hu).2
            obtain ⟨t, ht⟩ := hcov B hBS u huB
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hout ↦ ?_⟩, ht⟩
            have hadd := dist_eq_add_of_separates hG_conn (hout u huB)
            have hrt := hr t
            omega
          rw [hsum_part, ← hsum_out]
          omega
        · -- `F_out` covers every `C ∈ S'`.
          intro C hCS' v hvC
          obtain ⟨t, ht⟩ := hcov C (Finset.mem_of_mem_erase hCS') v hvC
          by_cases htout : outSide (x t)
          · exact ⟨eOut.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htout⟩⟩,
            by simpa using ht⟩
          · have hsep := hsep_in_out (x t) v htout (hout_C C hCS' v hvC)
            have hadd := dist_eq_add_of_separates hG_conn hsep
            have htleak : t ∈ F_leak :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htout⟩, by omega⟩
            rcases hcaseA with hemp | ⟨t_out, ht_out_mem, hdom⟩
            · exact absurd htleak (hemp ▸ Finset.notMem_empty t)
            · have ht_out_F : t_out ∈ F_out := (Finset.mem_filter.mp ht_out_mem).1
              have hle_dom := hdom t htleak
              have htri := hG_conn.dist_triangle (u := x t_out) (v := p) (w := v)
              refine ⟨eOut.symm ⟨t_out, ht_out_F⟩, ?_⟩
              have hreach_out : G.dist (x t_out) p ≤ r t_out := (Finset.mem_filter.mp ht_out_mem).2
              simp only [Equiv.apply_symm_apply]
              omega
      · -- **Case B**: `F_leak` is nonempty, pick `t₀ ∈ F_leak` maximizing `R* = r t - d(x t, p)`!
        push Not at hcaseA
        obtain ⟨hne_leak', hbeat⟩ := hcaseA
        obtain ⟨t₀, ht₀_leak, ht₀_max⟩ :=
          F_leak.exists_max_image (fun t ↦ r t - G.dist (x t) p) hne_leak'
        set Rstar := r t₀ - G.dist (x t₀) p
        have ht₀_in : t₀ ∈ F_in := (Finset.mem_filter.mp ht₀_leak).1
        have ht₀_reach : G.dist (x t₀) p ≤ r t₀ := (Finset.mem_filter.mp ht₀_leak).2
        have hRstar_le : Rstar ≤ r t₀ := Nat.sub_le _ _
        have hRstar_bound : Rstar ≤ b - 1 := le_trans hRstar_le (hr t₀)
        -- Every `t_out ∈ F_out_reach` has strictly smaller remaining radius at `p` than `Rstar`!
        have hout_lt : ∀ t ∈ F_out_reach, r t - G.dist (x t) p < Rstar := by
          intro t ht
          obtain ⟨t', ht'_leak, ht'_gt⟩ := hbeat t ht
          have hle := ht₀_max t' ht'_leak
          omega
        -- IH on `F_out ∪ {(p, Rstar)}` covering `S'`:
        let eOut : Fin F_out.card ≃ F_out := (Fintype.equivFinOfCardEq (by simp)).symm
        let x' : Fin (F_out.card + 1) → V := fun i ↦
          if h : i.val < F_out.card then x (eOut ⟨i.val, h⟩).1 else p
        let r' : Fin (F_out.card + 1) → ℕ := fun i ↦
          if h : i.val < F_out.card then r (eOut ⟨i.val, h⟩).1 else Rstar
        have hr' : ∀ i, r' i ≤ b - 1 := by
          intro i
          dsimp only [r']
          split_ifs
          · exact hr _
          · exact hRstar_bound
        have hIH := ih (k - 1) (by omega) S' hS'_card (by omega) hS'_len (F_out.card + 1)
          x' r' hr' ?_
        · have hsum_x' : ∑ i : Fin (F_out.card + 1), cycleWeight b (r' i) =
              (∑ t ∈ F_out, cycleWeight b (r t)) + cycleWeight b Rstar := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · simp only [r', Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
              rw [← Finset.sum_attach F_out (fun t ↦ cycleWeight b (r t))]
              exact Fintype.sum_equiv eOut _ _ fun _ ↦ rfl
            · simp [r']
          -- Claim B2 & B3: `F_out ∪ {t₀}` covers at most `|B(x t₀, r t₀) ∩ B| ≤ 2 * b - 1` vertices
          -- of `B`, so `F_in \ {t₀}` covers at least `b + 1` vertices of `B`, hence has weight `≥
          -- 2`!
          let Bfin : Finset V := Finset.univ.filter (· ∈ (B : Set V))
          let T_rem : Finset V := Bfin.filter fun u ↦ r t₀ < G.dist (x t₀) u
          have hT_card : b + 1 ≤ T_rem.card := by
            have hBcard : 3 * b ≤ Bfin.card := by
              rw [← Set.ncard_coe_finset]
              have heq : (Bfin : Set V) = (B : Set V) := by ext u; simp [Bfin]
              rw [heq]; exact hBL
            obtain ⟨q₀, hq₀B, hq₀sep⟩ := exists_unique_proj_to_block hG_conn B.2 (x t₀)
            have hball : (Bfin.filter fun u ↦ G.dist (x t₀) u ≤ r t₀).card ≤ 2 * r t₀ + 1 := by
              have hsub : Bfin.filter (fun u ↦ G.dist (x t₀) u ≤ r t₀) ⊆
                  Finset.univ.filter (fun u ↦ u ∈ (B : Set V) ∧ G.dist q₀ u ≤ r t₀) := by
                intro u hu
                rw [Finset.mem_filter] at hu ⊢
                have huB : u ∈ (B : Set V) := (Finset.mem_filter.mp hu.1).2
                have hadd := dist_eq_add_of_separates hG_conn (hq₀sep u huB)
                exact ⟨Finset.mem_univ _, huB, by omega⟩
              exact (Finset.card_le_card hsub).trans
                (card_filter_block_ball_le hG_cac B.2 hB3 hq₀B (r t₀))
            have hdisj : Disjoint T_rem (Bfin.filter fun u ↦ G.dist (x t₀) u ≤ r t₀) :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
            have hunion : T_rem ∪ (Bfin.filter fun u ↦ G.dist (x t₀) u ≤ r t₀) = Bfin := by
              ext u
              simp only [Finset.mem_union, T_rem, Finset.mem_filter]
              by_cases hu : u ∈ Bfin <;> simp [hu]
              omega
            have hsum_c := Finset.card_union_of_disjoint hdisj
            rw [hunion] at hsum_c
            have hrt₀ := hr t₀
            omega
          have hFin_erase_ge2 : 2 ≤ ∑ t ∈ F_in.erase t₀, cycleWeight b (r t) := by
            refine hweight_ge_two (F_in.erase t₀) T_rem
              (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2) hT_card
              (fun u hu ↦ ?_)
            have huB : u ∈ (B : Set V) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have hfar_t₀ : r t₀ < G.dist (x t₀) u := (Finset.mem_filter.mp hu).2
            obtain ⟨t, ht⟩ := hcov B hBS u huB
            have hne_t₀ : t ≠ t₀ := fun h ↦ by subst h; omega
            have ht_in : t ∈ F_in := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun hout ↦ ?_⟩
              -- `t ∈ F_out` covering `u ∈ B` implies `x t₀` also covers `u`!
              have hadd := dist_eq_add_of_separates hG_conn (hout u huB)
              have ht_out_r : t ∈ F_out_reach :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, by omega⟩
              have hlt := hout_lt t ht_out_r
              have htri := hG_conn.dist_triangle (u := x t₀) (v := p) (w := u)
              omega
            exact ⟨t, Finset.mem_erase.mpr ⟨hne_t₀, ht_in⟩, ht⟩
          have hsplit_in : ∑ t ∈ F_in, cycleWeight b (r t) =
              cycleWeight b (r t₀) + ∑ t ∈ F_in.erase t₀, cycleWeight b (r t) :=
            (Finset.add_sum_erase F_in (fun t ↦ cycleWeight b (r t)) ht₀_in).symm
          have hmono : cycleWeight b Rstar ≤ cycleWeight b (r t₀) := cycleWeight_mono hRstar_le
          rw [hsum_part, hsplit_in]
          rw [hsum_x'] at hIH
          omega
        · -- `F_out ∪ {(p, Rstar)}` covers every `C ∈ S'`.
          intro C hCS' v hvC
          obtain ⟨t, ht⟩ := hcov C (Finset.mem_of_mem_erase hCS') v hvC
          by_cases htout : outSide (x t)
          · let j := eOut.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htout⟩⟩
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            simp only [x', r', j.isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply, j]
            exact ht
          · have hsep := hsep_in_out (x t) v htout (hout_C C hCS' v hvC)
            have hadd := dist_eq_add_of_separates hG_conn hsep
            have htleak : t ∈ F_leak :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htout⟩, by omega⟩
            have hle := ht₀_max t htleak
            refine ⟨⟨F_out.card, by omega⟩, ?_⟩
            simp only [x', r', lt_self_iff_false, ↓reduceDIte]
            omega

/-- **Lemma 4 (`\label{lemma4}`, `main.tex:317-326`)**:
In a finite connected cactus graph `G`, if there are at least `⌊0.75 * b⌋ + 1` distinct cycle
blocks each of length at least `3 * b` (`b ≥ 1`), then `b < G.burningNumber`. (In particular, this
holds whenever there are `⌈0.75 * b⌉ + 1` or more than `0.75 * b` such cycles.) -/
theorem lt_burningNumber_of_cycles_ge_three_mul [Fintype V] {G : SimpleGraph V}
    (hG_conn : G.Connected) (hG_cac : IsCactus G) {b : ℕ} (hb : 1 ≤ b)
    (S : Finset G.BlockVertex) (hcard : 3 * b / 4 + 1 ≤ S.card)
    (hSlen : ∀ B ∈ S, 3 * b ≤ (B : Set V).ncard) :
    b < G.burningNumber := by
  have hne : Nonempty V := hG_conn.nonempty
  by_contra hle
  push Not at hle
  obtain ⟨x, hx⟩ := G.burningNumber_le_iff.mp hle
  rw [SimpleGraph.Connected.isBurningSeq_iff hG_conn] at hx
  have hwt := two_mul_card_add_one_le_sum_cycleWeight hG_conn hG_cac hb S.card S rfl
    (by omega) hSlen b x (fun t ↦ b - 1 - t.val) (fun _ ↦ by omega)
    (fun _ _ u _ ↦ hx u)
  rw [sum_cycleWeight_range b] at hwt
  omega

end Lemma4

end Papers.arxiv_2307_08505
