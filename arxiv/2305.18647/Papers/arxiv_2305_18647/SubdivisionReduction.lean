module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18647.MaxEdgeWeight

/-!
# MST Rescaling and Edge-Subdivision Reduction

This module formalizes the rescaling and minimum-spanning-tree edge-subdivision stage of the
Section 3.2 reduction lemma of Greg Bodwin (`arXiv:2305.18647`). Given any connected non-forest
weighted graph `(H₀, w₀)` on `[Fintype V₀]`, rescaling weights so `mstWeight = |V₀| - 1` and
subdividing each MST edge `e` into `⌈w₁(e)⌉` equal-weight edges of weight `w₁(e) / ⌈w₁(e)⌉ ≤ 1`
yields a connected non-forest graph `(H₁, w_sub)` on `3 ≤ |V₁| ≤ 2 * |V₀| - 2` vertices with
spanning tree `T₁`, `H₀.weightedGirth w₀ ≤ H₁.weightedGirth w_sub` (via MST cut–cycle optimality),
and total edge weight `(|V₀| - 1) * H₀.selfLightness w₀`, under standard Lean axioms.

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 3.2
(`\label{sec:utmst}`, lines 478–493, "Reduction to Unit-Weight $\mathrm{MST}$").
-/

public section

namespace Papers.arxiv_2305_18647

universe u
open SimpleGraph
open scoped BigOperators

/-- Any finite non-acyclic simple graph has at least `3` vertices. -/
theorem card_ge_three_of_not_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.IsAcyclic) : 3 ≤ Fintype.card V := by
  classical
  have ⟨u, c, hc⟩ : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    by_contra! hall; exact hG fun {u} c hc ↦ hall u c hc
  have hlen := c.length_support
  have htail : c.support.tail.length = c.length := by
    cases hs : c.support with
    | nil => exact absurd hs c.support_ne_nil
    | cons _ _ => simp [hs] at hlen ⊢; omega
  have hle := hc.support_nodup.length_le_card; have h3 := hc.three_le_length; omega

/-! ### Part 1: MST cut–cycle optimality and cycle-degree helpers -/

private lemma split_closed_walk_of_nodup_mem_edges {U : Type*} {G : SimpleGraph U} {e₀ : Sym2 U}
    {u₀ : U} (C : G.Walk u₀ u₀) (hnd : C.edges.Nodup) (hmem : e₀ ∈ C.edges) :
    ∃ (a b : U) (r : G.Walk b a),
      G.Adj a b ∧ s(a, b) = e₀ ∧ e₀ ∉ r.edges ∧ ∀ f ∈ r.edges, f ∈ C.edges := by
  have hsplit : ∀ {x y : U} (p : G.Walk x y), p.edges.Nodup → e₀ ∈ p.edges →
      ∃ (a b : U) (hadj : G.Adj a b) (p₁ : G.Walk x a) (p₂ : G.Walk b y),
        s(a, b) = e₀ ∧ e₀ ∉ p₁.edges ∧ e₀ ∉ p₂.edges ∧
        ∀ f, f ∈ p₁.edges ∨ f ∈ p₂.edges → f ∈ p.edges := by
    intro x y p hp hm; induction p with
    | nil => simp at hm
    | cons hxz p' ih =>
      rw [Walk.edges_cons, List.nodup_cons] at hp
      rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ hm) with rfl | hm'
      · exact ⟨_, _, hxz, .nil, p', rfl, by simp, hp.1,
          fun f hf ↦ List.mem_cons_of_mem _ (hf.resolve_left (by simp))⟩
      · obtain ⟨a, b, hadj, p₁, p₂, rfl, hn1, hn2, hsub⟩ := ih hp.2 hm'
        refine ⟨a, b, hadj, .cons hxz p₁, p₂, rfl, ?_, hn2, fun f hf ↦ ?_⟩
        · rw [Walk.edges_cons, List.mem_cons, not_or]; exact ⟨fun heq ↦ hp.1 (heq ▸ hm'), hn1⟩
        · rcases hf with hf1 | hf2
          · rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ hf1) with rfl | hf1'
            · rw [Walk.edges_cons]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub f (Or.inl hf1'))
          · exact List.mem_cons_of_mem _ (hsub f (Or.inr hf2))
  obtain ⟨a, b, hadj, p₁, p₂, rfl, hn1, hn2, hsub⟩ := hsplit C hnd hmem
  refine ⟨a, b, p₂.append p₁, hadj, rfl, ?_, fun f hf ↦ ?_⟩
  · rw [Walk.edges_append, List.mem_append, not_or]; exact ⟨hn2, hn1⟩
  · rw [Walk.edges_append, List.mem_append] at hf; exact hsub f hf.symm

private lemma exists_mem_edges_notMem_mst_eq_maxEdgeWeight {V₀ : Type*} [Finite V₀]
    {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ} (hw₁ : H₀.IsPosEdgeWeight w₁)
    {T₀ : Finset (Sym2 V₀)} (hT₀ : H₀.IsSpanningTree (T₀ : Set (Sym2 V₀)))
    (hopt : ∀ T' : Finset (Sym2 V₀), H₀.IsSpanningTree (T' : Set (Sym2 V₀)) →
      ∑ e ∈ T₀, sym2EdgeWeight w₁ e ≤ ∑ e ∈ T', sym2EdgeWeight w₁ e)
    {u₀ : V₀} {C₀ : H₀.Walk u₀ u₀} (hC₀ : C₀.IsCycle) :
    ∃ f ∈ C₀.edges, f ∉ T₀ ∧ sym2EdgeWeight w₁ f = Walk.maxEdgeWeight w₁ C₀ := by
  classical
  let _ : Fintype V₀ := Fintype.ofFinite V₀
  obtain ⟨e_max, he_max, heq_max⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw₁.symm
    (fun _ _ h ↦ hw₁.nonneg h) hC₀.not_nil
  by_cases heT : e_max ∈ T₀
  · obtain ⟨a, b, r, -, rfl, hnot_r, hsub_r⟩ :=
      split_closed_walk_of_nodup_mem_edges C₀ hC₀.isTrail.edges_nodup he_max
    let KT := fromEdgeSet (T₀ : Set (Sym2 V₀))
    have hedgeKT : KT.edgeSet = (T₀ : Set (Sym2 V₀)) := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun _ he ↦ H₀.not_isDiag_of_mem_edgeSet (hT₀.1 he)
    have hadjKT : KT.Adj a b := by rw [← mem_edgeSet, hedgeKT]; exact heT
    have hbr : KT.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT₀.2.isAcyclic hadjKT
    obtain ⟨d, hd_mem, hd1, hd2⟩ := r.reverse.exists_boundary_dart (KT.edgeSide a b)
      (Finset.mem_coe.mpr (self_mem_edgeSide KT a b))
      (fun hb ↦ hbr.notMem_edgeSide (Finset.mem_coe.mp hb))
    let f : Sym2 V₀ := d.edge
    have hf_rev : f ∈ r.reverse.edges := List.mem_map_of_mem hd_mem
    have hf_r : f ∈ r.edges := by rwa [Walk.edges_reverse, List.mem_reverse] at hf_rev
    have hf_C₀ : f ∈ C₀.edges := hsub_r f hf_r
    have hcr : f.Crosses (KT.edgeSide a b) := Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)
    have hf_notT : f ∉ T₀ := fun hfT ↦ hnot_r
      (((hT₀.2.mem_and_crosses_edgeSide_iff_eq hadjKT
        (hedgeKT.symm ▸ Finset.mem_coe.mpr hfT)).mp hcr) ▸ hf_r)
    have hcut :=
      (spanning_tree_min_cost_iff_cut_optimality (sym2EdgeWeight w₁) hT₀.1 hT₀.2).mp hopt
    exact ⟨f, hf_C₀, hf_notT, le_antisymm (Walk.le_maxEdgeWeight_of_mem_edges hw₁.symm hf_C₀)
      (heq_max ▸ hcut heT f (C₀.edges_subset_edgeSet hf_C₀) hcr)⟩
  · exact ⟨e_max, he_max, heT, heq_max⟩

private lemma mem_support_of_mem_edges_of_mem {U : Type*} {G : SimpleGraph U} {a b v : U}
    {p : G.Walk a b} {g : Sym2 U} (hg : g ∈ p.edges) (hv : v ∈ g) : v ∈ p.support := by
  induction p with
  | nil => simp at hg
  | cons _ q ih =>
    rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ hg) with rfl | hg'
    · rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ q.start_mem_support
    · exact List.mem_cons_of_mem _ (ih hg')

private lemma exists_two_incident_edges_of_isCycle {U : Type*} {G : SimpleGraph U} {u v : U}
    {C : G.Walk u u} (hC : C.IsCycle) (hv : v ∈ C.support) :
    ∃ g₁ g₂ : Sym2 U, g₁ ∈ C.edges ∧ g₂ ∈ C.edges ∧ g₁ ≠ g₂ ∧ v ∈ g₁ ∧ v ∈ g₂ := by
  classical
  set C' := C.rotate v hv; have hC' : C'.IsCycle := hC.rotate hv
  have hperm := (C.rotate_edges v hv).perm
  cases hC'_eq : C' with
  | nil => exact absurd (hC'_eq ▸ Walk.Nil.nil) hC'.not_nil
  | @cons _ z₁ _ h₁ q =>
    have hlen3 : 3 ≤ (Walk.cons h₁ q).length := hC'_eq ▸ hC'.three_le_length
    have hq_nnil : ¬ q.Nil := by intro hn; cases hn; simp at hlen3
    cases hrev : q.reverse with
    | nil =>
      have h0 : q.length = 0 := by simpa [Walk.length_reverse] using congrArg Walk.length hrev
      exact absurd (Walk.length_eq_zero_iff.mp h0) hq_nnil
    | @cons _ z₂ _ h₂ r =>
      have hm₂_rev : s(v, z₂) ∈ q.reverse.edges := by simp [hrev]
      have hm₂ : s(v, z₂) ∈ q.edges := by rwa [Walk.edges_reverse, List.mem_reverse] at hm₂_rev
      have hnd := List.nodup_cons.mp (Walk.edges_cons _ _ ▸ (hC'_eq ▸ hC').isTrail.edges_nodup)
      have hm₁' : s(v, z₁) ∈ C'.edges := by rw [hC'_eq, Walk.edges_cons]; exact List.mem_cons_self
      have hm₂' : s(v, z₂) ∈ C'.edges := by
        rw [hC'_eq, Walk.edges_cons]; exact List.mem_cons_of_mem _ hm₂
      exact ⟨s(v, z₁), s(v, z₂), hperm.mem_iff.mp hm₁', hperm.mem_iff.mp hm₂',
        fun heq ↦ hnd.1 (heq ▸ hm₂), Sym2.mem_mk_left v z₁, Sym2.mem_mk_left v z₂⟩

/-! ### Part 2: Simultaneous MST edge-subdivision carrier and walk contraction -/

section Subdivision
variable {V₀ : Type*}

private noncomputable def subCount (w₁ : V₀ → V₀ → ℝ) (e : Sym2 V₀) : ℕ :=
  max 1 ⌈sym2EdgeWeight w₁ e⌉₊
private lemma one_le_subCount (w₁ : V₀ → V₀ → ℝ) (e : Sym2 V₀) : 1 ≤ subCount w₁ e :=
  le_max_left 1 _
private abbrev SubVert (w₁ : V₀ → V₀ → ℝ) (T₀ : Finset (Sym2 V₀)) : Type _ :=
  V₀ ⊕ Σ e : ↥T₀, Fin (subCount w₁ e.val - 1)

private noncomputable def subPathVert (w₁ : V₀ → V₀ → ℝ) {T₀ : Finset (Sym2 V₀)} (e : ↥T₀)
    (i : Fin (subCount w₁ e.val + 1)) : SubVert w₁ T₀ :=
  if h0 : i.val = 0 then Sum.inl e.val.out.1
  else if hi : i.val < subCount w₁ e.val then Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩
  else Sum.inl e.val.out.2

private noncomputable def subEdge (w₁ : V₀ → V₀ → ℝ) {T₀ : Finset (Sym2 V₀)} (e : ↥T₀)
    (j : Fin (subCount w₁ e.val)) : Sym2 (SubVert w₁ T₀) :=
  s(subPathVert w₁ e j.castSucc, subPathVert w₁ e j.succ)
private noncomputable def lastSubEdge (w₁ : V₀ → V₀ → ℝ) {T₀ : Finset (Sym2 V₀)}
    (e : ↥T₀) : Sym2 (SubVert w₁ T₀) :=
  subEdge w₁ e ⟨subCount w₁ e.val - 1, by have := one_le_subCount w₁ e.val; omega⟩

private noncomputable def projSubVert {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)} :
    SubVert w₁ T₀ → V₀
  | Sum.inl u => u
  | Sum.inr p => p.1.val.out.1

private noncomputable def subWeight (w₁ : V₀ → V₀ → ℝ) {T₀ : Finset (Sym2 V₀)} :
    SubVert w₁ T₀ → SubVert w₁ T₀ → ℝ
  | Sum.inl u, Sum.inl v => w₁ u v
  | Sum.inl _, Sum.inr p | Sum.inr p, Sum.inl _ =>
      sym2EdgeWeight w₁ p.1.val / (subCount w₁ p.1.val : ℝ)
  | Sum.inr p, Sum.inr q =>
      (sym2EdgeWeight w₁ p.1.val / (subCount w₁ p.1.val : ℝ) +
        sym2EdgeWeight w₁ q.1.val / (subCount w₁ q.1.val : ℝ)) / 2

private lemma subCount_eq_ceil {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ}
    (hw₁ : H₀.IsPosEdgeWeight w₁) {e : Sym2 V₀} (he : e ∈ H₀.edgeSet) :
    subCount w₁ e = ⌈sym2EdgeWeight w₁ e⌉₊ :=
  max_eq_right (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hw₁.sym2EdgeWeight_pos he)))

private lemma subPathVert_eq_inr_iff {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)}
    (e e' : ↥T₀) (i : Fin (subCount w₁ e.val + 1)) (k : Fin (subCount w₁ e'.val - 1)) :
    subPathVert w₁ e i = Sum.inr ⟨e', k⟩ ↔ e = e' ∧ i.val = k.val + 1 := by
  dsimp [subPathVert]; split_ifs with h0 hlt
  · simp [h0]
  · simp only [Sum.inr.injEq, Sigma.mk.inj_iff]; refine ⟨fun ⟨he, hk⟩ ↦ ?_, fun ⟨he, hi⟩ ↦ ?_⟩
    · subst he; obtain rfl := eq_of_heq hk; exact ⟨rfl, by simp; omega⟩
    · subst he; exact ⟨rfl, heq_of_eq (Fin.ext (by simp; omega))⟩
  · refine ⟨fun h ↦ by simp at h, fun ⟨he, hi⟩ ↦ ?_⟩; subst he; omega

private lemma inr_mem_subEdge_iff {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)}
    (e e' : ↥T₀) (j : Fin (subCount w₁ e.val)) (k : Fin (subCount w₁ e'.val - 1)) :
    (Sum.inr ⟨e', k⟩ : SubVert w₁ T₀) ∈ subEdge w₁ e j ↔
      e = e' ∧ (j.val = k.val + 1 ∨ j.val = k.val) := by
  rw [subEdge, Sym2.mem_iff]
  simp only [eq_comm (a := (Sum.inr ⟨e', k⟩ : SubVert w₁ T₀)), subPathVert_eq_inr_iff,
    Fin.val_castSucc, Fin.val_succ, Nat.add_right_cancel_iff]; tauto

private lemma subPathVert_injective {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ}
    {T₀ : Finset (Sym2 V₀)} (hT₀ : (T₀ : Set (Sym2 V₀)) ⊆ H₀.edgeSet) (e : ↥T₀) :
    Function.Injective (subPathVert w₁ e) := by
  have hmem : s(e.val.out.1, e.val.out.2) ∈ H₀.edgeSet :=
    (Sym2.mk_fst_out_snd_out e.val).symm ▸ hT₀ e.2
  have hne : e.val.out.1 ≠ e.val.out.2 := (H₀.mem_edgeSet.mp hmem).ne
  intro i₁ i₂ heq; dsimp [subPathVert] at heq; have hm := one_le_subCount w₁ e.val
  split_ifs at heq with h0₁ hlt₁ h0₂ hlt₂ h0₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
    Sigma.mk.inj_iff, heq_eq_eq, Fin.ext_iff, true_and] at heq <;>
    first | exact Fin.ext (by omega) | exact (hne heq).elim | exact (hne heq.symm).elim

private lemma subEdge_eq_inl_iff {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)}
    (e : ↥T₀) (j : Fin (subCount w₁ e.val)) (u v : V₀) :
    subEdge w₁ e j = s(Sum.inl u, Sum.inl v) ↔
      subCount w₁ e.val = 1 ∧ j.val = 0 ∧ e.val = s(u, v) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hj, he⟩ ↦ ?_⟩
  · have hm : subCount w₁ e.val = 1 := by
      by_contra hne1
      have h2 : 2 ≤ subCount w₁ e.val := by have := one_le_subCount w₁ e.val; omega
      let kv : ℕ := if j.val = 0 then 0 else j.val - 1
      let k : Fin (subCount w₁ e.val - 1) := ⟨kv, by dsimp [kv]; split_ifs <;> omega⟩
      have hmem : (Sum.inr ⟨e, k⟩ : SubVert w₁ T₀) ∈ subEdge w₁ e j :=
        (inr_mem_subEdge_iff _ _ _ _).mpr ⟨rfl, by dsimp [k, kv]; split_ifs <;> omega⟩
      rw [heq, Sym2.mem_iff] at hmem; simp at hmem
    have hj : j.val = 0 := by omega
    have hL : subPathVert w₁ e j.castSucc = Sum.inl e.val.out.1 := by simp [subPathVert, hj]
    have hR : subPathVert w₁ e j.succ = Sum.inl e.val.out.2 := by simp [subPathVert, hj, hm]
    rw [subEdge, hL, hR, Sym2.eq_iff] at heq
    exact ⟨hm, hj, by rw [← Sym2.mk_fst_out_snd_out e.val, Sym2.eq_iff]; simpa using heq⟩
  · have hL : subPathVert w₁ e j.castSucc = Sum.inl e.val.out.1 := by simp [subPathVert, hj]
    have hR : subPathVert w₁ e j.succ = Sum.inl e.val.out.2 := by simp [subPathVert, hj, hm]
    rw [subEdge, hL, hR]
    rcases Sym2.eq_iff.mp ((Sym2.mk_fst_out_snd_out e.val).trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      <;> simp [Sym2.eq_swap]

private lemma subEdge_injective {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ}
    {T₀ : Finset (Sym2 V₀)} (hT₀ : (T₀ : Set (Sym2 V₀)) ⊆ H₀.edgeSet) :
    Function.Injective (fun p : Σ e : ↥T₀, Fin (subCount w₁ e.val) ↦ subEdge w₁ p.1 p.2) := by
  rintro ⟨e₁, j₁⟩ ⟨e₂, j₂⟩ heq; dsimp only at heq
  have he : e₁ = e₂ := by
    by_cases hm₁ : subCount w₁ e₁.val = 1
    · have h1 : subEdge w₁ e₁ j₁ = s(Sum.inl e₁.val.out.1, Sum.inl e₁.val.out.2) :=
        (subEdge_eq_inl_iff e₁ j₁ _ _).mpr ⟨hm₁, by omega, (Sym2.mk_fst_out_snd_out e₁.val).symm⟩
      rw [h1, eq_comm] at heq
      exact Subtype.ext (((subEdge_eq_inl_iff e₂ j₂ _ _).mp heq).2.2.trans
        (Sym2.mk_fst_out_snd_out e₁.val)).symm
    · have h2 : 2 ≤ subCount w₁ e₁.val := by have := one_le_subCount w₁ e₁.val; omega
      let kv : ℕ := if j₁.val = 0 then 0 else j₁.val - 1
      let k : Fin (subCount w₁ e₁.val - 1) := ⟨kv, by dsimp [kv]; split_ifs <;> omega⟩
      have hmem : (Sum.inr ⟨e₁, k⟩ : SubVert w₁ T₀) ∈ subEdge w₁ e₁ j₁ :=
        (inr_mem_subEdge_iff _ _ _ _).mpr ⟨rfl, by dsimp [k, kv]; split_ifs <;> omega⟩
      rw [heq, inr_mem_subEdge_iff] at hmem; exact hmem.1.symm
  subst he; rw [subEdge, subEdge, Sym2.eq_iff] at heq
  have hinj := subPathVert_injective (w₁ := w₁) hT₀ e₁
  rcases heq with ⟨hL, _⟩ | ⟨hLR, hRL⟩
  · have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val (hinj hL)); subst hj; rfl
  · have h1 := congrArg Fin.val (hinj hLR); have h2 := congrArg Fin.val (hinj hRL)
    simp at h1 h2; omega

private lemma subEdge_inj_right {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ}
    {T₀ : Finset (Sym2 V₀)} (hT₀ : (T₀ : Set (Sym2 V₀)) ⊆ H₀.edgeSet) (e : ↥T₀) :
    Function.Injective (subEdge w₁ e) := fun j₁ j₂ h ↦
  eq_of_heq (Sigma.mk.inj_iff.mp (subEdge_injective hT₀ (a₁ := ⟨e, j₁⟩) (a₂ := ⟨e, j₂⟩) h)).2

private lemma projSubVert_subPathVert {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)} (e : ↥T₀)
    (i : Fin (subCount w₁ e.val + 1)) : projSubVert (subPathVert w₁ e i) =
      if i.val < subCount w₁ e.val then e.val.out.1 else e.val.out.2 := by
  have := one_le_subCount w₁ e.val; dsimp [subPathVert, projSubVert]
  split_ifs <;> first | rfl | omega

private lemma map_projSubVert_subEdge {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)} (e : ↥T₀)
    (j : Fin (subCount w₁ e.val)) : (subEdge w₁ e j).map projSubVert =
      if j.val + 1 < subCount w₁ e.val then s(e.val.out.1, e.val.out.1) else e.val := by
  rw [subEdge]
  change s(projSubVert (subPathVert w₁ e j.castSucc), projSubVert (subPathVert w₁ e j.succ)) = _
  rw [projSubVert_subPathVert, projSubVert_subPathVert]
  simp only [Fin.val_castSucc, Fin.val_succ, j.isLt, ↓reduceIte]
  split_ifs with hlt
  · rfl
  · exact Sym2.mk_fst_out_snd_out e.val

private lemma map_projSubVert_lastSubEdge {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)}
    (e : ↥T₀) : (lastSubEdge w₁ e).map projSubVert = e.val := by
  have := one_le_subCount w₁ e.val; dsimp [lastSubEdge]; rw [map_projSubVert_subEdge]; dsimp only
  split_ifs <;> first | rfl | omega

private lemma subWeight_symm {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ}
    (hw₁ : H₀.IsPosEdgeWeight w₁) {T₀ : Finset (Sym2 V₀)}
    (x y : SubVert w₁ T₀) : subWeight w₁ x y = subWeight w₁ y x := by
  cases x <;> cases y <;> simp [subWeight, hw₁.symm, add_comm]

private lemma sym2EdgeWeight_subWeight_subEdge {H₀ : SimpleGraph V₀} {w₁ : V₀ → V₀ → ℝ}
    (hw₁ : H₀.IsPosEdgeWeight w₁) {T₀ : Finset (Sym2 V₀)}
    (e : ↥T₀) (j : Fin (subCount w₁ e.val)) :
    sym2EdgeWeight (subWeight w₁) (subEdge w₁ e j) =
      sym2EdgeWeight w₁ e.val / (subCount w₁ e.val : ℝ) := by
  rw [subEdge, SimpleGraph.sym2EdgeWeight_mk (subWeight_symm hw₁)]
  by_cases h0 : j.val = 0
  · have hL : subPathVert w₁ e j.castSucc = Sum.inl e.val.out.1 := by
      dsimp [subPathVert]; simp [h0]
    rw [hL]; by_cases h1 : 1 < subCount w₁ e.val
    · have hR : subPathVert w₁ e j.succ = Sum.inr ⟨e, ⟨0, by omega⟩⟩ := by
        dsimp [subPathVert]; simp [h0, h1]
      rw [hR]; rfl
    · have hm1 : subCount w₁ e.val = 1 := by have := one_le_subCount w₁ e.val; omega
      have hR : subPathVert w₁ e j.succ = Sum.inl e.val.out.2 := by
        dsimp [subPathVert]; simp [h0, hm1]
      rw [hR, hm1, Nat.cast_one, div_one]; rfl
  · have hL : subPathVert w₁ e j.castSucc = Sum.inr ⟨e, ⟨j.val - 1, by omega⟩⟩ := by
      dsimp [subPathVert]; simp [h0, j.isLt]
    rw [hL]; by_cases h1 : j.val + 1 < subCount w₁ e.val
    · have hR : subPathVert w₁ e j.succ = Sum.inr ⟨e, ⟨j.val, by omega⟩⟩ := by
        dsimp [subPathVert]; simp [h1]
      rw [hR]; dsimp [subWeight]; ring
    · have hR : subPathVert w₁ e j.succ = Sum.inl e.val.out.2 := by
        dsimp [subPathVert]; simp [h1]
      rw [hR]; rfl

private noncomputable def contractWalk {H₀ : SimpleGraph V₀} [DecidableRel H₀.Adj]
    {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)} {H₁ : SimpleGraph (SubVert w₁ T₀)}
    (hproj : ∀ ⦃x y : SubVert w₁ T₀⦄, H₁.Adj x y →
      H₀.Adj (projSubVert x) (projSubVert y) ∨ projSubVert x = projSubVert y) :
    ∀ {a b : SubVert w₁ T₀}, H₁.Walk a b → H₀.Walk (projSubVert a) (projSubVert b)
  | _, _, .nil => .nil
  | a, _, @Walk.cons _ _ _ z _ haz q =>
    if h : H₀.Adj (projSubVert a) (projSubVert z) then Walk.cons h (contractWalk hproj q)
    else (contractWalk hproj q).copy ((hproj haz).resolve_left h).symm rfl

private lemma edges_contractWalk [DecidableEq V₀] {H₀ : SimpleGraph V₀} [DecidableRel H₀.Adj]
    {w₁ : V₀ → V₀ → ℝ} {T₀ : Finset (Sym2 V₀)} {H₁ : SimpleGraph (SubVert w₁ T₀)}
    (hproj : ∀ ⦃x y : SubVert w₁ T₀⦄, H₁.Adj x y →
      H₀.Adj (projSubVert x) (projSubVert y) ∨ projSubVert x = projSubVert y) :
    ∀ {a b : SubVert w₁ T₀} (p : H₁.Walk a b),
      (contractWalk hproj p).edges =
        (p.edges.filter (fun g ↦ decide (¬ (g.map projSubVert).IsDiag))).map
          (Sym2.map projSubVert)
  | _, _, .nil => rfl
  | a, _, @Walk.cons _ _ _ z _ haz q => by
    change (if h : H₀.Adj (projSubVert a) (projSubVert z) then
      Walk.cons h (contractWalk hproj q)
    else (contractWalk hproj q).copy ((hproj haz).resolve_left h).symm rfl).edges = _
    split_ifs with h
    · have hne : decide (¬ (s(a, z).map projSubVert).IsDiag) = true := by
        change decide (¬ s(projSubVert a, projSubVert z).IsDiag) = true; simp [h.ne]
      simp only [Walk.edges_cons, List.filter_cons, hne, ↓reduceIte, List.map_cons,
        edges_contractWalk hproj q]; rfl
    · have heq : decide (¬ (s(a, z).map projSubVert).IsDiag) = false := by
        change decide (¬ s(projSubVert a, projSubVert z).IsDiag) = false
        simp [(hproj haz).resolve_left h]
      simp only [Walk.edges_copy, Walk.edges_cons, List.filter_cons, heq, Bool.false_eq_true,
        ↓reduceIte, edges_contractWalk hproj q]

end Subdivision

/-! ### Part 3: Rescaling and subdividing MST edges (`exists_subdividedMST_reduction`) -/

/-- **MST-edge subdivision reduction**: given a connected non-forest graph `(H₀, w₀)` on
`[Fintype V₀]`, rescaling `w₀` so `mstWeight = |V₀| - 1` and subdividing each MST edge `e` into
`⌈w₁(e)⌉` equal-weight edges produces a connected non-forest graph `(H₁, w_sub)` on a finite
vertex type `V₁` (`3 ≤ |V₁| ≤ 2 * |V₀| - 2`) with a spanning tree `T₁` whose edges all have
weight `≤ 1`, `H₀.weightedGirth w₀ ≤ H₁.weightedGirth w_sub`, and total edge weight
`(|V₀| - 1) * H₀.selfLightness w₀`. -/
theorem exists_subdividedMST_reduction {V₀ : Type u} [Fintype V₀] {H₀ : SimpleGraph V₀}
    (hconn₀ : H₀.Connected) (hacyc₀ : ¬ H₀.IsAcyclic) {w₀ : V₀ → V₀ → ℝ}
    (hw₀ : H₀.IsPosEdgeWeight w₀) :
    ∃ (V₁ : Type u) (_ : Fintype V₁) (H₁ : SimpleGraph V₁) (w_sub : V₁ → V₁ → ℝ)
      (T₁ : Finset (Sym2 V₁)),
      3 ≤ Fintype.card V₁ ∧ Fintype.card V₁ ≤ 2 * Fintype.card V₀ - 2 ∧
      ¬ H₁.IsAcyclic ∧ H₁.IsPosEdgeWeight w_sub ∧
      H₁.IsSpanningTree (T₁ : Set (Sym2 V₁)) ∧
      (∀ e ∈ T₁, sym2EdgeWeight w_sub e ≤ 1) ∧
      H₀.weightedGirth w₀ ≤ H₁.weightedGirth w_sub ∧
      ((Fintype.card V₀ - 1 : ℕ) : ℝ) * H₀.selfLightness w₀ = H₁.sumEdgeWeights w_sub := by
  classical
  let n₀ := Fintype.card V₀; have hn₀ : 3 ≤ n₀ := card_ge_three_of_not_isAcyclic hacyc₀
  have hmst₀ : 0 < H₀.mstWeight w₀ := hconn₀.mstWeight_pos hw₀ (by omega)
  obtain ⟨T₀, hT₀, hT₀_sum₀⟩ := hconn₀.exists_isSpanningTree_sum_eq_mstWeight w₀
  let α : ℝ := ((n₀ - 1 : ℕ) : ℝ) / H₀.mstWeight w₀
  have hα : 0 < α := div_pos (by exact_mod_cast (show 0 < n₀ - 1 by omega)) hmst₀
  let w₁ (x y : V₀) : ℝ := α * w₀ x y; have hw₁ : H₀.IsPosEdgeWeight w₁ := hw₀.smul hα
  have hmst₁ : H₀.mstWeight w₁ = ((n₀ - 1 : ℕ) : ℝ) := by
    dsimp [w₁, α]; rw [H₀.mstWeight_smul hα.le, div_mul_cancel₀ _ hmst₀.ne']
  have hT₀_sum₁ : ∑ e ∈ T₀, sym2EdgeWeight w₁ e = ((n₀ - 1 : ℕ) : ℝ) := by
    simp only [w₁, sym2EdgeWeight_smul, ← Finset.mul_sum, hT₀_sum₀, ← hmst₁,
      H₀.mstWeight_smul hα.le]
  have hT₀_opt : ∀ T' : Finset (Sym2 V₀), H₀.IsSpanningTree (T' : Set (Sym2 V₀)) →
      ∑ e ∈ T₀, sym2EdgeWeight w₁ e ≤ ∑ e ∈ T', sym2EdgeWeight w₁ e := fun T' hT' ↦ by
    rw [hT₀_sum₁, ← hmst₁]; exact hconn₀.mstWeight_le_of_isSpanningTree w₁ hT'
  let V₁ := SubVert w₁ T₀
  let subEmb : (Σ e : ↥T₀, Fin (subCount w₁ e.val)) ↪ Sym2 V₁ :=
    ⟨fun p ↦ subEdge w₁ p.1 p.2, subEdge_injective hT₀.1⟩
  let T₁ : Finset (Sym2 V₁) := Finset.univ.map subEmb
  let chordSet₀ : Finset (Sym2 V₀) := H₀.edgeFinset \ T₀
  let inlSym2 : Sym2 V₀ ↪ Sym2 V₁ := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let chordSet₁ : Finset (Sym2 V₁) := chordSet₀.map inlSym2
  have hdisj_TC : Disjoint T₁ chordSet₁ := by
    refine Finset.disjoint_left.mpr fun g hgT hgC ↦ ?_
    obtain ⟨⟨e, j⟩, -, rfl⟩ := Finset.mem_map.mp hgT
    obtain ⟨f, hfC, heq⟩ := Finset.mem_map.mp hgC
    induction f using Sym2.ind with | _ u v =>
    exact (Finset.mem_sdiff.mp hfC).2 (((subEdge_eq_inl_iff e j u v).mp heq.symm).2.2 ▸ e.2)
  have hno_diag : ∀ g ∈ T₁ ∪ chordSet₁, ¬ g.IsDiag := by
    intro g hg; rcases Finset.mem_union.mp hg with hgT | hgC
    · obtain ⟨⟨e, j⟩, -, rfl⟩ := Finset.mem_map.mp hgT
      change ¬ s(subPathVert w₁ e j.castSucc, subPathVert w₁ e j.succ).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun heq ↦ (by simp [Fin.ext_iff] : j.castSucc ≠ j.succ)
        (subPathVert_injective hT₀.1 e heq)
    · obtain ⟨f, hfC, rfl⟩ := Finset.mem_map.mp hgC; induction f using Sym2.ind with | _ u v =>
      change ¬ s((Sum.inl u : V₁), Sum.inl v).IsDiag
      simp [(mem_edgeFinset.mp (Finset.mem_sdiff.mp hfC).1).ne]
  let H₁ : SimpleGraph V₁ := fromEdgeSet ((T₁ ∪ chordSet₁ : Finset (Sym2 V₁)) : Set (Sym2 V₁))
  have hedge_H₁ : H₁.edgeFinset = T₁ ∪ chordSet₁ := by
    ext g; rw [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hno_diag g h⟩⟩
  have hT₀_card : T₀.card = n₀ - 1 := hT₀.card_eq
  have hsum_lt : ∑ e : ↥T₀, (subCount w₁ e.val - 1) < n₀ - 1 := by
    have ⟨e₀, he₀⟩ : T₀.Nonempty := Finset.card_pos.mp (by omega)
    have hlt_real : ((∑ e : ↥T₀, (subCount w₁ e.val - 1) : ℕ) : ℝ) < ((n₀ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← hT₀_sum₁, ← Finset.sum_coe_sort T₀]
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨e₀, he₀⟩, Finset.mem_univ _⟩ fun e _ ↦ ?_
      have := subCount_eq_ceil hw₁ (hT₀.1 e.2); have := one_le_subCount w₁ e.val
      exact Nat.lt_ceil.mp (by omega)
    exact Nat.cast_lt.mp hlt_real
  have hcard_V₁ : Fintype.card V₁ = n₀ + ∑ e : ↥T₀, (subCount w₁ e.val - 1) := by
    dsimp [V₁, SubVert, n₀]; simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    rfl
  have hcard_bounds : 3 ≤ Fintype.card V₁ ∧ Fintype.card V₁ ≤ 2 * n₀ - 2 := by omega
  have hT₁_card : T₁.card + 1 = Fintype.card V₁ := by
    have h1 : T₁.card = ∑ e : ↥T₀, subCount w₁ e.val := by
      simp [T₁, Finset.card_map, Fintype.card_sigma]
    have h2 : ∑ e : ↥T₀, subCount w₁ e.val =
        (∑ e : ↥T₀, (subCount w₁ e.val - 1)) + T₀.card := by
      rw [show T₀.card = ∑ _e : ↥T₀, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by have := one_le_subCount w₁ e.val; omega
    omega
  have hT₁_conn : (fromEdgeSet (T₁ : Set (Sym2 V₁))).Connected := by
    let KT₁ := fromEdgeSet (T₁ : Set (Sym2 V₁))
    have hstep : ∀ (e : ↥T₀) (j : Fin (subCount w₁ e.val)),
        KT₁.Adj (subPathVert w₁ e j.castSucc) (subPathVert w₁ e j.succ) := fun e j ↦ by
      rw [fromEdgeSet_adj]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨e, j⟩, Finset.mem_univ _, rfl⟩),
        fun h ↦ (by simp [Fin.ext_iff] : j.castSucc ≠ j.succ) (subPathVert_injective hT₀.1 e h)⟩
    have hreach_path : ∀ (e : ↥T₀) (k : ℕ) (hk : k ≤ subCount w₁ e.val),
        KT₁.Reachable (Sum.inl e.val.out.1) (subPathVert w₁ e ⟨k, by omega⟩) := by
      intro e k hk; induction k with
      | zero => dsimp [subPathVert]; simp
      | succ k ih => exact (ih (by omega)).trans (hstep e ⟨k, by omega⟩).reachable
    have hreach_inl : ∀ u v : V₀, KT₁.Reachable (Sum.inl u) (Sum.inl v) := by
      intro u v; obtain ⟨p⟩ := hT₀.2.connected u v; induction p with
      | nil => exact .rfl
      | @cons a b c hab q ih =>
        refine (?_ : KT₁.Reachable (Sum.inl a) (Sum.inl b)).trans ih
        have hab' := hab; rw [fromEdgeSet_adj] at hab'
        let e : ↥T₀ := ⟨s(a, b), Finset.mem_coe.mp hab'.1⟩
        have hend : KT₁.Reachable (Sum.inl e.val.out.1) (Sum.inl e.val.out.2) := by
          have hr := hreach_path e (subCount w₁ e.val) le_rfl
          have hlast : subPathVert w₁ e ⟨subCount w₁ e.val, by omega⟩ = Sum.inl e.val.out.2 := by
            have := one_le_subCount w₁ e.val; dsimp [subPathVert]
            split_ifs <;> first | rfl | omega
          rwa [hlast] at hr
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e.val) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb]; exact hend
        · rw [← ha, ← hb]; exact hend.symm
    obtain ⟨u₀⟩ := hconn₀.nonempty
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨Sum.inl u₀⟩⟩
    have hrx : ∀ z : V₁, KT₁.Reachable (Sum.inl u₀) z := by
      rintro (u | ⟨e, k⟩)
      · exact hreach_inl u₀ u
      · refine (hreach_inl u₀ e.val.out.1).trans ?_
        have hr := hreach_path e (k.val + 1) (by omega)
        have hlt : k.val + 1 < subCount w₁ e.val := by have := k.isLt; omega
        have hmid : subPathVert w₁ e ⟨k.val + 1, by omega⟩ = Sum.inr ⟨e, k⟩ := by
          dsimp [subPathVert]; simp [hlt]
        rwa [hmid] at hr
    exact (hrx x).symm.trans (hrx y)
  have hT₁_st : H₁.IsSpanningTree (T₁ : Set (Sym2 V₁)) := by
    refine ⟨fun g hg ↦ by rw [← mem_edgeFinset, hedge_H₁]; exact Finset.mem_union_left _ hg, ?_⟩
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hedgeT₁ : (fromEdgeSet (T₁ : Set (Sym2 V₁))).edgeSet = (T₁ : Set (Sym2 V₁)) := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun g hg ↦ hno_diag g (Finset.mem_union_left _ hg)
    rw [hedgeT₁, Set.ncard_coe_finset]; exact ⟨hT₁_conn, hT₁_card⟩
  have hH₁_nacyc : ¬ H₁.IsAcyclic := by
    have hch_ne : chordSet₀.Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
      have hTeq := Finset.Subset.antisymm (fun _ he ↦ mem_edgeFinset.mpr (hT₀.1 he)) hsub
      have htr := hT₀.2; rw [hTeq, coe_edgeFinset, fromEdgeSet_edgeSet] at htr
      exact hacyc₀ htr.isAcyclic
    have hcard_edges : Fintype.card V₁ ≤ H₁.edgeFinset.card := by
      have hc1 : 1 ≤ chordSet₁.card := Finset.card_pos.mpr hch_ne.map
      rw [hedge_H₁, Finset.card_union_of_disjoint hdisj_TC]; omega
    intro ha; have _ : Nonempty V₁ := hT₁_st.connected_graph.nonempty
    have hle := ha.ncard_edgeSet_add_one_le_card
    rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hle; omega
  let w_sub : V₁ → V₁ → ℝ := subWeight w₁
  have hw_sub : H₁.IsPosEdgeWeight w_sub := by
    refine ⟨fun x y hadj ↦ ?_, subWeight_symm hw₁⟩
    change 0 < subWeight w₁ x y; rw [← SimpleGraph.sym2EdgeWeight_mk (subWeight_symm hw₁)]
    have hmem : s(x, y) ∈ H₁.edgeFinset := H₁.mem_edgeFinset.mpr (H₁.mem_edgeSet.mpr hadj)
    rcases Finset.mem_union.mp (hedge_H₁ ▸ hmem) with hgT | hgC
    · obtain ⟨⟨e, j⟩, -, heq⟩ := Finset.mem_map.mp hgT
      change subEdge w₁ e j = s(x, y) at heq; rw [← heq, sym2EdgeWeight_subWeight_subEdge hw₁]
      exact div_pos (hw₁.sym2EdgeWeight_pos (hT₀.1 e.2))
        (by exact_mod_cast (one_le_subCount w₁ e.val))
    · obtain ⟨f, hfC, heq⟩ := Finset.mem_map.mp hgC; rw [← heq]
      induction f using Sym2.ind with | _ u v =>
      change 0 < sym2EdgeWeight (subWeight w₁) s(Sum.inl u, Sum.inl v)
      rw [SimpleGraph.sym2EdgeWeight_mk (subWeight_symm hw₁)]
      exact hw₁.pos (mem_edgeFinset.mp (Finset.mem_sdiff.mp hfC).1)
  have hw_sub_T₁ : ∀ g ∈ T₁, sym2EdgeWeight w_sub g ≤ 1 := by
    intro g hgT; obtain ⟨⟨e, j⟩, -, rfl⟩ := Finset.mem_map.mp hgT
    change sym2EdgeWeight (subWeight w₁) (subEdge w₁ e j) ≤ 1
    rw [sym2EdgeWeight_subWeight_subEdge hw₁,
      div_le_one (by exact_mod_cast (one_le_subCount w₁ e.val)), subCount_eq_ceil hw₁ (hT₀.1 e.2)]
    exact Nat.le_ceil _
  have htot_sub : H₁.sumEdgeWeights w_sub = H₀.sumEdgeWeights w₁ := by
    rw [H₁.sumEdgeWeights_eq_sum_edgeFinset, hedge_H₁, Finset.sum_union hdisj_TC,
      H₀.sumEdgeWeights_eq_sum_edgeFinset]
    have hsum_T₁ : ∑ g ∈ T₁, sym2EdgeWeight w_sub g = ∑ e ∈ T₀, sym2EdgeWeight w₁ e := by
      rw [Finset.sum_map, Fintype.sum_sigma]
      have h1 : ∀ e : ↥T₀, ∑ j : Fin (subCount w₁ e.val),
          sym2EdgeWeight w_sub (subEmb ⟨e, j⟩) = sym2EdgeWeight w₁ e.val := fun e ↦ by
        have hm_pos : (subCount w₁ e.val : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_ne_zero (by have := one_le_subCount w₁ e.val; omega)).ne'
        change ∑ j : Fin (subCount w₁ e.val),
          sym2EdgeWeight (subWeight w₁) (subEdge w₁ e j) = sym2EdgeWeight w₁ e.val
        simp [sym2EdgeWeight_subWeight_subEdge hw₁, mul_div_cancel₀ _ hm_pos]
      simp_rw [h1]; exact Finset.sum_coe_sort T₀ (sym2EdgeWeight w₁)
    have hsum_C₁ : ∑ g ∈ chordSet₁, sym2EdgeWeight w_sub g =
        ∑ f ∈ H₀.edgeFinset \ T₀, sym2EdgeWeight w₁ f := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      induction f using Sym2.ind with | _ u v =>
      change sym2EdgeWeight w_sub s(Sum.inl u, Sum.inl v) = sym2EdgeWeight w₁ s(u, v)
      rw [hw_sub.sym2EdgeWeight_mk, hw₁.sym2EdgeWeight_mk]; rfl
    rw [hsum_T₁, hsum_C₁, add_comm]
    exact Finset.sum_sdiff (fun _ he ↦ mem_edgeFinset.mpr (hT₀.1 he))
  have hproj_adj : ∀ ⦃x y : V₁⦄, H₁.Adj x y →
      H₀.Adj (projSubVert x) (projSubVert y) ∨ projSubVert x = projSubVert y := by
    intro x y hadj; have hmap : s(projSubVert x, projSubVert y) = s(x, y).map projSubVert := rfl
    have hmem : s(x, y) ∈ H₁.edgeFinset := H₁.mem_edgeFinset.mpr (H₁.mem_edgeSet.mpr hadj)
    rcases Finset.mem_union.mp (hedge_H₁ ▸ hmem) with hgT | hgC
    · obtain ⟨⟨e, j⟩, -, heq⟩ := Finset.mem_map.mp hgT
      change subEdge w₁ e j = s(x, y) at heq; have hm := map_projSubVert_subEdge e j
      rw [heq, ← hmap] at hm; split_ifs at hm with hlt
      · exact Or.inr (Sym2.mk_isDiag_iff.mp (hm ▸ Sym2.mk_isDiag_iff.mpr rfl))
      · exact Or.inl (H₀.mem_edgeSet.mp (hm ▸ hT₀.1 e.2))
    · obtain ⟨f, hfC, heq⟩ := Finset.mem_map.mp hgC; induction f using Sym2.ind with | _ u v =>
      have hm : s(x, y).map projSubVert = s(u, v) := by rw [← heq]; rfl
      exact Or.inl
        (H₀.mem_edgeSet.mp (hmap.trans hm ▸ mem_edgeFinset.mp (Finset.mem_sdiff.mp hfC).1))
  have hgirth_sub : H₀.weightedGirth w₁ ≤ H₁.weightedGirth w_sub := by
    rw [H₁.weightedGirth_def]; refine le_iInf fun u₁ ↦ le_iInf fun C₁ ↦ le_iInf fun hC₁ ↦ ?_
    have hdeg2 : ∀ (e : ↥T₀) (k : Fin (subCount w₁ e.val - 1)),
        subEdge w₁ e ⟨k.val, by omega⟩ ∈ C₁.edges ↔
          subEdge w₁ e ⟨k.val + 1, by omega⟩ ∈ C₁.edges := by
      intro e k; let v : V₁ := Sum.inr ⟨e, k⟩
      let gL := subEdge w₁ e ⟨k.val, by omega⟩; let gR := subEdge w₁ e ⟨k.val + 1, by omega⟩
      have hv_L : v ∈ gL := (inr_mem_subEdge_iff _ _ _ _).mpr ⟨rfl, Or.inr rfl⟩
      have hv_R : v ∈ gR := (inr_mem_subEdge_iff _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩
      have hinc : ∀ g ∈ H₁.edgeFinset, v ∈ g → g = gL ∨ g = gR := by
        intro g hg hv; rw [hedge_H₁] at hg; rcases Finset.mem_union.mp hg with hgT | hgC
        · obtain ⟨⟨e', j'⟩, -, rfl⟩ := Finset.mem_map.mp hgT
          obtain ⟨rfl, hj1 | hj0⟩ := (inr_mem_subEdge_iff e' e j' k).mp hv
          · exact Or.inr (congrArg (subEdge w₁ e') (Fin.ext hj1))
          · exact Or.inl (congrArg (subEdge w₁ e') (Fin.ext hj0))
        · obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp hgC; induction f using Sym2.ind with | _ a b =>
          change v ∈ s((Sum.inl a : V₁), Sum.inl b) at hv; rw [Sym2.mem_iff] at hv; simp [v] at hv
      have hboth : v ∈ C₁.support → gL ∈ C₁.edges ∧ gR ∈ C₁.edges := fun hv_supp ↦ by
        obtain ⟨g₁, g₂, hg₁, hg₂, hne, hv₁, hv₂⟩ :=
          exists_two_incident_edges_of_isCycle hC₁ hv_supp
        rcases hinc g₁ (mem_edgeFinset.mpr (C₁.edges_subset_edgeSet hg₁)) hv₁ with rfl | rfl <;>
          rcases hinc g₂ (mem_edgeFinset.mpr (C₁.edges_subset_edgeSet hg₂)) hv₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨hg₁, hg₂⟩
        · exact ⟨hg₂, hg₁⟩
        · exact (hne rfl).elim
      exact ⟨fun hL ↦ (hboth (mem_support_of_mem_edges_of_mem hL hv_L)).2,
        fun hR ↦ (hboth (mem_support_of_mem_edges_of_mem hR hv_R)).1⟩
    have hsub_iff_last : ∀ (e : ↥T₀) (j : Fin (subCount w₁ e.val)),
        subEdge w₁ e j ∈ C₁.edges ↔ lastSubEdge w₁ e ∈ C₁.edges := fun e j ↦ by
      suffices ∀ d i : ℕ, (hi : i < subCount w₁ e.val) → i + d = subCount w₁ e.val - 1 →
          (subEdge w₁ e ⟨i, hi⟩ ∈ C₁.edges ↔ lastSubEdge w₁ e ∈ C₁.edges) from
        this (subCount w₁ e.val - 1 - j.val) j.val j.isLt (by omega)
      intro d; induction d with
      | zero =>
        intro i hi hd
        have heq : (⟨i, hi⟩ : Fin (subCount w₁ e.val)) =
            ⟨subCount w₁ e.val - 1, by have := one_le_subCount w₁ e.val; omega⟩ :=
          Fin.ext (by omega)
        rw [heq]; rfl
      | succ d ih =>
        intro i hi hd; exact (hdeg2 e ⟨i, by omega⟩).trans (ih (i + 1) (by omega) (by omega))
    let W₀ := contractWalk hproj_adj C₁; have hW₀_edges := edges_contractWalk hproj_adj C₁
    let liftLast (h : Sym2 V₀) : Sym2 V₁ :=
      if he : h ∈ T₀ then lastSubEdge w₁ ⟨h, he⟩ else inlSym2 h
    have hlift_T : ∀ e : ↥T₀, liftLast e.val = lastSubEdge w₁ e := fun e ↦ by simp [liftLast, e.2]
    have hlift_notT : ∀ {h : Sym2 V₀}, h ∉ T₀ → liftLast h = inlSym2 h := fun hh ↦ by
      simp [liftLast, hh]
    have hmap_lift : ∀ h : Sym2 V₀, (liftLast h).map projSubVert = h := fun h ↦ by
      dsimp [liftLast]; split_ifs with he
      · exact map_projSubVert_lastSubEdge ⟨h, he⟩
      · induction h using Sym2.ind with | _ a b => rfl
    have heq_lift : ∀ g ∈ H₁.edgeFinset, ¬ (g.map projSubVert).IsDiag →
        g = liftLast (g.map projSubVert) := by
      intro g hg hnd; rw [hedge_H₁] at hg; rcases Finset.mem_union.mp hg with hgT | hgC
      · obtain ⟨⟨e, j⟩, -, rfl⟩ := Finset.mem_map.mp hgT
        dsimp only [subEmb, Function.Embedding.coeFn_mk] at hnd ⊢
        have hm := map_projSubVert_subEdge e j; rw [hm] at hnd ⊢
        split_ifs at hnd with hlt
        · exact (hnd (Sym2.mk_isDiag_iff.mpr rfl)).elim
        · have hj : j = ⟨subCount w₁ e.val - 1, by have := one_le_subCount w₁ e.val; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simp only [hlt, ↓reduceIte, hlift_T e]; rw [hj]; rfl
      · obtain ⟨f, hfC, rfl⟩ := Finset.mem_map.mp hgC
        have hmf : (inlSym2 f).map projSubVert = f := by
          induction f using Sym2.ind with | _ a b => rfl
        rw [hmf, hlift_notT (Finset.mem_sdiff.mp hfC).2]
    have hW₀_nodup : W₀.edges.Nodup := by
      rw [hW₀_edges]
      refine (hC₁.isTrail.edges_nodup.filter _).map_on fun g₁ hg₁ g₂ hg₂ heq ↦ ?_
      rw [List.mem_filter, decide_eq_true_eq] at hg₁ hg₂
      rw [heq_lift g₁ (mem_edgeFinset.mpr (C₁.edges_subset_edgeSet hg₁.1)) hg₁.2,
        heq_lift g₂ (mem_edgeFinset.mpr (C₁.edges_subset_edgeSet hg₂.1)) hg₂.2, heq]
    have hmem_lift : ∀ h ∈ H₀.edgeFinset, h ∈ W₀.edges ↔ liftLast h ∈ C₁.edges := fun h hh ↦ by
      rw [hW₀_edges, List.mem_map]
      refine ⟨fun ⟨g, hg_f, heq⟩ ↦ ?_, fun hmem ↦ ⟨liftLast h, ?_, hmap_lift h⟩⟩
      · rw [List.mem_filter, decide_eq_true_eq] at hg_f
        rw [← heq, ← heq_lift g (mem_edgeFinset.mpr (C₁.edges_subset_edgeSet hg_f.1)) hg_f.2]
        exact hg_f.1
      · rw [List.mem_filter, decide_eq_true_eq, hmap_lift]
        exact ⟨hmem, H₀.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hh)⟩
    have hW₀_wt : W₀.weight w₁ ≤ C₁.weight w_sub := by
      rw [← Walk.sum_map_edges_sym2EdgeWeight hw₁.symm W₀, ← List.sum_toFinset _ hW₀_nodup,
        ← hC₁.isTrail.sum_toFinset_edges_sym2EdgeWeight hw_sub.symm]
      let subEmbE (e : ↥T₀) : Fin (subCount w₁ e.val) ↪ Sym2 V₁ :=
        ⟨subEdge w₁ e, subEdge_inj_right hT₀.1 e⟩
      let fib (h : Sym2 V₀) : Finset (Sym2 V₁) :=
        if he : h ∈ T₀ then Finset.univ.map (subEmbE ⟨h, he⟩) else {inlSym2 h}
      have hfib_sum : ∀ h ∈ W₀.edges.toFinset,
          sym2EdgeWeight w₁ h = ∑ g ∈ fib h, sym2EdgeWeight w_sub g := fun h _ ↦ by
        dsimp [fib]; split_ifs with he
        · rw [Finset.sum_map]
          have hm_pos : (subCount w₁ h : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.pos_of_ne_zero (by have := one_le_subCount w₁ h; omega)).ne'
          have hc : ∀ j : Fin (subCount w₁ h), sym2EdgeWeight w_sub (subEmbE ⟨h, he⟩ j) =
              sym2EdgeWeight w₁ h / (subCount w₁ h : ℝ) :=
            sym2EdgeWeight_subWeight_subEdge hw₁ ⟨h, he⟩
          simp [hc, mul_div_cancel₀ _ hm_pos]
        · rw [Finset.sum_singleton]; induction h using Sym2.ind with | _ a b =>
          change sym2EdgeWeight w₁ s(a, b) = sym2EdgeWeight w_sub s(Sum.inl a, Sum.inl b)
          rw [hw₁.sym2EdgeWeight_mk, hw_sub.sym2EdgeWeight_mk]; rfl
      have hfib_sub : W₀.edges.toFinset.biUnion fib ⊆ C₁.edges.toFinset := fun g hg ↦ by
        obtain ⟨h, hh, hgf⟩ := Finset.mem_biUnion.mp hg
        have hhH := mem_edgeFinset.mpr (W₀.edges_subset_edgeSet (List.mem_toFinset.mp hh))
        have hlift_mem := (hmem_lift h hhH).mp (List.mem_toFinset.mp hh)
        rw [List.mem_toFinset]; dsimp [fib] at hgf; split_ifs at hgf with he
        · rw [hlift_T ⟨h, he⟩] at hlift_mem; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hgf
          exact (hsub_iff_last ⟨h, he⟩ j).mpr hlift_mem
        · rw [hlift_notT he] at hlift_mem; rwa [Finset.mem_singleton.mp hgf]
      have hfib_disj : Set.PairwiseDisjoint (↑W₀.edges.toFinset) fib := by
        intro h₁ hh₁ h₂ hh₂ hne; refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne ?_
        have hh₁H := mem_edgeFinset.mpr (W₀.edges_subset_edgeSet (List.mem_toFinset.mp hh₁))
        have hh₂H := mem_edgeFinset.mpr (W₀.edges_subset_edgeSet (List.mem_toFinset.mp hh₂))
        dsimp [fib] at hg₁ hg₂; split_ifs at hg₁ with he₁ <;> split_ifs at hg₂ with he₂
        · obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hg₁
          obtain ⟨j₂, -, heq⟩ := Finset.mem_map.mp hg₂
          exact congrArg Subtype.val (Sigma.mk.inj_iff.mp (subEdge_injective hT₀.1
            (a₁ := ⟨⟨h₁, he₁⟩, j₁⟩) (a₂ := ⟨⟨h₂, he₂⟩, j₂⟩) heq.symm)).1
        · obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hg₁; rw [Finset.mem_singleton] at hg₂
          exact (Finset.disjoint_left.mp hdisj_TC
            (Finset.mem_map.mpr ⟨⟨⟨h₁, he₁⟩, j₁⟩, Finset.mem_univ _, rfl⟩)
            (hg₂ ▸ Finset.mem_map.mpr ⟨h₂, Finset.mem_sdiff.mpr ⟨hh₂H, he₂⟩, rfl⟩)).elim
        · obtain ⟨j₂, -, heq⟩ := Finset.mem_map.mp hg₂; rw [Finset.mem_singleton] at hg₁
          exact (Finset.disjoint_left.mp hdisj_TC
            (Finset.mem_map.mpr ⟨⟨⟨h₂, he₂⟩, j₂⟩, Finset.mem_univ _, rfl⟩)
            (heq.trans hg₁ ▸ Finset.mem_map.mpr ⟨h₁, Finset.mem_sdiff.mpr ⟨hh₁H, he₁⟩, rfl⟩)).elim
        · rw [Finset.mem_singleton] at hg₁ hg₂; exact inlSym2.injective (hg₁.symm.trans hg₂)
      rw [Finset.sum_congr rfl hfib_sum, ← Finset.sum_biUnion hfib_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hfib_sub fun g hg _ ↦
        hw_sub.sym2EdgeWeight_nonneg (C₁.edges_subset_edgeSet (List.mem_toFinset.mp hg))
    obtain ⟨g_max, hg_max, heq_gmax⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw_sub.symm
      (fun _ _ h ↦ hw_sub.nonneg h) hC₁.not_nil
    have ⟨e_proj, he_proj_W₀, hgmax_le_proj⟩ : ∃ e_proj ∈ W₀.edges,
        Walk.maxEdgeWeight w_sub C₁ ≤ sym2EdgeWeight w₁ e_proj := by
      rcases Finset.mem_union.mp (hedge_H₁ ▸ mem_edgeFinset.mpr (C₁.edges_subset_edgeSet hg_max))
        with hgT | hgC
      · obtain ⟨⟨e, j⟩, -, rfl⟩ := Finset.mem_map.mp hgT
        have heH : e.val ∈ H₀.edgeFinset := mem_edgeFinset.mpr (hT₀.1 e.2)
        refine ⟨e.val, (hmem_lift e.val heH).mpr (hlift_T e ▸ (hsub_iff_last e j).mp hg_max), ?_⟩
        rw [← heq_gmax]
        change sym2EdgeWeight (subWeight w₁) (subEdge w₁ e j) ≤ sym2EdgeWeight w₁ e.val
        rw [sym2EdgeWeight_subWeight_subEdge hw₁]
        exact div_le_self (hw₁.sym2EdgeWeight_nonneg (hT₀.1 e.2))
          (by exact_mod_cast (one_le_subCount w₁ e.val))
      · obtain ⟨f, hfC, rfl⟩ := Finset.mem_map.mp hgC
        refine ⟨f, (hmem_lift f (Finset.mem_sdiff.mp hfC).1).mpr
          (hlift_notT (Finset.mem_sdiff.mp hfC).2 ▸ hg_max), ?_⟩
        rw [← heq_gmax]; induction f using Sym2.ind with | _ a b =>
        change sym2EdgeWeight w_sub s(Sum.inl a, Sum.inl b) ≤ sym2EdgeWeight w₁ s(a, b)
        rw [hw_sub.sym2EdgeWeight_mk, hw₁.sym2EdgeWeight_mk]; exact le_rfl
    have hcount1 : W₀.edges.count e_proj = 1 := by simp [hW₀_nodup.count, he_proj_W₀]
    obtain ⟨u₀, C₀, hC₀, he_C₀, hC₀_sub, hC₀_wt_le⟩ :=
      exists_isCycle_of_count_edges_eq_one W₀ hcount1
    have hC₀_wt : C₀.weight w₁ ≤ C₁.weight w_sub :=
      (hC₀_wt_le hw₁.symm fun _ _ h ↦ hw₁.nonneg h).trans hW₀_wt
    obtain ⟨f_max, hf_max_C₀, hf_max_notT, hf_max_eq⟩ :=
      exists_mem_edges_notMem_mst_eq_maxEdgeWeight hw₁ hT₀ hT₀_opt hC₀
    have hinl_fmax : inlSym2 f_max ∈ C₁.edges := by
      have hfH : f_max ∈ H₀.edgeFinset := mem_edgeFinset.mpr (C₀.edges_subset_edgeSet hf_max_C₀)
      have hmem := (hmem_lift f_max hfH).mp (hC₀_sub f_max hf_max_C₀)
      rwa [hlift_notT hf_max_notT] at hmem
    have hmax_le : Walk.maxEdgeWeight w₁ C₀ ≤ Walk.maxEdgeWeight w_sub C₁ := by
      rw [← hf_max_eq]
      have hval : sym2EdgeWeight w₁ f_max = sym2EdgeWeight w_sub (inlSym2 f_max) := by
        induction f_max using Sym2.ind with | _ a b =>
        change sym2EdgeWeight w₁ s(a, b) = sym2EdgeWeight w_sub s(Sum.inl a, Sum.inl b)
        rw [hw₁.sym2EdgeWeight_mk, hw_sub.sym2EdgeWeight_mk]; rfl
      exact hval ▸ Walk.le_maxEdgeWeight_of_mem_edges hw_sub.symm hinl_fmax
    have hmax_eq : Walk.maxEdgeWeight w₁ C₀ = Walk.maxEdgeWeight w_sub C₁ :=
      le_antisymm hmax_le
        (hgmax_le_proj.trans (Walk.le_maxEdgeWeight_of_mem_edges hw₁.symm he_C₀))
    have hmax_pos : 0 < Walk.maxEdgeWeight w_sub C₁ := Walk.maxEdgeWeight_pos hw_sub hC₁.not_nil
    have hnorm_le : Walk.normalizedWeight w₁ C₀ ≤ Walk.normalizedWeight w_sub C₁ := by
      rw [Walk.normalizedWeight_def, Walk.normalizedWeight_def, hmax_eq]
      exact div_le_div_of_nonneg_right hC₀_wt hmax_pos.le
    exact (hC₀.weightedGirth_le w₁).trans (EReal.coe_le_coe_iff.mpr hnorm_le)
  have htot_eq : ((n₀ - 1 : ℕ) : ℝ) * H₀.selfLightness w₀ = H₁.sumEdgeWeights w_sub := by
    have hl : H₀.selfLightness w₀ = H₀.selfLightness w₁ :=
      (H₀.spannerLightness_smul hα w₀ H₀).symm
    have hm_ne : H₀.mstWeight w₁ ≠ 0 := by rw [hmst₁]; exact_mod_cast (show n₀ - 1 ≠ 0 by omega)
    rw [htot_sub, hl, SimpleGraph.selfLightness_def, ← hmst₁, mul_div_cancel₀ _ hm_ne]
  exact ⟨V₁, inferInstance, H₁, w_sub, T₁, hcard_bounds.1, hcard_bounds.2, hH₁_nacyc, hw_sub,
    hT₁_st, hw_sub_T₁, (H₀.weightedGirth_smul hα w₀).symm.trans_le hgirth_sub, htot_eq⟩

end Papers.arxiv_2305_18647
