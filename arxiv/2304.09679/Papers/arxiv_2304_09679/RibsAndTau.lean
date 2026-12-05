module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Defrain, Jean-Florent Raymond,
   "Sparse graphs without long induced paths", arXiv:2304.09679,
   https://arxiv.org/abs/2304.09679, DOI: https://doi.org/10.1016/j.jctb.2023.12.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09679.Construction
public import PaperLib.Combinatorics.GraphConvexity.ChordalPaths

/-!
# Ribs, Source Separators, and the Rank Function $\tau$

This module formalizes Section 5 of Defrain–Raymond (`arXiv:2304.09679`) on $Q$-special sources,
the rank function $\tau$, separation by $X_s$, depth and $\tau$-monotonicity along edges, unique
minimum-depth nodes along walks, and the constant length bound on induced paths with constant
$\tau$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_09679.IsQSpecial`: predicate for a $Q$-special source of $B_\ell$.
- `Papers.arxiv_2304_09679.tau`: minimum rank $\tau(v)$ of a source $s$ containing $\pi(v)$
  internally in $B_\ell(s)$ (defaulting to $\ell + 1$).
- `Papers.arxiv_2304_09679.tau_le_of_isInternalInSubtree`,
  `Papers.arxiv_2304_09679.tau_eq_add_one_of_eq_or_isLeafOfSubtree`: Remark `rem:intertau`.
- `Papers.arxiv_2304_09679.sepSet_separates`: separation of $V(G_\ell(s)) \setminus \pred(s)$
  from its complement by $X_s$ (`lem:separation`).
- `Papers.arxiv_2304_09679.tau_decreasing`: edge characterization when $\tau(v) < \tau(u)$
  (`lem:tau-decreasing`).
- `Papers.arxiv_2304_09679.exists_unique_min_depth_node_of_walk`: uniqueness of the
  minimum-depth tree node visited by a walk (`lem:depth-root`).
- `Papers.arxiv_2304_09679.tauConstantBound`,
  `Papers.arxiv_2304_09679.tau_constant_bound`: constant length bound on induced paths of
  constant $\tau$ (`lem:tau-constant`).

## Source correspondence

- Section 5: `Papers.arxiv_2304_09679.IsQSpecial`,
  `Papers.arxiv_2304_09679.tau`.
- `\label{rem:intertau}`: `Papers.arxiv_2304_09679.tau_le_of_isInternalInSubtree`,
  `Papers.arxiv_2304_09679.tau_eq_add_one_of_eq_or_isLeafOfSubtree`,
  `Papers.arxiv_2304_09679.tau_eq_add_one_of_root_or_leaf`.
- `\label{lem:separation}`: `Papers.arxiv_2304_09679.sepSet_separates`,
  `Papers.arxiv_2304_09679.exists_mem_sepSet_of_isInternalInSubtree`.
- `\label{lem:tau-decreasing}`: `Papers.arxiv_2304_09679.tau_decreasing`.
- `\label{lem:depth-root}`: `Papers.arxiv_2304_09679.exists_unique_min_depth_node_of_walk`.
- `\label{lem:tau-constant}`: `Papers.arxiv_2304_09679.tauConstantBound`,
  `Papers.arxiv_2304_09679.tau_constant_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

/-! ### Private API Unpackers for Unexposed Definitions -/

private lemma IsSourceOfRank.one_le {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : 1 ≤ a :=
  (isSourceOfRank_def l s a ▸ h).1

private lemma IsSourceOfRank.le_l {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : a ≤ l :=
  (isSourceOfRank_def l s a ▸ h).2.1

private lemma IsSourceOfRank.mem {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h : IsSourceOfRank l s a) : (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l :=
  (isSourceOfRank_def l s a ▸ h).2.2

private lemma IsSourceOfRank.mk' {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (h1 : 1 ≤ a) (h2 : a ≤ l)
    (h3 : (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l) :
    IsSourceOfRank l s a :=
  (isSourceOfRank_def l s a).mpr ⟨h1, h2, h3⟩

private lemma isRibDirected_anc {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.node.Anc v.node :=
  (isRibDirected_def l u v ▸ h).1

private lemma isRibDirected_mem {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : (u.depth, v.depth) ∈ nestedIntervals l :=
  (isRibDirected_def l u v ▸ h).2.2.1

private lemma isRibDirected_slots {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) :
    (u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
      (u.slot = .clique 1 ∧ v.slot.isBPred = true) :=
  (isRibDirected_def l u v ▸ h).2.2.2

/-! ### 1. $Q$-Special Sources -/

/-- A source `s` of $B_\ell$ is *$Q$-special* if `Q` visits both a vertex of the top edge of
$K^s$ and a vertex whose tree projection is an internal node of $B_\ell(s)$. -/
def IsQSpecial (l : ℕ) {u v : BlowUpVertex (intervalHeight l)} (Q : (graph l).Walk u v)
    (s : BinNode (intervalHeight l)) : Prop :=
  IsSource l s ∧
    (∃ x ∈ Q.support, x.node = s ∧ x.slot.isTopEdge = true) ∧
    (∃ y ∈ Q.support, IsInternalInSubtree l s y.node)

/-- Definitional expansion of `IsQSpecial`. -/
theorem isQSpecial_def (l : ℕ) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (s : BinNode (intervalHeight l)) :
    IsQSpecial l Q s =
      (IsSource l s ∧
        (∃ x ∈ Q.support, x.node = s ∧ x.slot.isTopEdge = true) ∧
        (∃ y ∈ Q.support, IsInternalInSubtree l s y.node)) := by
  dsimp [IsQSpecial]

/-- Logical characterization of `IsQSpecial`. -/
@[simp]
theorem isQSpecial_iff {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    {Q : (graph l).Walk u v} {s : BinNode (intervalHeight l)} :
    IsQSpecial l Q s ↔
      IsSource l s ∧
        (∃ x ∈ Q.support, x.node = s ∧ x.slot.isTopEdge = true) ∧
        (∃ y ∈ Q.support, IsInternalInSubtree l s y.node) :=
  Iff.rfl

/-- Any source that is $Q'$-special for a subwalk `Q'` of `Q` is also $Q$-special. -/
theorem IsQSpecial.mono_subwalk {l : ℕ} {u v u' v' : BlowUpVertex (intervalHeight l)}
    {Q' : (graph l).Walk u' v'} {Q : (graph l).Walk u v} {s : BinNode (intervalHeight l)}
    (hsub : Q'.IsSubwalk Q) (hsp : IsQSpecial l Q' s) : IsQSpecial l Q s := by
  rw [isQSpecial_iff] at hsp ⊢
  rcases hsp with ⟨hs, ⟨x, hx, hxn, hxt⟩, ⟨y, hy, hyi⟩⟩
  exact ⟨hs, ⟨x, hsub.support_subset hx, hxn, hxt⟩, ⟨y, hsub.support_subset hy, hyi⟩⟩

/-- Reversing a walk preserves $Q$-speciality. -/
theorem IsQSpecial.reverse {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    {Q : (graph l).Walk u v} {s : BinNode (intervalHeight l)}
    (hsp : IsQSpecial l Q s) : IsQSpecial l Q.reverse s := by
  rw [isQSpecial_iff] at hsp ⊢
  rcases hsp with ⟨hs, ⟨x, hx, hxn, hxt⟩, ⟨y, hy, hyi⟩⟩
  exact ⟨hs, ⟨x, by simpa using hx, hxn, hxt⟩, ⟨y, by simpa using hy, hyi⟩⟩

/-- Reversing a walk preserves and reflects `IsQSpecial`. -/
theorem isQSpecial_reverse_iff {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (s : BinNode (intervalHeight l)) :
    IsQSpecial l Q.reverse s ↔ IsQSpecial l Q s :=
  ⟨fun h ↦ by simpa using h.reverse, IsQSpecial.reverse⟩

/-! ### 2. The Rank Function $\tau$ and `rem:intertau` -/

/-- Decidability of `IsSourceOfRank`. -/
instance instDecidableIsSourceOfRank (l : ℕ) (s : BinNode (intervalHeight l))
    (a : ℕ) : Decidable (IsSourceOfRank l s a) :=
  decidable_of_iff
    (1 ≤ a ∧ a ≤ l ∧ (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l)
    (by rw [isSourceOfRank_def])

/-- Decidability of `IsInternalInSubtree`. -/
instance instDecidableIsInternalInSubtree (l : ℕ)
    (s t : BinNode (intervalHeight l)) : Decidable (IsInternalInSubtree l s t) :=
  decidable_of_iff
    (s.Anc t ∧ s ≠ t ∧ t.depth < s.depth + intervalHeight (sourceRank l s) - 1)
    isInternalInSubtree_iff.symm

/-- Minimum rank $\tau(v)$ of a source `s` of $B_\ell$ such that `v.node` is an internal node of
$B_\ell(s)$, returning `l + 1` when no such source exists. -/
def tau (l : ℕ) (v : BlowUpVertex (intervalHeight l)) : ℕ :=
  let S := (Finset.Icc 1 l).filter fun a ↦
    ∃ s : BinNode (intervalHeight l), IsSourceOfRank l s a ∧ IsInternalInSubtree l s v.node
  if h : S.Nonempty then S.min' h else l + 1

/-- Definitional expansion of `tau`. -/
theorem tau_def (l : ℕ) (v : BlowUpVertex (intervalHeight l)) :
    tau l v =
      let S := (Finset.Icc 1 l).filter fun a ↦
        ∃ s : BinNode (intervalHeight l), IsSourceOfRank l s a ∧ IsInternalInSubtree l s v.node
      if h : S.Nonempty then S.min' h else l + 1 := by
  dsimp [tau]

/-- Lower bound `1 ≤ tau l v`. -/
theorem one_le_tau {l : ℕ} (hl : 1 ≤ l) {v : BlowUpVertex (intervalHeight l)} :
    1 ≤ tau l v := by
  rw [tau_def]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · omega

/-- Upper bound `tau l v ≤ l + 1`. -/
theorem tau_le_add_one {l : ℕ} {v : BlowUpVertex (intervalHeight l)} :
    tau l v ≤ l + 1 := by
  rw [tau_def]
  dsimp only
  split_ifs with h
  · have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
    omega
  · exact le_rfl

/-- Characterization of `tau l v ≤ l`. -/
theorem tau_le_l_iff {l : ℕ} {v : BlowUpVertex (intervalHeight l)} :
    tau l v ≤ l ↔
      ∃ s : BinNode (intervalHeight l), ∃ a : ℕ,
        IsSourceOfRank l s a ∧ IsInternalInSubtree l s v.node := by
  rw [tau_def]
  dsimp only
  split_ifs with h
  · refine ⟨fun _ ↦ ?_, fun _ ↦
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2⟩
    obtain ⟨s, hsr, hint⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    exact ⟨s, _, hsr, hint⟩
  · refine ⟨fun hle ↦ by omega, fun ⟨s, a, hsr, hint⟩ ↦ ?_⟩
    exfalso
    exact h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsr.one_le, hsr.le_l⟩, ⟨s, hsr, hint⟩⟩⟩

/-- When `tau l v ≤ l`, there exists a source of rank `tau l v` containing `v.node` internally. -/
theorem exists_source_tau_of_le {l : ℕ} {v : BlowUpVertex (intervalHeight l)}
    (h : tau l v ≤ l) :
    ∃ s : BinNode (intervalHeight l),
      IsSourceOfRank l s (tau l v) ∧ IsInternalInSubtree l s v.node := by
  rw [tau_def] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · omega

/-- First part of `rem:intertau`: if `v.node` is internal in $B_\ell(s)$ for a source `s` of rank
`a`, then `tau l v ≤ a`. -/
theorem tau_le_of_isInternalInSubtree {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    {v : BlowUpVertex (intervalHeight l)} (hsr : IsSourceOfRank l s a)
    (hint : IsInternalInSubtree l s v.node) : tau l v ≤ a := by
  rw [tau_def]
  dsimp only
  have ha_mem : a ∈ (Finset.Icc 1 l).filter fun b ↦
      ∃ s' : BinNode (intervalHeight l),
        IsSourceOfRank l s' b ∧ IsInternalInSubtree l s' v.node :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsr.one_le, hsr.le_l⟩, ⟨s, hsr, hint⟩⟩
  split_ifs with hne
  · exact Finset.min'_le _ a ha_mem
  · exact False.elim (hne ⟨a, ha_mem⟩)

/-- Second part of `rem:intertau`: if `s` is a source of rank `a` and `v.node = s` or `v.node` is a
leaf of $B_\ell(s)$, then `tau l v = a + 1`. -/
theorem tau_eq_add_one_of_eq_or_isLeafOfSubtree {l : ℕ} {s : BinNode (intervalHeight l)}
    {a : ℕ} {v : BlowUpVertex (intervalHeight l)} (hsr : IsSourceOfRank l s a)
    (hv : v.node = s ∨ IsLeafOfSubtree l s v.node) : tau l v = a + 1 := by
  have hsr_rank : sourceRank l s = a := sourceRank_eq_of_isSourceOfRank hsr
  have ha3 := three_le_intervalHeight hsr.one_le
  have hle : tau l v ≤ a + 1 := by
    rcases eq_or_lt_of_le hsr.le_l with rfl | hal
    · exact tau_le_add_one
    · obtain ⟨i', j', hij', hi', hj', hrank'⟩ :=
        nestedIntervals_parent_of_lt hsr.mem hsr.one_le hal rfl
      have hij'_b := nestedIntervals_bounds hij'
      have hsv : s.Anc v.node ∧ s.depth ≤ v.node.depth ∧
          v.node.depth ≤ s.depth + intervalHeight a - 1 := by
        rcases hv with heq | hleaf
        · rw [heq]
          exact ⟨BinNode.anc_refl _, le_rfl, by omega⟩
        · rw [isLeafOfSubtree_iff, hsr_rank] at hleaf
          exact ⟨hleaf.1, BinNode.depth_le_of_anc hleaf.1, by omega⟩
      have hi'_le : i' ≤ v.node.depth := by omega
      let s' : BinNode (intervalHeight l) := v.node.ancAtDepth i' hi'_le
      have hs'_dep : s'.depth = i' := BinNode.depth_ancAtDepth v.node hij'_b.1 hi'_le
      have hs'_anc : s'.Anc v.node := BinNode.ancAtDepth_anc v.node i' hi'_le
      have hs'_sr : IsSourceOfRank l s' (a + 1) := by
        refine IsSourceOfRank.mk' (by omega) (by omega) ?_
        rw [hs'_dep, ← hrank']
        exact hij'
      have hs'_rank : sourceRank l s' = a + 1 := sourceRank_eq_of_isSourceOfRank hs'_sr
      have hs'_int : IsInternalInSubtree l s' v.node := by
        rw [isInternalInSubtree_iff, hs'_rank, hs'_dep]
        refine ⟨hs'_anc, fun heq ↦ ?_, by omega⟩
        have := congrArg BinNode.depth heq
        rw [hs'_dep] at this
        omega
      exact tau_le_of_isInternalInSubtree hs'_sr hs'_int
  have hge : a + 1 ≤ tau l v := by
    by_cases htau : tau l v ≤ l
    · obtain ⟨s'', hs''_sr, hs''_int⟩ := exists_source_tau_of_le htau
      have hs''_rank : sourceRank l s'' = tau l v := sourceRank_eq_of_isSourceOfRank hs''_sr
      rw [isInternalInSubtree_iff, hs''_rank] at hs''_int
      have hb3 := three_le_intervalHeight hs''_sr.one_le
      have hs_anc : s.Anc v.node := by
        rcases hv with heq | hleaf
        · rw [heq]; exact BinNode.anc_refl _
        · exact (isLeafOfSubtree_iff.mp hleaf).1
      have hs_comp : s.Anc s'' ∨ s''.Anc s := BinNode.anc_total_of_anc hs_anc hs''_int.1
      have hne_anc : ¬ s.Anc s'' := by
        intro hsa
        have hs_le : s.depth ≤ s''.depth := BinNode.depth_le_of_anc hsa
        rcases hv with heq | hleaf
        · have hv_dep : v.node.depth = s.depth := by rw [heq]
          have hlt := BinNode.depth_lt_of_anc_ne hs''_int.1 hs''_int.2.1
          omega
        · rw [isLeafOfSubtree_iff, hsr_rank] at hleaf
          have hv_lt : v.node.depth < s''.depth + intervalHeight (tau l v) - 1 := hs''_int.2.2
          rw [hleaf.2] at hv_lt
          have hs''_lt := BinNode.depth_lt_of_anc_ne hs''_int.1 hs''_int.2.1
          rw [hleaf.2] at hs''_lt
          rcases eq_or_lt_of_le hs_le with heq | hlt
          · have hr := (nestedIntervals_distinct_endpoints hsr.mem hs''_sr.mem).2.1 heq
            omega
          · exact nestedIntervals_noncrossing hsr.mem hs''_sr.mem ⟨hlt, hs''_lt, hv_lt⟩
      have hs''_s : s''.Anc s := hs_comp.resolve_left hne_anc
      have hs''_ne : s'' ≠ s := fun heq ↦ hne_anc (heq ▸ BinNode.anc_refl _)
      have hi_lt : s''.depth < s.depth := BinNode.depth_lt_of_anc_ne hs''_s hs''_ne
      have hv_ge : s.depth ≤ v.node.depth := by
        rcases hv with heq | hleaf
        · rw [heq]
        · exact BinNode.depth_le_of_anc (isLeafOfSubtree_iff.mp hleaf).1
      have hj_lt : s.depth + intervalHeight a - 1 < s''.depth + intervalHeight (tau l v) - 1 := by
        have hnot_le : ¬ s''.depth + intervalHeight (tau l v) - 1 ≤
            s.depth + intervalHeight a - 1 := by
          intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hl_eq := (nestedIntervals_distinct_endpoints hs''_sr.mem hsr.mem).2.2 heq
            omega
          · exact nestedIntervals_noncrossing hs''_sr.mem hsr.mem ⟨hi_lt, by omega, hlt⟩
        omega
      have hh_lt : intervalHeight a < intervalHeight (tau l v) := by omega
      have ha_lt : a < tau l v := by
        by_contra hnot
        have hle' : tau l v ≤ a := by omega
        exact absurd hh_lt (not_lt.mpr (intervalHeight_le_of_le hs''_sr.one_le hle'))
      omega
    · have := hsr.le_l
      omega
  omega

/-- Vertices at depth `1` (the root) or `intervalHeight l` (leaves of $B_\ell$) satisfy
`tau l v = l + 1`. -/
theorem tau_eq_add_one_of_root_or_leaf {l : ℕ} {v : BlowUpVertex (intervalHeight l)}
    (hv : v.depth = 1 ∨ v.depth = intervalHeight l) : tau l v = l + 1 := by
  by_cases hl0 : l = 0
  · subst hl0
    rw [tau_def]
    dsimp only
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      omega
    · rfl
  · have hl : 1 ≤ l := Nat.pos_of_ne_zero hl0
    have hp : 1 ≤ intervalHeight l := by have := three_le_intervalHeight hl; omega
    let r : BinNode (intervalHeight l) := BinNode.root hp
    have hr : IsSourceOfRank l r l := isSourceOfRank_root hl
    have hr_rank : sourceRank l r = l := sourceRank_root hl
    apply tau_eq_add_one_of_eq_or_isLeafOfSubtree hr
    rcases hv with h1 | hleaf
    · left
      rw [BlowUpVertex.depth_def, BinNode.depth_eq_one_iff] at h1
      exact BinNode.ext (h1.trans ((BinNode.depth_eq_one_iff r).mp (BinNode.depth_root hp)).symm)
    · right
      rw [isLeafOfSubtree_iff, hr_rank, BinNode.depth_root]
      refine ⟨BinNode.root_anc hp v.node, ?_⟩
      rw [← BlowUpVertex.depth_def, hleaf]
      omega

/-! ### 3. Separation by $X_s$ (`lem:separation`) -/

/-- No edge of $G_\ell$ connects an internal node of $B_\ell(s)$ to a vertex outside
$V(G_\ell(s)) \setminus \pred(s)$. -/
theorem no_adj_internal_to_outside {l : ℕ} {s : BinNode (intervalHeight l)} (hs : IsSource l s)
    {u v : BlowUpVertex (intervalHeight l)} (hu : IsInternalInSubtree l s u.node)
    (hv : ¬ (v ∈ subgraphVerts l s ∧ ¬ (v.node = s ∧ v.slot.isPred = true))) :
    ¬ (graph l).Adj u v := by
  intro hadj
  have hsr : IsSourceOfRank l s (sourceRank l s) := isSourceOfRank_sourceRank hs
  have ha3 := three_le_intervalHeight hsr.one_le
  rw [isInternalInSubtree_iff] at hu
  have hi_lt_u : s.depth < u.depth := by
    rw [BlowUpVertex.depth_def]
    exact BinNode.depth_lt_of_anc_ne hu.1 hu.2.1
  have hu_lt_j : u.depth < s.depth + intervalHeight (sourceRank l s) - 1 := by
    rw [BlowUpVertex.depth_def]
    exact hu.2.2
  rw [graph_adj, isRibEdge_def] at hadj
  rcases hadj with hb | (hr | hr)
  · have hb' := hb
    rw [blowUpGraph_adj] at hb
    rcases hb with ⟨hnode, _⟩ | ⟨c, hbits, _⟩ | ⟨c, hbits, _⟩
    · apply hv
      refine ⟨?_, ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, ← hnode]
        exact ⟨hu.1, hu.2.2.le⟩
      · rintro ⟨hn, _⟩
        exact hu.2.1 (hn.symm.trans hnode.symm)
    · have hv_dep : v.depth = u.depth + 1 := by
        rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
          hbits, List.length_cons]
      have huv_anc : u.node.Anc v.node := by
        rw [BinNode.anc_def]
        exact ⟨[c], by simp [hbits]⟩
      have hsv_anc : s.Anc v.node := BinNode.anc_trans hu.1 huv_anc
      have hsv_ne : s ≠ v.node := fun h ↦ by
        have := congrArg BinNode.depth h
        rw [← BlowUpVertex.depth_def] at this
        omega
      apply hv
      refine ⟨?_, fun ⟨hn, _⟩ ↦ hsv_ne hn.symm⟩
      rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff]
      refine ⟨hsv_anc, ?_⟩
      rw [← BlowUpVertex.depth_def]
      omega
    · have hvu_dep : v.depth < u.depth := by
        rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
          hbits, List.length_cons]
        omega
      have hvu_anc : v.node.Anc u.node := by
        rw [BinNode.anc_def]
        exact ⟨[c], by simp [hbits]⟩
      have hvs_anc : s.Anc v.node := by
        rcases BinNode.anc_total_of_anc hu.1 hvu_anc with h | h
        · exact h
        · by_cases hvs : v.node = s
          · exact hvs ▸ BinNode.anc_refl _
          · exfalso
            have hlt : v.depth < s.depth := by
              rw [BlowUpVertex.depth_def]
              exact BinNode.depth_lt_of_anc_ne h hvs
            have hdep_eq : v.depth + 1 = u.depth := by
              rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def,
                BinNode.depth_def, hbits, List.length_cons]
            omega
      have hv_in : v ∈ subgraphVerts l s := by
        rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff]
        refine ⟨hvs_anc, ?_⟩
        rw [← BlowUpVertex.depth_def]
        omega
      have hv_pred : v.node = s ∧ v.slot.isPred = true := by
        by_contra hnp
        exact hv ⟨hv_in, hnp⟩
      have hb_symm : (blowUpGraph (intervalHeight l)).Adj v u := hb'.symm
      have hv_cl := (blowUpGraph_adj_of_depth_lt hb_symm hvu_dep).2.2.1
      cases hslot : v.slot <;> simp [hslot] at hv_cl hv_pred
  · have hrib := isRibDirected_depth_le hr
    have hsv_anc : s.Anc v.node := BinNode.anc_trans hu.1 (isRibDirected_anc hr)
    have hsv_ne : s ≠ v.node := fun h ↦ by
      have := congrArg BinNode.depth h
      rw [← BlowUpVertex.depth_def] at this
      omega
    have hv_gt : s.depth + intervalHeight (sourceRank l s) - 1 < v.depth := by
      by_contra hle
      apply hv
      refine ⟨?_, fun ⟨hn, _⟩ ↦ hsv_ne hn.symm⟩
      rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff]
      refine ⟨hsv_anc, ?_⟩
      rw [← BlowUpVertex.depth_def]
      omega
    exact nestedIntervals_noncrossing hsr.mem (isRibDirected_mem hr) ⟨hi_lt_u, hu_lt_j, hv_gt⟩
  · have hrib := isRibDirected_depth_le hr
    have hvu_anc : v.node.Anc u.node := isRibDirected_anc hr
    have hv_cl : v.slot.isClique = true := by
      rcases isRibDirected_slots hr with ⟨h0, _⟩ | ⟨h1, _⟩
      · simp [h0]
      · simp [h1]
    rcases BinNode.anc_total_of_anc hu.1 hvu_anc with hsv | hvs
    · apply hv
      refine ⟨?_, fun ⟨_, hp⟩ ↦ ?_⟩
      · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff]
        refine ⟨hsv, ?_⟩
        rw [← BlowUpVertex.depth_def]
        omega
      · cases hslot : v.slot <;> simp [hslot] at hv_cl hp
    · have hvs_ne : v.node ≠ s := by
        intro heq
        apply hv
        refine ⟨?_, fun ⟨_, hp⟩ ↦ ?_⟩
        · rw [mem_subgraphVerts_iff, mem_subtreeNodes_iff, heq]
          exact ⟨BinNode.anc_refl _, by omega⟩
        · cases hslot : v.slot <;> simp [hslot] at hv_cl hp
      have hv_lt_s : v.depth < s.depth := by
        rw [BlowUpVertex.depth_def]
        exact BinNode.depth_lt_of_anc_ne hvs hvs_ne
      exact nestedIntervals_noncrossing (isRibDirected_mem hr) hsr.mem ⟨hv_lt_s, hi_lt_u, hu_lt_j⟩

/-- Separation lemma (`lem:separation`): for any source `s` of $B_\ell$, the set `sepSet l s`
separates $V(G_\ell(s)) \setminus \pred(s)$ from its complement in $G_\ell$. -/
theorem sepSet_separates {l : ℕ} {s : BinNode (intervalHeight l)} (hs : IsSource l s)
    {u v : BlowUpVertex (intervalHeight l)}
    (hu : u ∈ subgraphVerts l s ∧ ¬ (u.node = s ∧ u.slot.isPred = true))
    (hv : ¬ (v ∈ subgraphVerts l s ∧ ¬ (v.node = s ∧ v.slot.isPred = true)))
    (q : (graph l).Walk u v) : ∃ w ∈ q.support, w ∈ sepSet l s := by
  induction q with
  | nil => exact False.elim (hv hu)
  | @cons a b c hadj q' ih =>
    rcases (mem_subgraphVerts_sdiff_pred_iff hs).mp hu with ha_sep | ha_int
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, ha_sep⟩
    · by_cases hb : b ∈ subgraphVerts l s ∧ ¬ (b.node = s ∧ b.slot.isPred = true)
      · obtain ⟨w, hw_mem, hw_sep⟩ := ih hb hv
        exact ⟨w, List.mem_cons_of_mem a hw_mem, hw_sep⟩
      · exact False.elim (no_adj_internal_to_outside hs ha_int hb hadj)

/-- Any walk from a vertex projecting to an internal node of $B_\ell(s)$ to a vertex not
projecting to an internal node of $B_\ell(s)$ must visit `sepSet l s`. -/
theorem exists_mem_sepSet_of_isInternalInSubtree {l : ℕ} {s : BinNode (intervalHeight l)}
    (hs : IsSource l s) {u v : BlowUpVertex (intervalHeight l)}
    (hu : IsInternalInSubtree l s u.node) (hv : ¬ IsInternalInSubtree l s v.node)
    (q : (graph l).Walk u v) : ∃ w ∈ q.support, w ∈ sepSet l s := by
  have hu' : u ∈ subgraphVerts l s ∧ ¬ (u.node = s ∧ u.slot.isPred = true) :=
    (mem_subgraphVerts_sdiff_pred_iff hs).mpr (Or.inr hu)
  by_cases hv' : v ∈ subgraphVerts l s ∧ ¬ (v.node = s ∧ v.slot.isPred = true)
  · rcases (mem_subgraphVerts_sdiff_pred_iff hs).mp hv' with hv_sep | hv_int
    · exact ⟨v, q.end_mem_support, hv_sep⟩
    · exact False.elim (hv hv_int)
  · exact sepSet_separates hs hu' hv' q

/-! ### 4. $\tau$-Decreasing Edges (`lem:tau-decreasing`) -/

/-- Edge characterization when $\tau$ drops strictly (`lem:tau-decreasing`): if `uv` is an edge
of $G_\ell$ with $\tau(v) < \tau(u)$, then `uv` is a tree edge (`¬ isRibEdge l u v`) and
$\tau(u) = \tau(v) + 1$; moreover, if $\depth(u) \le \depth(v)$, then $\pi(u)$ is a source and
$u \in V(K^{\pi(u)})$. -/
theorem tau_decreasing {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hadj : (graph l).Adj u v) (hlt : tau l v < tau l u) :
    ¬ isRibEdge l u v ∧ tau l u = tau l v + 1 ∧
      (u.depth ≤ v.depth → IsSource l u.node ∧ u.slot.isClique = true) := by
  have htau_u_le : tau l u ≤ l + 1 := tau_le_add_one
  have htau_v_le : tau l v ≤ l := by omega
  obtain ⟨s, hsr, hv_int⟩ := exists_source_tau_of_le htau_v_le
  have hs : IsSource l s := isSource_iff_exists_isSourceOfRank.mpr ⟨_, hsr⟩
  have hsr_rank : sourceRank l s = tau l v := sourceRank_eq_of_isSourceOfRank hsr
  have hu_not_int : ¬ IsInternalInSubtree l s u.node := fun hu_int ↦ by
    have := tau_le_of_isInternalInSubtree hsr hu_int
    omega
  obtain ⟨w, hw_mem, hw_sep⟩ :=
    exists_mem_sepSet_of_isInternalInSubtree hs hv_int hu_not_int hadj.symm.toWalk
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hw_mem
  have hv_not_sep : v ∉ sepSet l s := by
    rw [mem_sepSet_iff, isLeafOfSubtree_iff, hsr_rank]
    rw [isInternalInSubtree_iff, hsr_rank] at hv_int
    rintro (⟨hns, _⟩ | ⟨_, hdep⟩)
    · exact hv_int.2.1 hns.symm
    · exact (Nat.ne_of_lt hv_int.2.2) hdep
  have hu_sep : u ∈ sepSet l s := by
    rcases hw_mem with rfl | rfl
    · exact False.elim (hv_not_sep hw_sep)
    · exact hw_sep
  rw [mem_sepSet_iff] at hu_sep
  have htau_eq : tau l u = tau l v + 1 :=
    tau_eq_add_one_of_eq_or_isLeafOfSubtree hsr (hu_sep.imp And.left id)
  have hnot_rib : ¬ isRibEdge l u v := by
    rw [isRibEdge_def]
    rw [isInternalInSubtree_iff, hsr_rank] at hv_int
    rintro (hr | hr)
    · have hrib_dep := isRibDirected_depth_le hr
      rcases hu_sep with ⟨hns, _⟩ | hleaf
      · have hmem : (s.depth, v.depth) ∈ nestedIntervals l := by
          have h1 := isRibDirected_mem hr
          rwa [BlowUpVertex.depth_def u, hns] at h1
        have heq : v.depth = s.depth + intervalHeight (tau l v) - 1 := hsr.target_eq hmem
        rw [BlowUpVertex.depth_def] at heq
        omega
      · rw [isLeafOfSubtree_iff, hsr_rank] at hleaf
        rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, hleaf.2] at hrib_dep
        omega
    · have hrib_dep := isRibDirected_depth_le hr
      rcases hu_sep with ⟨hns, _⟩ | hleaf
      · rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, hns] at hrib_dep
        have hlt_s := BinNode.depth_lt_of_anc_ne hv_int.1 hv_int.2.1
        omega
      · rw [isLeafOfSubtree_iff, hsr_rank] at hleaf
        have hmem : (v.depth, s.depth + intervalHeight (tau l v) - 1) ∈ nestedIntervals l := by
          have h1 := isRibDirected_mem hr
          rwa [BlowUpVertex.depth_def u, hleaf.2] at h1
        have heq : v.depth = s.depth :=
          (nestedIntervals_distinct_endpoints hmem hsr.mem).2.2 rfl
        rw [BlowUpVertex.depth_def] at heq
        have hlt_s := BinNode.depth_lt_of_anc_ne hv_int.1 hv_int.2.1
        omega
  refine ⟨hnot_rib, htau_eq, fun hdep ↦ ?_⟩
  rcases hu_sep with ⟨hns, hcl⟩ | hleaf
  · exact ⟨hns ▸ hs, hcl⟩
  · exfalso
    rw [isLeafOfSubtree_iff, hsr_rank] at hleaf
    rw [isInternalInSubtree_iff, hsr_rank] at hv_int
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, hleaf.2] at hdep
    omega

/-! ### 5. Unique Minimum-Depth Node Along a Walk (`lem:depth-root`) -/

/-- Every walk in $G_\ell$ has a unique tree node `t` of minimum depth among the projections of its
vertices (`lem:depth-root`). -/
theorem exists_unique_min_depth_node_of_walk {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (q : (graph l).Walk u v) :
    ∃! t : BinNode (intervalHeight l),
      (∃ x ∈ q.support, x.node = t) ∧ ∀ y ∈ q.support, t.depth ≤ y.depth := by
  obtain ⟨m, hm_mem, hm_min⟩ :=
    q.support.toFinset.exists_min_image (fun x : BlowUpVertex (intervalHeight l) ↦ x.depth)
      ⟨u, List.mem_toFinset.mpr q.start_mem_support⟩
  have hm : m ∈ q.support := List.mem_toFinset.mp hm_mem
  have hm_le : ∀ y ∈ q.support, m.node.depth ≤ y.depth := fun y hy ↦ by
    rw [← BlowUpVertex.depth_def]
    exact hm_min y (List.mem_toFinset.mpr hy)
  refine ⟨m.node, ⟨⟨m, hm, rfl⟩, hm_le⟩, fun t' ⟨⟨x, hx, hxt⟩, ht'_le⟩ ↦ ?_⟩
  have hdeq : t'.depth = m.node.depth := by
    have h1 : m.node.depth ≤ t'.depth := by
      rw [← hxt, ← BlowUpVertex.depth_def x]
      exact hm_le x hx
    have h2 : t'.depth ≤ m.node.depth := by
      rw [← BlowUpVertex.depth_def m]
      exact ht'_le m hm
    omega
  let d := m.node.depth
  have hd1 : 1 ≤ d := m.node.depth_bounds.1
  have hq_ge : ∀ w ∈ q.support, d ≤ w.node.depth := fun w hw ↦ by
    rw [← BlowUpVertex.depth_def]
    exact hm_le w hw
  have hanc_m : u.node.ancAtDepth d (hq_ge u q.start_mem_support) =
      m.node.ancAtDepth d (hq_ge m hm) :=
    walk_ancAtDepth_eq_of_depth_ge (fun w : BlowUpVertex (intervalHeight l) ↦ w.node)
      (fun _ _ h ↦ anc_comparable_of_graph_adj h) hd1 (q.takeUntil m hm)
      (fun w hw ↦ hq_ge w ((q.isSubwalk_takeUntil hm).support_subset hw))
      (hq_ge u q.start_mem_support) (hq_ge m hm)
  have hanc_x : u.node.ancAtDepth d (hq_ge u q.start_mem_support) =
      x.node.ancAtDepth d (hq_ge x hx) :=
    walk_ancAtDepth_eq_of_depth_ge (fun w : BlowUpVertex (intervalHeight l) ↦ w.node)
      (fun _ _ h ↦ anc_comparable_of_graph_adj h) hd1 (q.takeUntil x hx)
      (fun w hw ↦ hq_ge w ((q.isSubwalk_takeUntil hx).support_subset hw))
      (hq_ge u q.start_mem_support) (hq_ge x hx)
  have hm_eq : m.node.ancAtDepth d (hq_ge m hm) = m.node :=
    BinNode.eq_of_anc_of_depth_eq
      (BinNode.ancAtDepth_anc m.node d (hq_ge m hm)) (BinNode.anc_refl m.node)
      (BinNode.depth_ancAtDepth m.node hd1 (hq_ge m hm))
  have hx_eq : x.node.ancAtDepth d (hq_ge x hx) = t' := by
    subst hxt
    exact BinNode.eq_of_anc_of_depth_eq
      (BinNode.ancAtDepth_anc x.node d (hq_ge x hx)) (BinNode.anc_refl x.node)
      ((BinNode.depth_ancAtDepth x.node hd1 (hq_ge x hx)).trans hdeq.symm)
  exact hx_eq.symm.trans (hanc_x.symm.trans (hanc_m.trans hm_eq))

/-! ### 6. Bounded Length of Constant-$\tau$ Induced Paths (`lem:tau-constant`) -/

/-- Explicit upper bound `210` on the number of vertices of any induced path in $G_\ell$ along which
$\tau$ is constant (`lem:tau-constant`). -/
def tauConstantBound : ℕ := 210

/-- Definitional equality `tauConstantBound = 210`. -/
theorem tauConstantBound_def : tauConstantBound = 210 := by
  dsimp [tauConstantBound]

private lemma card_image_filter_not_le_of_chain {V β : Type*} [DecidableEq β]
    (adj : V → V → Prop) (C : V → Prop) [DecidablePred C] (comp : V → β)
    (L : List V) (hL : L.IsChain adj)
    (hconst : ∀ x ∈ L, ∀ y ∈ L, adj x y → ¬ C x → ¬ C y → comp x = comp y) :
    ((L.filter fun x ↦ ! decide (C x)).map comp).toFinset.card ≤
      (L.filter fun x ↦ decide (C x)).length + 1 := by
  match L with
  | [] => simp
  | [a] =>
    by_cases ha : C a <;> simp [ha]
  | a :: b :: t =>
    rw [List.isChain_cons_cons] at hL
    have ih_bt := card_image_filter_not_le_of_chain adj C comp (b :: t) hL.2
      fun x hx y hy hxy hnx hny ↦
        hconst x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy hnx hny
    by_cases ha : C a
    · have ha_d : decide (C a) = true := decide_eq_true ha
      have ha_nd : (! decide (C a)) ≠ true := by simp [ha_d]
      rw [List.filter_cons_of_pos (p := fun x ↦ decide (C x)) ha_d,
        List.filter_cons_of_neg (p := fun x ↦ ! decide (C x)) ha_nd, List.length_cons]
      omega
    · have ha_d : decide (C a) ≠ true := by simp [ha]
      have ha_nd : (! decide (C a)) = true := by simp [ha]
      by_cases hb : C b
      · have hb_d : decide (C b) = true := decide_eq_true hb
        have hb_nd : (! decide (C b)) ≠ true := by simp [hb_d]
        have ih_t := card_image_filter_not_le_of_chain adj C comp t hL.2.tail
          fun x hx y hy hxy hnx hny ↦
            hconst x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
              y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy)) hxy hnx hny
        rw [List.filter_cons_of_neg (p := fun x ↦ decide (C x)) ha_d,
          List.filter_cons_of_pos (p := fun x ↦ decide (C x)) hb_d, List.length_cons]
        rw [List.filter_cons_of_pos (p := fun x ↦ ! decide (C x)) ha_nd,
          List.filter_cons_of_neg (p := fun x ↦ ! decide (C x)) hb_nd,
          List.map_cons, List.toFinset_cons]
        have hcard := Finset.card_insert_le (comp a)
          ((t.filter fun x ↦ ! decide (C x)).map comp).toFinset
        omega
      · have hb_d : decide (C b) ≠ true := by simp [hb]
        have hb_nd : (! decide (C b)) = true := by simp [hb]
        have hcomp_eq : comp a = comp b := hconst a (by simp) b (by simp) hL.1 ha hb
        have hb_mem : comp b ∈
            ((b :: t).filter fun x ↦ ! decide (C x)).map comp := by
          rw [List.filter_cons_of_pos (p := fun x ↦ ! decide (C x)) hb_nd]
          simp
        have hmem_a : comp a ∈
            (((b :: t).filter fun x ↦ ! decide (C x)).map comp).toFinset := by
          rw [hcomp_eq, List.mem_toFinset]
          exact hb_mem
        rw [List.filter_cons_of_neg (p := fun x ↦ decide (C x)) ha_d,
          List.filter_cons_of_pos (p := fun x ↦ ! decide (C x)) ha_nd,
          List.map_cons, List.toFinset_cons, Finset.insert_eq_of_mem hmem_a]
        exact ih_bt
termination_by L.length

private noncomputable def someFinset {α : Type*} [DecidableEq α] (S : Finset (Option α)) :
    Finset α :=
  S.biUnion fun o ↦ o.elim ∅ singleton

private lemma card_someFinset_le {α : Type*} [DecidableEq α] (S : Finset (Option α)) :
    (someFinset S).card ≤ S.card := by
  calc
    (someFinset S).card ≤ ∑ o ∈ S, (o.elim (∅ : Finset α) singleton).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _o ∈ S, 1 := Finset.sum_le_sum fun o _ ↦ by cases o <;> simp
    _ = S.card := by simp

private lemma mem_someFinset {α : Type*} [DecidableEq α] {S : Finset (Option α)} {x : α} :
    x ∈ someFinset S ↔ some x ∈ S := by
  simp only [someFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hx⟩
    cases o with
    | none => simp at hx
    | some y =>
      simp only [Option.elim_some, Finset.mem_singleton] at hx
      rwa [hx]
  · intro h
    exact ⟨some x, h, by simp⟩

private lemma count_topEdge_filter_le_two {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    {Q : (graph l).Walk u v} (hpath : Q.IsPath) (t : BinNode (intervalHeight l))
    [DecidablePred fun w : BlowUpVertex (intervalHeight l) ↦
      w.node = t ∧ w.slot.isTopEdge = true] :
    (Q.support.filter fun w ↦
      decide (w.node = t ∧ w.slot.isTopEdge = true)).length ≤ 2 := by
  let p := fun w : BlowUpVertex (intervalHeight l) ↦ decide (w.node = t ∧ w.slot.isTopEdge = true)
  have hnd : (Q.support.filter p).Nodup := hpath.support_nodup.filter p
  rw [← List.toFinset_card_of_nodup hnd]
  have hht : t.isRoot = true → (BagSlot.clique 0).isClique = true :=
    fun _ ↦ BagSlot.isClique_clique 0
  have hht1 : t.isRoot = true → (BagSlot.clique 1).isClique = true :=
    fun _ ↦ BagSlot.isClique_clique 1
  let c0 : BlowUpVertex (intervalHeight l) := ⟨t, .clique 0, hht⟩
  let c1 : BlowUpVertex (intervalHeight l) := ⟨t, .clique 1, hht1⟩
  have hsub : (Q.support.filter p).toFinset ⊆ ({c0, c1} : Finset _) := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, p] at hw
    rcases hw with ⟨_, hn, hte⟩
    rw [BagSlot.isTopEdge_eq_true_iff] at hte
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hte with h0 | h1
    · left; exact BlowUpVertex.ext hn h0
    · right; exact BlowUpVertex.ext hn h1
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma walk_support_length_le_seven_mul {l : ℕ}
    {u v : BlowUpVertex (intervalHeight l)} {Q : (graph l).Walk u v} (hpath : Q.IsPath)
    {B : Finset (BinNode (intervalHeight l))} (hB : ∀ w ∈ Q.support, w.node ∈ B) :
    Q.support.length ≤ B.card * 7 := by
  rw [← List.toFinset_card_of_nodup hpath.support_nodup]
  let bag : BinNode (intervalHeight l) → Finset (BlowUpVertex (intervalHeight l)) :=
    fun s ↦ Finset.univ.filter fun w ↦ w.node = s
  have hsub : Q.support.toFinset ⊆ B.biUnion bag := by
    intro w hw
    rw [Finset.mem_biUnion]
    exact ⟨w.node, hB w (List.mem_toFinset.mp hw), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    Q.support.toFinset.card ≤ (B.biUnion bag).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B, (bag s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B, 7 := Finset.sum_le_sum fun s _ ↦ card_bag_le s
    _ = B.card * 7 := by simp

private noncomputable def childrenFinset {p : ℕ} (t : BinNode p) : Finset (BinNode p) :=
  if ht : t.depth < p then {t.child false ht, t.child true ht} else ∅

private lemma card_childrenFinset_le {p : ℕ} (t : BinNode p) : (childrenFinset t).card ≤ 2 := by
  dsimp [childrenFinset]
  split_ifs
  · exact Finset.card_le_two
  · simp

private lemma ancAtDepth_succ_mem_childrenFinset {p : ℕ} {t w : BinNode p}
    (htw : t.Anc w) (hne : t ≠ w) (hd : t.depth + 1 ≤ w.depth) :
    w.ancAtDepth (t.depth + 1) hd ∈ childrenFinset t := by
  obtain ⟨b, ht, hcb⟩ := BinNode.exists_child_anc_of_strict_anc htw hne
  have heq : w.ancAtDepth (t.depth + 1) hd = t.child b ht := by
    refine BinNode.eq_of_anc_of_depth_eq (BinNode.ancAtDepth_anc w (t.depth + 1) hd) hcb ?_
    rw [BinNode.depth_ancAtDepth w (by omega) hd, BinNode.depth_child]
  rw [heq]
  simp only [childrenFinset, ht, ↓reduceDIte]
  cases b <;> simp

private lemma tau_constant_bound_top {l : ℕ} (hl : 1 ≤ l)
    {u v : BlowUpVertex (intervalHeight l)} (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hconst : ∀ w ∈ Q.support, tau l w = l + 1) : Q.support.length ≤ 28 := by
  classical
  have hp : 1 ≤ intervalHeight l := by have := three_le_intervalHeight hl; omega
  have h3 : 3 ≤ intervalHeight l := three_le_intervalHeight hl
  let root := BinNode.root hp
  have hdep_cases : ∀ w ∈ Q.support, w.node = root ∨ w.depth = intervalHeight l := by
    intro w hw
    have hw_tau := hconst w hw
    have hlt_or : w.depth = 1 ∨ 1 < w.depth := by have := w.depth_bounds.1; omega
    rcases hlt_or with h1 | hgt1
    · left
      rw [BlowUpVertex.depth_def, BinNode.depth_eq_one_iff] at h1
      exact BinNode.ext (h1.trans ((BinNode.depth_eq_one_iff root).mp (BinNode.depth_root hp)).symm)
    · have hle_or : w.depth = intervalHeight l ∨ w.depth < intervalHeight l := by
        have := w.depth_bounds.2; omega
      rcases hle_or with heq | hlt
      · exact Or.inr heq
      · exfalso
        rw [BlowUpVertex.depth_def] at hgt1 hlt
        have hint : IsInternalInSubtree l root w.node :=
          (isInternalInSubtree_root_iff hl w.node).mpr ⟨hgt1, hlt⟩
        have hle := tau_le_of_isInternalInSubtree (isSourceOfRank_root hl) hint
        omega
  let C : BlowUpVertex (intervalHeight l) → Prop := fun w ↦ w.node = root ∧ w.slot.isTopEdge = true
  let comp : BlowUpVertex (intervalHeight l) → Option (BinNode (intervalHeight l)) :=
    fun w ↦ if w.depth = intervalHeight l then some w.node else none
  have hconst_comp : ∀ x ∈ Q.support, ∀ y ∈ Q.support,
      (graph l).Adj x y → ¬ C x → ¬ C y → comp x = comp y := by
    suffices hdir : ∀ x ∈ Q.support, ∀ y ∈ Q.support, (graph l).Adj x y →
        ¬ C x → ¬ C y → x.depth = intervalHeight l →
        y.depth = intervalHeight l ∧ x.node = y.node by
      intro x hx y hy hadj hnx hny
      by_cases hx_d : x.depth = intervalHeight l
      · obtain ⟨hy_d, hxy⟩ := hdir x hx y hy hadj hnx hny hx_d
        simp [comp, hx_d, hy_d, hxy]
      · by_cases hy_d : y.depth = intervalHeight l
        · obtain ⟨hx_d', _⟩ := hdir y hy x hx hadj.symm hny hnx hy_d
          exact False.elim (hx_d hx_d')
        · simp [comp, hx_d, hy_d]
    intro x hx y hy hadj _ hny hx_d
    by_cases hy_d : y.depth = intervalHeight l
    · exact ⟨hy_d, node_eq_of_graph_adj_of_depth_eq hadj (hx_d.trans hy_d.symm)⟩
    · exfalso
      have hy_root : y.node = root := (hdep_cases y hy).resolve_right hy_d
      have hy_dep : y.depth = 1 := by rw [BlowUpVertex.depth_def, hy_root, BinNode.depth_root]
      have hy_lt : y.depth < x.depth := by omega
      rcases graph_adj_of_depth_lt hadj.symm hy_lt with ⟨_, _, hx_dep, _⟩ | hrib
      · omega
      · apply hny
        refine ⟨hy_root, ?_⟩
        rcases isRibDirected_slots hrib with ⟨h0, _⟩ | ⟨h1, _⟩
        · simp [h0]
        · simp [h1]
  have hchain := card_image_filter_not_le_of_chain (graph l).Adj C comp Q.support
    Q.isChain_adj_support hconst_comp
  have hC : (Q.support.filter fun x ↦ decide (C x)).length ≤ 2 :=
    count_topEdge_filter_le_two hQ.isPath root
  let img := ((Q.support.filter fun x ↦ ! decide (C x)).map comp).toFinset
  let L0 : Finset (BinNode (intervalHeight l)) := someFinset img
  have himg : img.card ≤ 3 := by
    dsimp only [img]
    omega
  have hL0_card : L0.card ≤ 3 := (card_someFinset_le img).trans himg
  let B : Finset (BinNode (intervalHeight l)) := insert root L0
  have hB_card : B.card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  have hB : ∀ w ∈ Q.support, w.node ∈ B := by
    intro w hw
    rcases hdep_cases w hw with hroot | hdep
    · rw [hroot]
      exact Finset.mem_insert_self _ _
    · have hnw : ¬ C w := fun ⟨hn, _⟩ ↦ by
        have := congrArg BinNode.depth hn
        rw [BinNode.depth_root, ← BlowUpVertex.depth_def, hdep] at this
        omega
      refine Finset.mem_insert_of_mem (mem_someFinset.mpr ?_)
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨w, List.mem_filter.mpr ⟨hw, by simp [hnw]⟩, ?_⟩
      simp [comp, hdep]
  exact (walk_support_length_le_seven_mul hQ.isPath hB).trans (by omega)

private lemma tau_constant_bound_one {l : ℕ} (hl : 1 ≤ l)
    {u v : BlowUpVertex (intervalHeight l)} (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hconst : ∀ w ∈ Q.support, tau l w = 1) : Q.support.length ≤ 14 := by
  have hu_le : tau l u ≤ l := by rw [hconst u Q.start_mem_support]; exact hl
  obtain ⟨s, hsr, hu_int⟩ := exists_source_tau_of_le hu_le
  rw [hconst u Q.start_mem_support] at hsr
  have hs : IsSource l s := isSource_iff_exists_isSourceOfRank.mpr ⟨_, hsr⟩
  have hs_rank : sourceRank l s = 1 := sourceRank_eq_of_isSourceOfRank hsr
  have hQ_int : ∀ w ∈ Q.support, IsInternalInSubtree l s w.node := by
    intro w hw
    by_contra hnw
    obtain ⟨z, hz_mem, hz_sep⟩ :=
      exists_mem_sepSet_of_isInternalInSubtree hs hu_int hnw (Q.takeUntil w hw)
    have hz_Q : z ∈ Q.support := (Q.isSubwalk_takeUntil hw).support_subset hz_mem
    rw [mem_sepSet_iff] at hz_sep
    have hz_tau := tau_eq_add_one_of_eq_or_isLeafOfSubtree hsr (hz_sep.imp And.left id)
    have hz_const := hconst z hz_Q
    omega
  have hB : ∀ w ∈ Q.support, w.node ∈ childrenFinset s := by
    intro w hw
    have hw_int := hQ_int w hw
    rw [isInternalInSubtree_iff, hs_rank, intervalHeight_one] at hw_int
    have hlt := BinNode.depth_lt_of_anc_ne hw_int.1 hw_int.2.1
    have hdep : w.node.depth = s.depth + 1 := by omega
    have heq : w.node.ancAtDepth (s.depth + 1) (by omega) = w.node :=
      BinNode.eq_of_anc_of_depth_eq
        (BinNode.ancAtDepth_anc w.node (s.depth + 1) (by omega))
        (BinNode.anc_refl _)
        ((BinNode.depth_ancAtDepth w.node (by omega) (by omega)).trans hdep.symm)
    rw [← heq]
    exact ancAtDepth_succ_mem_childrenFinset hw_int.1 hw_int.2.1 (by omega)
  exact (walk_support_length_le_seven_mul hQ.isPath hB).trans
    (Nat.mul_le_mul_right 7 (card_childrenFinset_le s))

private lemma tau_constant_bound_mid {l : ℕ}
    {u v : BlowUpVertex (intervalHeight l)} (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    {a : ℕ} (ha2 : 2 ≤ a) (hal : a ≤ l)
    (hconst : ∀ w ∈ Q.support, tau l w = a) : Q.support.length ≤ 196 := by
  classical
  have hu_le : tau l u ≤ l := by rw [hconst u Q.start_mem_support]; exact hal
  obtain ⟨s, hsr, hu_int⟩ := exists_source_tau_of_le hu_le
  rw [hconst u Q.start_mem_support] at hsr
  have hs : IsSource l s := isSource_iff_exists_isSourceOfRank.mpr ⟨_, hsr⟩
  have hs_rank : sourceRank l s = a := sourceRank_eq_of_isSourceOfRank hsr
  let i := s.depth
  let i' := i + intervalHeight (a - 1)
  let i'' := i + intervalHeight a - 1
  have ha1_pos : 1 ≤ a - 1 := by omega
  have ha1_h3 : 3 ≤ intervalHeight (a - 1) := three_le_intervalHeight ha1_pos
  have ha_succ : intervalHeight a = 2 + 2 * intervalHeight (a - 1) := by
    have := intervalHeight_succ ha1_pos
    rwa [Nat.sub_add_cancel (by omega)] at this
  obtain ⟨hc1, hc2⟩ := nestedIntervals_children hsr.mem ha2 rfl
  have hi''_le : i'' ≤ intervalHeight l := (nestedIntervals_bounds hsr.mem).2.2
  have hQ_int : ∀ w ∈ Q.support, IsInternalInSubtree l s w.node := by
    intro w hw
    by_contra hnw
    obtain ⟨z, hz_mem, hz_sep⟩ :=
      exists_mem_sepSet_of_isInternalInSubtree hs hu_int hnw (Q.takeUntil w hw)
    have hz_Q : z ∈ Q.support := (Q.isSubwalk_takeUntil hw).support_subset hz_mem
    rw [mem_sepSet_iff] at hz_sep
    have hz_tau := tau_eq_add_one_of_eq_or_isLeafOfSubtree hsr (hz_sep.imp And.left id)
    have hz_const := hconst z hz_Q
    omega
  have hQ_ge : ∀ w ∈ Q.support, i + 1 ≤ w.node.depth := fun w hw ↦ by
    have hw_int := isInternalInSubtree_iff.mp (hQ_int w hw)
    exact BinNode.depth_lt_of_anc_ne hw_int.1 hw_int.2.1
  let s_j : BinNode (intervalHeight l) := u.node.ancAtDepth (i + 1) (hQ_ge u Q.start_mem_support)
  have hsj_dep : s_j.depth = i + 1 :=
    BinNode.depth_ancAtDepth u.node (by omega) (hQ_ge u Q.start_mem_support)
  have hsj_anc_w : ∀ w ∈ Q.support, s_j.Anc w.node := by
    intro w hw
    have heq := walk_ancAtDepth_eq_of_depth_ge (fun x : BlowUpVertex (intervalHeight l) ↦ x.node)
      (fun _ _ h ↦ anc_comparable_of_graph_adj h) (by omega) (Q.takeUntil w hw)
      (fun x hx ↦ hQ_ge x ((Q.isSubwalk_takeUntil hw).support_subset hx))
      (hQ_ge u Q.start_mem_support) (hQ_ge w hw)
    change s_j = w.node.ancAtDepth (i + 1) (hQ_ge w hw) at heq
    rw [heq]
    exact BinNode.ancAtDepth_anc w.node (i + 1) (hQ_ge w hw)
  have hsj_sr : IsSourceOfRank l s_j (a - 1) := by
    refine IsSourceOfRank.mk' ha1_pos (by omega) ?_
    rw [hsj_dep]
    have h1 : i + 1 + intervalHeight (a - 1) - 1 = i' := by omega
    rw [h1]
    exact hc1
  have hsj_rank : sourceRank l s_j = a - 1 := sourceRank_eq_of_isSourceOfRank hsj_sr
  have hQ_sj_or :
      ∀ w ∈ Q.support, w.node = s_j ∨ (i' ≤ w.node.depth ∧ w.node.depth ≤ i'' - 1) := by
    intro w hw
    have hw_int := isInternalInSubtree_iff.mp (hQ_int w hw)
    rw [hs_rank] at hw_int
    have hw_anc := hsj_anc_w w hw
    by_cases heq : w.node = s_j
    · exact Or.inl heq
    · right
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hint_sj : IsInternalInSubtree l s_j w.node := by
        rw [isInternalInSubtree_iff, hsj_rank, hsj_dep]
        exact ⟨hw_anc, Ne.symm heq, by omega⟩
      have htau := tau_le_of_isInternalInSubtree hsj_sr hint_sj
      have hwc := hconst w hw
      omega
  let C1 : BlowUpVertex (intervalHeight l) → Prop := fun w ↦ w.node = s_j ∧ w.slot.isTopEdge = true
  let comp1 : BlowUpVertex (intervalHeight l) → Option (BinNode (intervalHeight l)) :=
    fun w ↦ if h : i' ≤ w.node.depth then some (w.node.ancAtDepth i' h) else none
  have hconst1 : ∀ x ∈ Q.support, ∀ y ∈ Q.support,
      (graph l).Adj x y → ¬ C1 x → ¬ C1 y → comp1 x = comp1 y := by
    suffices hdir : ∀ x ∈ Q.support, ∀ y ∈ Q.support, (graph l).Adj x y →
        ¬ C1 x → ¬ C1 y → i' ≤ x.node.depth → i' ≤ y.node.depth by
      intro x hx y hy hadj hnx hny
      by_cases hxd : i' ≤ x.node.depth
      · have hyd := hdir x hx y hy hadj hnx hny hxd
        simp only [comp1, hxd, ↓reduceDIte, hyd, Option.some.injEq]
        rcases anc_comparable_of_graph_adj hadj with hxy | hyx
        · exact BinNode.eq_of_anc_of_depth_eq
            (BinNode.anc_trans (BinNode.ancAtDepth_anc x.node i' hxd) hxy)
            (BinNode.ancAtDepth_anc y.node i' hyd)
            ((BinNode.depth_ancAtDepth x.node (by omega) hxd).trans
              (BinNode.depth_ancAtDepth y.node (by omega) hyd).symm)
        · exact BinNode.eq_of_anc_of_depth_eq
            (BinNode.ancAtDepth_anc x.node i' hxd)
            (BinNode.anc_trans (BinNode.ancAtDepth_anc y.node i' hyd) hyx)
            ((BinNode.depth_ancAtDepth x.node (by omega) hxd).trans
              (BinNode.depth_ancAtDepth y.node (by omega) hyd).symm)
      · by_cases hyd : i' ≤ y.node.depth
        · exact False.elim (hxd (hdir y hy x hx hadj.symm hny hnx hyd))
        · simp [comp1, hxd, hyd]
    intro x hx y hy hadj _ hny hxd
    by_contra hyd
    have hysj : y.node = s_j := (hQ_sj_or y hy).resolve_right fun ⟨h1, _⟩ ↦ hyd h1
    have hy_dep : y.depth = i + 1 := by rw [BlowUpVertex.depth_def, hysj, hsj_dep]
    have hy_lt : y.depth < x.depth := by rw [BlowUpVertex.depth_def x]; omega
    rcases graph_adj_of_depth_lt hadj.symm hy_lt with ⟨_, _, hx_dep, _⟩ | hrib
    · rw [BlowUpVertex.depth_def] at hx_dep
      omega
    · apply hny
      refine ⟨hysj, ?_⟩
      rcases isRibDirected_slots hrib with ⟨h0, _⟩ | ⟨h1, _⟩
      · simp [h0]
      · simp [h1]
  have hchain1 := card_image_filter_not_le_of_chain (graph l).Adj C1 comp1 Q.support
    Q.isChain_adj_support hconst1
  have hC1 : (Q.support.filter fun x ↦ decide (C1 x)).length ≤ 2 :=
    count_topEdge_filter_le_two hQ.isPath s_j
  let img1 := ((Q.support.filter fun x ↦ ! decide (C1 x)).map comp1).toFinset
  let L1 : Finset (BinNode (intervalHeight l)) := someFinset img1
  have himg1 : img1.card ≤ 3 := by
    dsimp only [img1]
    omega
  have hL1_card : L1.card ≤ 3 := (card_someFinset_le img1).trans himg1
  have hL1_spec : ∀ t ∈ L1, s_j.Anc t ∧ t.depth = i' := by
    intro t ht
    have ho := mem_someFinset.mp ht
    rw [List.mem_toFinset, List.mem_map] at ho
    obtain ⟨w, hw_f, hcomp⟩ := ho
    have hw := (List.mem_filter.mp hw_f).1
    by_cases hwd : i' ≤ w.node.depth
    · simp only [comp1, hwd, ↓reduceDIte, Option.some.injEq] at hcomp
      subst hcomp
      refine ⟨?_, BinNode.depth_ancAtDepth w.node (by omega) hwd⟩
      have h1 := hsj_anc_w w hw
      have h2 := BinNode.ancAtDepth_anc w.node i' hwd
      rcases BinNode.anc_total_of_anc h1 h2 with h | h
      · exact h
      · exfalso
        have hdep := BinNode.depth_le_of_anc h
        rw [BinNode.depth_ancAtDepth w.node (by omega) hwd, hsj_dep] at hdep
        omega
    · simp [comp1, hwd] at hcomp
  let DQ : Finset (BinNode (intervalHeight l)) := L1.biUnion childrenFinset
  have hDQ_card : DQ.card ≤ 6 := by
    calc
      DQ.card ≤ ∑ t ∈ L1, (childrenFinset t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ L1, 2 := Finset.sum_le_sum fun t _ ↦ card_childrenFinset_le t
      _ = L1.card * 2 := by simp
      _ ≤ 6 := by omega
  have hDQ_spec : ∀ r ∈ DQ, r.depth = i' + 1 ∧ IsSourceOfRank l r (a - 1) := by
    intro r hr
    obtain ⟨t, htL1, hr_mem⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨_, ht_dep⟩ := hL1_spec t htL1
    dsimp [childrenFinset] at hr_mem
    split_ifs at hr_mem with hlt
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
      have hr_dep : r.depth = i' + 1 := by
        rcases hr_mem with rfl | rfl <;> rw [BinNode.depth_child, ht_dep]
      refine ⟨hr_dep, IsSourceOfRank.mk' ha1_pos (by omega) ?_⟩
      rw [hr_dep]
      have h2 : i' + 1 + intervalHeight (a - 1) - 1 = i'' - 1 := by omega
      rw [h2]
      exact hc2
    · simp at hr_mem
  let Cr : BinNode (intervalHeight l) → BlowUpVertex (intervalHeight l) → Prop :=
    fun r w ↦ w.node = r ∧ w.slot.isTopEdge = true
  let compr : BinNode (intervalHeight l) → BlowUpVertex (intervalHeight l) →
      Option (BinNode (intervalHeight l)) :=
    fun r w ↦ if r.Anc w.node ∧ w.depth = i'' - 1 then some w.node else none
  let Lr : BinNode (intervalHeight l) → Finset (BinNode (intervalHeight l)) :=
    fun r ↦ someFinset (((Q.support.filter fun x ↦ ! decide (Cr r x)).map (compr r)).toFinset)
  have hLr_card : ∀ r ∈ DQ, (Lr r).card ≤ 3 := by
    intro r hr
    obtain ⟨hr_dep, hr_sr⟩ := hDQ_spec r hr
    have hr_rank : sourceRank l r = a - 1 := sourceRank_eq_of_isSourceOfRank hr_sr
    have hconst_r : ∀ x ∈ Q.support, ∀ y ∈ Q.support,
        (graph l).Adj x y → ¬ Cr r x → ¬ Cr r y → compr r x = compr r y := by
      suffices hdir : ∀ x ∈ Q.support, ∀ y ∈ Q.support, (graph l).Adj x y →
          ¬ Cr r x → ¬ Cr r y → r.Anc x.node ∧ x.depth = i'' - 1 →
          r.Anc y.node ∧ y.depth = i'' - 1 ∧ x.node = y.node by
        intro x hx y hy hadj hnx hny
        by_cases hx_r : r.Anc x.node ∧ x.depth = i'' - 1
        · obtain ⟨hy_anc, hy_d, hxy⟩ := hdir x hx y hy hadj hnx hny hx_r
          simp [compr, hx_r, hy_anc, hy_d, hxy]
        · by_cases hy_r : r.Anc y.node ∧ y.depth = i'' - 1
          · obtain ⟨hx_anc, hx_d, _⟩ := hdir y hy x hx hadj.symm hny hnx hy_r
            exact False.elim (hx_r ⟨hx_anc, hx_d⟩)
          · simp [compr, hx_r, hy_r]
      intro x hx y hy hadj _ hny ⟨hrx_anc, hx_d⟩
      have hy_le : y.depth ≤ i'' - 1 := by
        have := isInternalInSubtree_iff.mp (hQ_int y hy)
        rw [hs_rank] at this
        rw [BlowUpVertex.depth_def]
        omega
      rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
      · have hxy := node_eq_of_graph_adj_of_depth_eq hadj (hx_d.trans hy_eq.symm)
        exact ⟨hxy ▸ hrx_anc, hy_eq, hxy⟩
      · exfalso
        have hy_lt_x : y.depth < x.depth := by omega
        rcases graph_adj_of_depth_lt hadj.symm hy_lt_x with ⟨hb_adj, _, hx_dep, _⟩ | hrib
        · have hy_d : y.depth = i'' - 2 := by omega
          have hyx_anc : y.node.Anc x.node := by
            rcases anc_comparable_of_blowUpGraph_adj hb_adj with h | h
            · exact h
            · exfalso
              have hle : x.depth ≤ y.depth := by
                rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
                exact BinNode.depth_le_of_anc h
              omega
          have hry_anc : r.Anc y.node := by
            rcases BinNode.anc_total_of_anc hrx_anc hyx_anc with h | h
            · exact h
            · exfalso
              have hle : y.depth ≤ r.depth := by
                rw [BlowUpVertex.depth_def]
                exact BinNode.depth_le_of_anc h
              omega
          have hry_ne : r ≠ y.node := fun h ↦ by
            have := congrArg BinNode.depth h
            rw [← BlowUpVertex.depth_def] at this
            omega
          have hint_r : IsInternalInSubtree l r y.node := by
            rw [isInternalInSubtree_iff, hr_rank, hr_dep]
            exact ⟨hry_anc, hry_ne, by rw [← BlowUpVertex.depth_def]; omega⟩
          have htau := tau_le_of_isInternalInSubtree hr_sr hint_r
          have hyc := hconst y hy
          omega
        · have hy_dep_eq : y.depth = i' + 1 := by
            have h1 := isRibDirected_mem hrib
            rw [hx_d] at h1
            exact (nestedIntervals_distinct_endpoints h1 hc2).2.2 rfl
          have hy_r : y.node = r :=
            BinNode.eq_of_anc_of_depth_eq (isRibDirected_anc hrib) hrx_anc
              (by rw [← BlowUpVertex.depth_def, hy_dep_eq, hr_dep])
          apply hny
          refine ⟨hy_r, ?_⟩
          rcases isRibDirected_slots hrib with ⟨h0, _⟩ | ⟨h1, _⟩
          · simp [h0]
          · simp [h1]
    have hchain_r := card_image_filter_not_le_of_chain (graph l).Adj (Cr r) (compr r) Q.support
      Q.isChain_adj_support hconst_r
    have hCr : (Q.support.filter fun x ↦ decide (Cr r x)).length ≤ 2 :=
      count_topEdge_filter_le_two hQ.isPath r
    exact (card_someFinset_le _).trans (by omega)
  let L2 : Finset (BinNode (intervalHeight l)) := DQ.biUnion Lr
  have hL2_card : L2.card ≤ 18 := by
    calc
      L2.card ≤ ∑ r ∈ DQ, (Lr r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ DQ, 3 := Finset.sum_le_sum fun r hr ↦ hLr_card r hr
      _ = DQ.card * 3 := by simp
      _ ≤ 18 := by omega
  let B : Finset (BinNode (intervalHeight l)) := insert s_j (L1 ∪ DQ ∪ L2)
  have hB_card : B.card ≤ 28 := by
    have hu1 : (L1 ∪ DQ ∪ L2).card ≤ (L1 ∪ DQ).card + L2.card := Finset.card_union_le _ _
    have hu2 : (L1 ∪ DQ).card ≤ L1.card + DQ.card := Finset.card_union_le _ _
    have hi1 : B.card ≤ (L1 ∪ DQ ∪ L2).card + 1 := Finset.card_insert_le _ _
    omega
  have hB : ∀ w ∈ Q.support, w.node ∈ B := by
    intro w hw
    rcases hQ_sj_or w hw with hwsj | ⟨hwi', hwi''⟩
    · rw [hwsj]
      exact Finset.mem_insert_self _ _
    · have hnw1 : ¬ C1 w := fun ⟨hn, _⟩ ↦ by
        have := congrArg BinNode.depth hn
        rw [hsj_dep] at this
        omega
      let t := w.node.ancAtDepth i' hwi'
      have htL1 : t ∈ L1 := by
        refine mem_someFinset.mpr ?_
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨w, List.mem_filter.mpr ⟨hw, by simp [hnw1]⟩, ?_⟩
        simp [comp1, hwi']
        rfl
      have ht_dep : t.depth = i' := BinNode.depth_ancAtDepth w.node (by omega) hwi'
      have ht_anc : t.Anc w.node := BinNode.ancAtDepth_anc w.node i' hwi'
      rcases eq_or_lt_of_le hwi' with hweq | hwgt
      · have hw_eq_t : w.node = t := by
          refine BinNode.eq_of_anc_of_depth_eq (BinNode.anc_refl w.node) ht_anc ?_
          rw [← hweq, ht_dep]
        rw [hw_eq_t]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ htL1))
      · have hwi1 : i' + 1 ≤ w.node.depth := by omega
        have ht_ne : t ≠ w.node := fun h ↦ by
          have := congrArg BinNode.depth h
          rw [ht_dep] at this
          omega
        let r := w.node.ancAtDepth (t.depth + 1) (by omega)
        have hrDQ : r ∈ DQ := Finset.mem_biUnion.mpr
          ⟨t, htL1, ancAtDepth_succ_mem_childrenFinset ht_anc ht_ne (by omega)⟩
        obtain ⟨hr_dep, hr_sr⟩ := hDQ_spec r hrDQ
        have hr_rank : sourceRank l r = a - 1 := sourceRank_eq_of_isSourceOfRank hr_sr
        have hr_anc : r.Anc w.node := BinNode.ancAtDepth_anc w.node (t.depth + 1) (by omega)
        have h_or : w.node = r ∨ w.depth = i'' - 1 := by
          by_cases hwr : w.node = r
          · exact Or.inl hwr
          · right
            by_contra hlt
            rw [BlowUpVertex.depth_def] at hlt
            have hint_r : IsInternalInSubtree l r w.node := by
              rw [isInternalInSubtree_iff, hr_rank, hr_dep]
              exact ⟨hr_anc, Ne.symm hwr, by omega⟩
            have htau := tau_le_of_isInternalInSubtree hr_sr hint_r
            have hwc := hconst w hw
            omega
        rcases h_or with hwr | hwd
        · rw [hwr]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hrDQ))
        · have hnwr : ¬ Cr r w := fun ⟨hn, _⟩ ↦ by
            have := congrArg BinNode.depth hn
            rw [hr_dep, ← BlowUpVertex.depth_def, hwd] at this
            omega
          have hw_L2 : w.node ∈ L2 := by
            refine Finset.mem_biUnion.mpr ⟨r, hrDQ, mem_someFinset.mpr ?_⟩
            rw [List.mem_toFinset, List.mem_map]
            refine ⟨w, List.mem_filter.mpr ⟨hw, by simp [hnwr]⟩, ?_⟩
            simp [compr, hr_anc, hwd]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw_L2)
  exact (walk_support_length_le_seven_mul hQ.isPath hB).trans (by omega)

/-- Any induced path in $G_\ell$ on which $\tau$ is constant has at most `tauConstantBound = 210`
vertices (`lem:tau-constant`). -/
theorem tau_constant_bound {l : ℕ} (hl : 1 ≤ l) {u v : BlowUpVertex (intervalHeight l)}
    (Q : (graph l).Walk u v) (hQ : Q.IsInducedPath)
    (hconst : ∀ w ∈ Q.support, tau l w = tau l u) : Q.support.length ≤ tauConstantBound := by
  rw [tauConstantBound_def]
  have h1 : 1 ≤ tau l u := one_le_tau hl
  have hle : tau l u ≤ l + 1 := tau_le_add_one
  rcases eq_or_lt_of_le hle with htop | hlt
  · have hconst' : ∀ w ∈ Q.support, tau l w = l + 1 := fun w hw ↦ (hconst w hw).trans htop
    exact (tau_constant_bound_top hl Q hQ hconst').trans (by omega)
  · rcases eq_or_lt_of_le h1 with hbot | hgt1
    · have hconst' : ∀ w ∈ Q.support, tau l w = 1 := fun w hw ↦ (hconst w hw).trans hbot.symm
      exact (tau_constant_bound_one hl Q hQ hconst').trans (by omega)
    · exact (tau_constant_bound_mid Q hQ (by omega) (by omega) hconst).trans (by omega)

end Papers.arxiv_2304_09679
