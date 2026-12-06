module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.CliqueTree
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Clique Separators and Resolving Sets (`arXiv:2303.10646`, Section 2.2)

This module formalizes Section 2.2 (`sec:chordal`) of Bousquet–Deschamps–Parreau
(`arXiv:2303.10646`):

- Distance to a vertex set (`distToSet`), separation (`Separates`), vertex/set resolution
  (`Resolves`, `SetResolves`), clique-separator shortest-path characterization, and induced
  isometry across a clique separator (`dist_induce_eq_dist_of_clique_sep`).
- **Lemma `resolve_far`** (`main.tex:240-247`): `resolve_far_of_separates` and `resolve_far`.
- **Lemma `tech`** (`main.tex:251-259`): `exists_closest_neighbor_on_path` and
  `closest_neighbor_on_shortest_path`.
- **Lemma `resolve_close`** (`main.tex:262-290`, with corrected `(x, y)` conclusion):
  `resolve_close_step` and `resolve_close`.
- **Corollary `resolve_dec`** (`main.tex:296-305`): `resolve_dec_general`,
  `resolve_dec_components`, and `resolve_dec`.
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

/-! ### Distance to a set, clique separators, and resolution -/

section DistanceAndSeparators

variable {V : Type*}

/-- Shortest-path distance from a vertex `x` to a subset `S` of vertices: `sInf (G.dist x '' S)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def distToSet (G : SimpleGraph V) (x : V) (S : Set V) : ℕ :=
  sInf (G.dist x '' S)

/-- A vertex set `K` separates `x` and `y` in `G` if every walk from `x` to `y` meets `K`. -/
@[expose, nolint defsWithUnderscore]
def Separates (G : SimpleGraph V) (K : Set V) (x y : V) : Prop :=
  ∀ p : G.Walk x y, ∃ u ∈ K, u ∈ p.support

/-- A vertex `s` resolves the pair `(x, y)` in `G` if `G.dist s x ≠ G.dist s y`. -/
@[expose, nolint defsWithUnderscore]
def Resolves (G : SimpleGraph V) (s x y : V) : Prop :=
  G.dist s x ≠ G.dist s y

theorem resolves_iff {G : SimpleGraph V} {s x y : V} :
    Resolves G s x y ↔ G.dist s x ≠ G.dist s y := Iff.rfl

theorem distToSet_eq_sInf (G : SimpleGraph V) (x : V) (S : Set V) :
    distToSet G x S = sInf (G.dist x '' S) := rfl

/-- A vertex set `S` resolves the pair `(x, y)` in `G` if some `s ∈ S` resolves `(x, y)`. -/
@[expose, nolint defsWithUnderscore]
def SetResolves (G : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  ∃ s ∈ S, Resolves G s x y

theorem distToSet_le {G : SimpleGraph V} {x u : V} {S : Set V} (hu : u ∈ S) :
    distToSet G x S ≤ G.dist x u :=
  Nat.sInf_le ⟨u, hu, rfl⟩

theorem exists_mem_dist_eq_distToSet {G : SimpleGraph V} {x : V} {S : Set V} (hS : S.Nonempty) :
    ∃ u ∈ S, G.dist x u = distToSet G x S := by
  have hmem : distToSet G x S ∈ G.dist x '' S := Nat.sInf_mem (hS.image (G.dist x))
  rcases hmem with ⟨u, hu, heq⟩
  exact ⟨u, hu, heq⟩

theorem le_distToSet {G : SimpleGraph V} {x : V} {S : Set V} {k : ℕ} (hS : S.Nonempty)
    (h : ∀ u ∈ S, k ≤ G.dist x u) : k ≤ distToSet G x S := by
  obtain ⟨u, hu, heq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x) hS
  rw [← heq]
  exact h u hu

theorem distToSet_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected) {x : V} {S : Set V}
    (hS : S.Nonempty) : distToSet G x S = 0 ↔ x ∈ S := by
  constructor
  · intro h0
    obtain ⟨u, hu, heq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x) hS
    rw [h0] at heq
    have hxu : x = u := (hG.dist_eq_zero_iff).mp heq
    exact hxu ▸ hu
  · intro hx
    exact Nat.eq_zero_of_le_zero ((distToSet_le hx).trans (by simp))

theorem distToSet_pos_of_notMem {G : SimpleGraph V} (hG : G.Connected) {x : V} {S : Set V}
    (hS : S.Nonempty) (hx : x ∉ S) : 1 ≤ distToSet G x S := by
  have hne : distToSet G x S ≠ 0 := by
    intro h0; exact hx ((distToSet_eq_zero_iff hG hS).mp h0)
  omega

theorem dist_le_one_of_isClique {G : SimpleGraph V} {K : Set V} (hK : G.IsClique K)
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) : G.dist u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · exact le_of_eq (G.dist_eq_one_iff_adj.mpr (hK hu hv huv))

theorem dist_le_distToSet_add_one {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    (hK : G.IsClique K) (hKne : K.Nonempty) {x u : V} (hu : u ∈ K) :
    G.dist x u ≤ distToSet G x K + 1 := by
  obtain ⟨w, hw, heq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x) hKne
  calc G.dist x u ≤ G.dist x w + G.dist w u := hG.dist_triangle
    _ ≤ distToSet G x K + 1 := by
      rw [heq]
      exact Nat.add_le_add_left (dist_le_one_of_isClique hK hw hu) _

theorem dist_eq_distToSet_or_add_one {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    (hK : G.IsClique K) (hKne : K.Nonempty) {x u : V} (hu : u ∈ K) :
    G.dist x u = distToSet G x K ∨ G.dist x u = distToSet G x K + 1 := by
  have h1 := distToSet_le (G := G) (x := x) hu
  have h2 := dist_le_distToSet_add_one hG hK hKne (x := x) hu
  omega

theorem dist_le_distToSet_add_one_add_distToSet {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    (hK : G.IsClique K) (hKne : K.Nonempty) (x s : V) :
    G.dist x s ≤ distToSet G x K + 1 + distToSet G s K := by
  obtain ⟨u, hu, hequ⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x) hKne
  obtain ⟨v, hv, heqv⟩ := exists_mem_dist_eq_distToSet (G := G) (x := s) hKne
  have h1 : G.dist x s ≤ G.dist x u + G.dist u s := hG.dist_triangle
  have h2 : G.dist u s ≤ G.dist u v + G.dist v s := hG.dist_triangle
  have huv : G.dist u v ≤ 1 := dist_le_one_of_isClique hK hu hv
  have hvs : G.dist v s = G.dist s v := G.dist_comm
  omega

theorem Separates.symm {G : SimpleGraph V} {K : Set V} {x y : V}
    (h : Separates G K x y) : Separates G K y x := by
  intro p
  obtain ⟨u, huK, hu_supp⟩ := h p.reverse
  exact ⟨u, huK, by rwa [Walk.support_reverse, List.mem_reverse] at hu_supp⟩

theorem separates_of_mem_left {G : SimpleGraph V} {K : Set V} {x y : V} (hx : x ∈ K) :
    Separates G K x y :=
  fun p ↦ ⟨x, hx, Walk.start_mem_support p⟩

theorem separates_of_mem_right {G : SimpleGraph V} {K : Set V} {x y : V} (hy : y ∈ K) :
    Separates G K x y :=
  fun p ↦ ⟨y, hy, Walk.end_mem_support p⟩

/-- If no edge leaves `A \ K` to `Aᶜ`, then `K` separates any `x ∈ A` from any `y ∉ A`. -/
theorem separates_of_no_edge {G : SimpleGraph V} {K A : Set V}
    (hno : ∀ ⦃u w : V⦄, u ∈ A \ K → w ∉ A → ¬ G.Adj u w)
    {x y : V} (hx : x ∈ A) (hy : y ∉ A) : Separates G K x y := by
  intro p
  induction p with
  | nil => exact (hy hx).elim
  | @cons u w z hadj q ih =>
    by_cases huK : u ∈ K
    · exact ⟨u, huK, Walk.start_mem_support _⟩
    · have hwA : w ∈ A := by
        by_contra hwnA
        exact hno ⟨hx, huK⟩ hwnA hadj
      obtain ⟨v, hvK, hv_supp⟩ := ih hwA hy
      exact ⟨v, hvK, List.mem_cons_of_mem u hv_supp⟩

/-- If `K` separates `x` and `y` in a connected graph `G`, some `u ∈ K` lies on a shortest path
between `x` and `y`. -/
theorem exists_mem_dist_add_dist_eq {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    {x y : V} (hsep : Separates G K x y) :
    ∃ u ∈ K, G.dist x u + G.dist u y = G.dist x y := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  obtain ⟨u, huK, hu_supp⟩ := hsep p
  have hsplit := Walk.take_spec p hu_supp
  have hlen : (p.takeUntil u hu_supp).length + (p.dropUntil u hu_supp).length = G.dist x y := by
    rw [← Walk.length_append, hsplit, hp]
  have h1 : G.dist x u ≤ (p.takeUntil u hu_supp).length := G.dist_le _
  have h2 : G.dist u y ≤ (p.dropUntil u hu_supp).length := G.dist_le _
  have htri : G.dist x y ≤ G.dist x u + G.dist u y := hG.dist_triangle
  exact ⟨u, huK, by omega⟩

theorem distToSet_add_distToSet_le_dist {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    {x y : V} (hsep : Separates G K x y) :
    distToSet G x K + distToSet G y K ≤ G.dist x y := by
  obtain ⟨u, huK, heq⟩ := exists_mem_dist_add_dist_eq hG hsep
  have h1 := distToSet_le (G := G) (x := x) huK
  have h2 := distToSet_le (G := G) (x := y) huK
  have huy : G.dist u y = G.dist y u := G.dist_comm
  omega

/-- Exact minimum formula across a separator `K`: when `K` separates `s` and `x`,
`G.dist s x = sInf ((fun u ↦ G.dist s u + G.dist u x) '' K)`. -/
theorem dist_eq_sInf_add_of_separates {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    {s x : V} (hsep : Separates G K s x) :
    G.dist s x = sInf ((fun u ↦ G.dist s u + G.dist u x) '' K) := by
  obtain ⟨u, huK, heq⟩ := exists_mem_dist_add_dist_eq hG hsep
  apply le_antisymm
  · refine le_csInf ⟨G.dist s u + G.dist u x, ⟨u, huK, rfl⟩⟩ ?_
    rintro _ ⟨w, -, rfl⟩
    exact hG.dist_triangle
  · rw [← heq]
    exact Nat.sInf_le ⟨u, huK, rfl⟩

/-- **Clique-separator isometry**: if `K ⊆ A` is a clique with no edges from `A \ K` to `Aᶜ`, then
any `G`-walk between vertices of `A` can be shortened to a walk inside `G.induce A` of at most the
same length. -/
theorem exists_induce_walk_le_of_clique_sep {G : SimpleGraph V} {K A : Set V}
    (hKA : K ⊆ A) (hK : G.IsClique K)
    (hno : ∀ ⦃u w : V⦄, u ∈ A \ K → w ∉ A → ¬ G.Adj u w)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (p : G.Walk x y) :
    ∃ q : (G.induce A).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length ≤ p.length := by
  generalize hlen : p.length = n
  induction n using Nat.strongRecOn generalizing x p with
  | ind n ih =>
    cases p with
    | nil => exact ⟨.nil, by simp [← hlen]⟩
    | @cons _ w _ hadj p' =>
      by_cases hwA : w ∈ A
      · have hp'_len : p'.length < n := by simp [← hlen]
        obtain ⟨q', hq'⟩ := ih p'.length hp'_len hwA p' rfl
        have hadjA : (G.induce A).Adj ⟨x, hx⟩ ⟨w, hwA⟩ := hadj
        exact ⟨.cons hadjA q', by simp [← hlen]; omega⟩
      · -- Since `w ∉ A` and `G.Adj x w`, `x` must lie in `K`.
        have hxK : x ∈ K := by
          by_contra hx_not
          exact hno ⟨hx, hx_not⟩ hwA hadj
        -- Since `p'` walks from `w ∉ A` to `y ∈ A`, `K` separates `w` and `y`, so `p'` meets `K`.
        have hsep_wy : Separates G K w y := (separates_of_no_edge hno hy hwA).symm
        obtain ⟨v, hvK, hv_supp⟩ := hsep_wy p'
        have hvA : v ∈ A := hKA hvK
        classical
        let p_drop := p'.dropUntil v hv_supp
        have hdrop_le : p_drop.length ≤ p'.length := Walk.length_dropUntil_le_length p' hv_supp
        have hdrop_lt : p_drop.length < n := by simp [← hlen]; omega
        obtain ⟨q_tail, hq_tail⟩ := ih p_drop.length hdrop_lt hvA p_drop rfl
        by_cases hxv : x = v
        · subst hxv
          exact ⟨q_tail, by simp [← hlen]; omega⟩
        · have hadj_xv : (G.induce A).Adj ⟨x, hx⟩ ⟨v, hvA⟩ := hK hxK hvK hxv
          -- Also `w ≠ v` since `w ∉ A` and `v ∈ A`, so `p_drop.length < p'.length`.
          have htake_pos : 0 < (p'.takeUntil v hv_supp).length := by
            have hne : w ≠ v := fun h ↦ hwA (h ▸ hvA)
            have hpos : ∀ {a b : V} (r : G.Walk a b), a ≠ b → 0 < r.length := by
              intro _ _ r hab
              cases r with
              | nil => exact (hab rfl).elim
              | cons _ _ => exact Nat.succ_pos _
            exact hpos _ hne
          have hsum_eq : (p'.takeUntil v hv_supp).length + p_drop.length = p'.length := by
            rw [← Walk.length_append, Walk.take_spec p' hv_supp]
          exact ⟨.cons hadj_xv q_tail, by simp [← hlen]; omega⟩

/-- **Induced connectivity across a clique separator**: if `G` is connected and `K ⊆ A` is a
clique separator with `A` nonempty, then `G.induce A` is connected. -/
theorem connected_induce_of_clique_sep {G : SimpleGraph V} (hG : G.Connected) {K A : Set V}
    (hKA : K ⊆ A) (hK : G.IsClique K) (hAne : A.Nonempty)
    (hno : ∀ ⦃u w : V⦄, u ∈ A \ K → w ∉ A → ¬ G.Adj u w) :
    (G.induce A).Connected := by
  refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨hAne.some, hAne.some_mem⟩⟩⟩
  obtain ⟨p⟩ := hG a.1 b.1
  obtain ⟨q, -⟩ := exists_induce_walk_le_of_clique_sep hKA hK hno a.2 b.2 p
  exact ⟨q⟩

/-- **Induced distance preservation across a clique separator**: shortest-path distance in
`G.induce A` equals shortest-path distance in `G`. -/
theorem dist_induce_eq_dist_of_clique_sep {G : SimpleGraph V} (hG : G.Connected) {K A : Set V}
    (hKA : K ⊆ A) (hK : G.IsClique K)
    (hno : ∀ ⦃u w : V⦄, u ∈ A \ K → w ∉ A → ¬ G.Adj u w)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (G.induce A).dist ⟨x, hx⟩ ⟨y, hy⟩ = G.dist x y := by
  have hconnA : (G.induce A).Connected :=
    connected_induce_of_clique_sep hG hKA hK ⟨x, hx⟩ hno
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    obtain ⟨q, hq⟩ := exists_induce_walk_le_of_clique_sep hKA hK hno hx hy p
    exact ((G.induce A).dist_le q).trans (hq.trans hp.le)
  · obtain ⟨q, hq⟩ := hconnA.exists_walk_length_eq_dist ⟨x, hx⟩ ⟨y, hy⟩
    let emb : G.induce A →g G := { toFun := Subtype.val, map_rel' := id }
    have hle : G.dist x y ≤ (q.map emb).length := G.dist_le (q.map emb)
    simpa [hq] using hle

end DistanceAndSeparators

/-! ### Lemma `resolve_far` (`arXiv:2303.10646`, Section 2.2, `main.tex:240-247`) -/

section ResolveFar

variable {V : Type*}

/-- General separation form of **Lemma `resolve_far`** (`main.tex:240-247`): if `K` is a clique
separating `x₂` from `s` and `d(x₁, K) + 2 ≤ d(x₂, K)`, then `d(s, x₁) < d(s, x₂)`. -/
theorem resolve_far_of_separates {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    (hK : G.IsClique K) (hKne : K.Nonempty) {x₁ x₂ s : V}
    (hsep₂ : Separates G K x₂ s)
    (hdiff : distToSet G x₁ K + 2 ≤ distToSet G x₂ K) :
    G.dist s x₁ < G.dist s x₂ := by
  have hup : G.dist x₁ s ≤ distToSet G x₁ K + 1 + distToSet G s K :=
    dist_le_distToSet_add_one_add_distToSet hG hK hKne x₁ s
  have hlo : distToSet G x₂ K + distToSet G s K ≤ G.dist x₂ s :=
    distToSet_add_distToSet_le_dist hG hsep₂
  have hc₁ : G.dist x₁ s = G.dist s x₁ := G.dist_comm
  have hc₂ : G.dist x₂ s = G.dist s x₂ := G.dist_comm
  omega

/-- Symmetric separation form of **Lemma `resolve_far`**: if `K` is a clique separating both `x₁`
and `x₂` from `s` and `|d(x₁, K) - d(x₂, K)| ≥ 2`, then `s` resolves `(x₁, x₂)`. -/
theorem resolve_far_of_separates_symm {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    (hK : G.IsClique K) (hKne : K.Nonempty) {x₁ x₂ s : V}
    (hsep₁ : Separates G K x₁ s) (hsep₂ : Separates G K x₂ s)
    (hdiff : distToSet G x₁ K + 2 ≤ distToSet G x₂ K ∨ distToSet G x₂ K + 2 ≤ distToSet G x₁ K) :
    Resolves G s x₁ x₂ := by
  rcases hdiff with h | h
  · exact ne_of_lt (resolve_far_of_separates hG hK hKne hsep₂ h)
  · exact ne_of_gt (resolve_far_of_separates hG hK hKne hsep₁ h)

/-- **Lemma `resolve_far` (`arXiv:2303.10646`, `main.tex:240-247`)**: let `K` be a nonempty clique
of a connected graph `G`, `C` a connected component of `G[V \ K]`, `G_ext = C ∪ K`, and
`G_int = V \ G_ext`. If `x₁, x₂ ∈ G_int` satisfy `|d(x₁, K) - d(x₂, K)| ≥ 2`, then every vertex
`s ∈ G_ext` resolves `(x₁, x₂)`. -/
theorem resolve_far {G : SimpleGraph V} (hG : G.Connected) {K : Set V}
    (hK : G.IsClique K) (hKne : K.Nonempty)
    (C : (G.induce Kᶜ).ConnectedComponent)
    {x₁ x₂ s : V}
    (hx₁ : x₁ ∉ (Subtype.val '' C.supp) ∪ K)
    (hx₂ : x₂ ∉ (Subtype.val '' C.supp) ∪ K)
    (hs : s ∈ (Subtype.val '' C.supp) ∪ K)
    (hdiff : distToSet G x₁ K + 2 ≤ distToSet G x₂ K ∨ distToSet G x₂ K + 2 ≤ distToSet G x₁ K) :
    Resolves G s x₁ x₂ := by
  let A : Set V := (Subtype.val '' C.supp) ∪ K
  have hno : ∀ ⦃u w : V⦄, u ∈ A \ K → w ∉ A → ¬ G.Adj u w := by
    intro u w hu hw hadj
    have huC : u ∈ Subtype.val '' C.supp := hu.1.resolve_right hu.2
    rcases huC with ⟨u', hu'C, rfl⟩
    have hwK : w ∉ K := fun h ↦ hw (Or.inr h)
    have hadj' : (G.induce Kᶜ).Adj u' ⟨w, hwK⟩ := hadj
    have hsame : (G.induce Kᶜ).connectedComponentMk ⟨w, hwK⟩ = C := by
      rw [← hu'C]
      exact ConnectedComponent.eq.mpr hadj'.reachable.symm
    exact hw (Or.inl ⟨⟨w, hwK⟩, hsame, rfl⟩)
  have hsep₁ : Separates G K x₁ s := (separates_of_no_edge hno hs hx₁).symm
  have hsep₂ : Separates G K x₂ s := (separates_of_no_edge hno hs hx₂).symm
  exact resolve_far_of_separates_symm hG hK hKne hsep₁ hsep₂ hdiff

end ResolveFar

/-! ### Tree-decomposition path helpers, `tech`, `resolve_close`, `resolve_dec` -/

section TreeDecompResolving

variable {V I : Type*}

/-- Split any walk `p` of length `≥ k` into a prefix of length `k` ending at `p.getVert k` and
the complementary suffix starting at `p.getVert k`. -/
private lemma walk_split_at_index {T : SimpleGraph I} {a b : I}
    (p : T.Walk a b) (k : ℕ) (hk : k ≤ p.length) :
    ∃ (p₁ : T.Walk a (p.getVert k)) (p₂ : T.Walk (p.getVert k) b),
      p₁.append p₂ = p ∧ p₁.length = k ∧
      (∀ i ≤ k, p₁.getVert i = p.getVert i) ∧
      (∀ j ≤ p.length - k, p₂.getVert j = p.getVert (k + j)) := by
  induction k generalizing a with
  | zero =>
    cases p with
    | nil =>
      refine ⟨.nil, .nil, rfl, rfl, fun i hi ↦ ?_, fun j _ ↦ ?_⟩
      · have : i = 0 := by omega
        subst this; rfl
      · simp
    | cons hadj q =>
      refine ⟨.nil, .cons hadj q, rfl, rfl, fun i hi ↦ ?_, fun j _ ↦ ?_⟩
      · have : i = 0 := by omega
        subst this; rfl
      · simp only [Nat.zero_add]; rfl
  | succ k ih =>
    cases p with
    | nil => simp at hk
    | @cons _ w _ hadj q =>
      have hkq : k ≤ q.length := by simp at hk; omega
      obtain ⟨q₁, q₂, hqapp, hqlen, hq1, hq2⟩ := ih q hkq
      refine ⟨.cons hadj q₁, q₂, by simp [hqapp], by simp [hqlen], fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · cases i with
        | zero => rfl
        | succ i' => exact hq1 i' (by omega)
      · have hj' : j ≤ q.length - k := by simp at hj; omega
        have hstep := hq2 j hj'
        have hidx : k + 1 + j = (k + j) + 1 := by omega
        change q₂.getVert j = (Walk.cons hadj q).getVert (k + 1 + j)
        rw [hidx]
        exact hstep

private lemma isPath_of_append_left {T : SimpleGraph I} {a b c : I}
    {p₁ : T.Walk a b} {p₂ : T.Walk b c} (h : (p₁.append p₂).IsPath) : p₁.IsPath := by
  rw [Walk.isPath_def] at h ⊢
  rw [Walk.support_append] at h
  exact (List.nodup_append.mp h).1

private lemma isPath_of_append_right {T : SimpleGraph I} {a b c : I}
    {p₁ : T.Walk a b} {p₂ : T.Walk b c} (h : (p₁.append p₂).IsPath) : p₂.IsPath := by
  rw [Walk.isPath_def] at h ⊢
  rw [Walk.support_append] at h
  obtain ⟨-, htail, hdisj⟩ := List.nodup_append.mp h
  cases p₂ with
  | nil => simp
  | cons hadj q =>
    rw [Walk.support_cons, List.tail_cons] at htail hdisj
    rw [Walk.support_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, htail⟩
    exact hdisj b (Walk.end_mem_support p₁) b hmem rfl

/-- In a tree `T`, every vertex on `uniquePath a b` lies on `uniquePath a c` or `uniquePath c b`. -/
theorem mem_uniquePath_or_mem_uniquePath {T : SimpleGraph I} (hT : T.IsTree) (a b c : I)
    {u : I} (hu : u ∈ (hT.uniquePath a b).support) :
    u ∈ (hT.uniquePath a c).support ∨ u ∈ (hT.uniquePath c b).support := by
  classical
  let q := (hT.uniquePath a c).append (hT.uniquePath c b)
  have hq : q.toPath.val = hT.uniquePath a b := hT.uniquePath_eq_of_isPath q.toPath.property
  rw [← hq] at hu
  have hmem := q.support_toPath_subset_support hu
  exact (Walk.mem_support_append_iff _ _).mp hmem

/-- **Tree-decomposition path separation**: if `z` lies on the unique `T`-path between bags `a`
and `b`, then `X z` separates any `x ∈ X a` from any `y ∈ X b` in `G`. -/
theorem separates_of_mem_uniquePath {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {a b z : I}
    (hz : z ∈ (hTD.isTree.uniquePath a b).support)
    {x y : V} (hx : x ∈ X a) (hy : y ∈ X b) :
    Separates G (X z) x y := by
  have hT := hTD.isTree
  by_cases haz : x ∈ X z
  · exact separates_of_mem_left haz
  · by_cases hbz : y ∈ X z
    · exact separates_of_mem_right hbz
    · let SideA : Set I := {i : I | z ∉ (hT.uniquePath a i).support}
      let A : Set V := (⋃ i ∈ SideA, X i) ∪ X z
      have ha_side : a ∈ SideA := by
        intro hza
        rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hza
        subst hza; exact haz hx
      have hxA : x ∈ A := Or.inl (Set.mem_biUnion ha_side hx)
      have hyA : y ∉ A := by
        intro hy_in
        rcases hy_in with hy_bi | hyz
        · rcases Set.mem_iUnion₂.mp hy_bi with ⟨j, hjSide, hyj⟩
          have hz_jb : z ∈ (hT.uniquePath j b).support := by
            rcases mem_uniquePath_or_mem_uniquePath hT a b j hz with hz_aj | hz_jb
            · exact (hjSide hz_aj).elim
            · exact hz_jb
          have hpre := (hT.preconnected_induce_iff_forall_isPath_subset).mp
            (hTD.preconnected_fiber y)
          exact hbz (hpre hyj hy (hT.uniquePath_isPath j b) hz_jb)
        · exact hbz hyz
      refine separates_of_no_edge ?_ hxA hyA
      intro u w hu hw hadj
      have hu_bi : u ∈ ⋃ i ∈ SideA, X i := hu.1.resolve_right hu.2
      rcases Set.mem_iUnion₂.mp hu_bi with ⟨i, hiSide, hui⟩
      obtain ⟨k, huk, hwk⟩ := hTD.exists_bag_of_adj hadj
      by_cases hkSide : k ∈ SideA
      · exact hw (Or.inl (Set.mem_biUnion hkSide hwk))
      · have hz_ak : z ∈ (hT.uniquePath a k).support := by
          by_contra hnot; exact hkSide hnot
        have hz_ik : z ∈ (hT.uniquePath i k).support := by
          rcases mem_uniquePath_or_mem_uniquePath hT a k i hz_ak with hz_ai | hz_ik
          · exact (hiSide hz_ai).elim
          · exact hz_ik
        have hpre := (hT.preconnected_induce_iff_forall_isPath_subset).mp
          (hTD.preconnected_fiber u)
        exact hu.2 (hpre hui huk (hT.uniquePath_isPath i k) hz_ik)

/-- Along an edge `u ~ w` of a tree decomposition, `X u ∩ X w` separates any bag on the `u`-side
from any bag on the `w`-side. -/
private lemma separates_inter_of_adj {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {u w a b : I} (hadj : T.Adj u w)
    (ha : w ∉ (hTD.isTree.uniquePath u a).support)
    (hb : u ∉ (hTD.isTree.uniquePath w b).support)
    {x y : V} (hx : x ∈ X a) (hy : y ∈ X b) :
    Separates G (X u ∩ X w) x y := by
  have hT := hTD.isTree
  let SideU : Set I := {i : I | w ∉ (hT.uniquePath u i).support}
  have hu_side : u ∈ SideU := by
    intro hwu
    rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hwu
    exact hadj.ne hwu.symm
  have hw_not : w ∉ SideU := fun h ↦ h (Walk.end_mem_support _)
  have hcross : ∀ i ∈ SideU, ∀ j ∉ SideU,
      u ∈ (hT.uniquePath i j).support ∧ w ∈ (hT.uniquePath i j).support := by
    intro i hi j hj
    have hw_uj : w ∈ (hT.uniquePath u j).support := by by_contra h; exact hj h
    have hw_ij : w ∈ (hT.uniquePath i j).support := by
      rcases mem_uniquePath_or_mem_uniquePath hT u j i hw_uj with h1 | h2
      · exact (hi h1).elim
      · exact h2
    -- Also `u ∈ (uniquePath w i).support` since `u ~ w` and `w ∉ uniquePath u i`.
    have hpath_wi : (Walk.cons hadj.symm (hT.uniquePath u i)).IsPath :=
      Walk.IsPath.cons (hT.uniquePath_isPath u i) hi
    have hwi_eq : hT.uniquePath w i = Walk.cons hadj.symm (hT.uniquePath u i) :=
      (hT.uniquePath_eq_of_isPath hpath_wi).symm
    have hu_wi : u ∈ (hT.uniquePath w i).support := by
      rw [hwi_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    -- And `u ∉ (uniquePath w j).support` since `w ∈ (uniquePath u j).support`!
    have hu_wj : u ∉ (hT.uniquePath w j).support := by
      intro hu_mem
      have h1 := hT.uniquePath_append_of_mem_support hw_uj
      have hnod := (hT.uniquePath_isPath u j).support_nodup
      rw [← h1, Walk.support_append] at hnod
      have hu_tail : u ∈ (hT.uniquePath w j).support.tail := by
        cases hp' : hT.uniquePath w j with
        | nil =>
          rw [hp', Walk.support_nil, List.mem_singleton] at hu_mem
          exact (hadj.ne hu_mem).elim
        | cons _ q' =>
          rw [hp', Walk.support_cons, List.mem_cons] at hu_mem
          rcases hu_mem with rfl | hu'
          · exact (hadj.ne rfl).elim
          · simpa using hu'
      exact (List.nodup_append.mp hnod).2.2 u (Walk.start_mem_support _) u hu_tail rfl
    have hu_ij : u ∈ (hT.uniquePath i j).support := by
      rcases mem_uniquePath_or_mem_uniquePath hT w i j hu_wi with h1 | h2
      · exact (hu_wj h1).elim
      · rwa [← hT.uniquePath_reverse i j, Walk.support_reverse, List.mem_reverse] at h2
    exact ⟨hu_ij, hw_ij⟩
  by_cases hxK : x ∈ X u ∩ X w
  · exact separates_of_mem_left hxK
  · by_cases hyK : y ∈ X u ∩ X w
    · exact separates_of_mem_right hyK
    · have hb_not : b ∉ SideU := by
        intro hb_in
        have hpath_wb : (Walk.cons hadj.symm (hT.uniquePath u b)).IsPath :=
          Walk.IsPath.cons (hT.uniquePath_isPath u b) hb_in
        have hwb_eq : hT.uniquePath w b = Walk.cons hadj.symm (hT.uniquePath u b) :=
          (hT.uniquePath_eq_of_isPath hpath_wb).symm
        apply hb
        rw [hwb_eq, Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      let A : Set V := (⋃ i ∈ SideU, X i) ∪ (X u ∩ X w)
      have hxA : x ∈ A := Or.inl (Set.mem_biUnion ha hx)
      have hyA : y ∉ A := by
        intro hy_in
        rcases hy_in with hy_bi | hy_inK
        · rcases Set.mem_iUnion₂.mp hy_bi with ⟨j, hjSide, hyj⟩
          obtain ⟨hu_jb, hw_jb⟩ := hcross j hjSide b hb_not
          have hpre := (hT.preconnected_induce_iff_forall_isPath_subset).mp
            (hTD.preconnected_fiber y)
          exact hyK ⟨hpre hyj hy (hT.uniquePath_isPath j b) hu_jb,
            hpre hyj hy (hT.uniquePath_isPath j b) hw_jb⟩
        · exact hyK hy_inK
      refine separates_of_no_edge ?_ hxA hyA
      intro v₁ v₂ hv₁ hv₂ hadjG
      have hv₁_bi : v₁ ∈ ⋃ i ∈ SideU, X i := hv₁.1.resolve_right hv₁.2
      rcases Set.mem_iUnion₂.mp hv₁_bi with ⟨i, hiSide, hv₁i⟩
      obtain ⟨k, hv₁k, hv₂k⟩ := hTD.exists_bag_of_adj hadjG
      by_cases hkSide : k ∈ SideU
      · exact hv₂ (Or.inl (Set.mem_biUnion hkSide hv₂k))
      · obtain ⟨hu_ik, hw_ik⟩ := hcross i hiSide k hkSide
        have hpre := (hT.preconnected_induce_iff_forall_isPath_subset).mp
          (hTD.preconnected_fiber v₁)
        exact hv₁.2 ⟨hpre hv₁i hv₁k (hT.uniquePath_isPath i k) hu_ik,
          hpre hv₁i hv₁k (hT.uniquePath_isPath i k) hw_ik⟩

private lemma mem_support_tail_of_ne_start {T : SimpleGraph I} {a b u : I}
    (r : T.Walk a b) (hne : u ≠ a) (hm : u ∈ r.support) : u ∈ r.support.tail := by
  cases r with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hm; exact (hne hm).elim
  | cons _ _ =>
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with h | h'
    · exact (hne h).elim
    · simpa using h'

private lemma start_not_mem_support_tail_of_isPath {T : SimpleGraph I} {a b : I}
    {r : T.Walk a b} (hr : r.IsPath) : a ∉ r.support.tail := by
  have hnod := hr.support_nodup
  cases r with
  | nil => simp
  | cons _ _ =>
    rw [Walk.support_cons, List.nodup_cons] at hnod
    simpa using hnod.1

/-- Given a nice clique tree decomposition `(T, X)` of a connected graph `G`, bags `a, b`, and
vertices `x ∈ X a`, `y ∈ X b` with `G.dist x y ≥ 2`, there exists a largest index `m` along
`P = uniquePath a b` whose bag contains a neighbor `z` of `x`. Moreover, `1 ≤ m`, `x ∉ X (P_m)`,
no bag `P_j` (`j > m`) contains `x` or any neighbor of `x`, and if `m < P.length` then `z` is the
unique neighbor of `x` in `X (P_m)`. -/
theorem exists_closest_neighbor_on_path {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {a b : I} {x y : V} (hx : x ∈ X a) (hy : y ∈ X b) (hdist : 2 ≤ G.dist x y) :
    let P := hNice.1.isTree.uniquePath a b
    ∃ (m : ℕ) (_ : m ≤ P.length) (z : V),
      1 ≤ m ∧ z ∈ X (P.getVert m) ∧ G.Adj x z ∧ x ∉ X (P.getVert m) ∧
      (∀ j ≤ P.length, m < j → x ∉ X (P.getVert j) ∧ ∀ w ∈ X (P.getVert j), ¬ G.Adj x w) ∧
      (m < P.length → ∀ w ∈ X (P.getVert m), G.Adj x w → w = z) := by
  classical
  have hTD := hNice.1
  have hT := hTD.isTree
  let P := hT.uniquePath a b
  have hP : P.IsPath := hT.uniquePath_isPath a b
  -- Step 1: `x ∉ X b` since `X b` is a clique and `G.dist x y ≥ 2`.
  have hx_not_b : x ∉ X b := by
    intro hxb
    have hle := dist_le_one_of_isClique (hNice.2.1 b) hxb hy
    omega
  -- Let `m₀` be the largest index `≤ P.length` such that `x ∈ X (P.getVert m₀)`.
  let S₀ : Finset ℕ := (Finset.range (P.length + 1)).filter fun j ↦ x ∈ X (P.getVert j)
  have h0_mem : 0 ∈ S₀ := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, by simpa [P] using hx⟩
  let m₀ := S₀.max' ⟨0, h0_mem⟩
  have hm₀_mem := Finset.mem_filter.mp (Finset.max'_mem S₀ ⟨0, h0_mem⟩)
  have hm₀_le : m₀ ≤ P.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem.1)
  have hx_m₀ : x ∈ X (P.getVert m₀) := hm₀_mem.2
  have hm₀_lt : m₀ < P.length := by
    rcases lt_or_eq_of_le hm₀_le with hlt | heq
    · exact hlt
    · exfalso; rw [heq, Walk.getVert_length] at hx_m₀; exact hx_not_b hx_m₀
  have hx_not_gt_m₀ : ∀ j ≤ P.length, m₀ < j → x ∉ X (P.getVert j) := by
    intro j hj hgt hxj
    have hj_mem : j ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hxj⟩
    have hle := Finset.le_max' S₀ j hj_mem
    omega
  -- Step 2: `X (P.getVert (m₀ + 1))` contains a neighbor of `x`.
  have hstep_adj : ∃ w ∈ X (P.getVert (m₀ + 1)), G.Adj x w := by
    obtain ⟨q₀, hq₀len⟩ := hG.exists_walk_length_eq_dist x y
    let q := q₀.toPath.val
    have hq_path : q.IsPath := q₀.toPath.property
    have hq_len : 2 ≤ q.length := hdist.trans (G.dist_le q)
    cases hq_eq : q with
    | nil => simp [hq_eq] at hq_len
    | @cons _ x₁ _ hadj₁ q₁ =>
      have hx_not_q₁ : x ∉ q₁.support := by
        rw [hq_eq] at hq_path
        exact (List.nodup_cons.mp hq_path.support_nodup).1
      obtain ⟨k₁, hx_k₁, hx₁_k₁⟩ := hTD.exists_bag_of_adj hadj₁
      let u := P.getVert m₀
      let w := P.getVert (m₀ + 1)
      have hadj_uw : T.Adj u w := P.adj_getVert_succ hm₀_lt
      have hx_not_w : x ∉ X w :=
        hx_not_gt_m₀ (m₀ + 1) (Nat.succ_le_of_lt hm₀_lt) (Nat.lt_succ_self _)
      have hw_not_uk₁ : w ∉ (hT.uniquePath u k₁).support := by
        intro hw_mem
        have hpre := (hT.preconnected_induce_iff_forall_isPath_subset).mp
          (hTD.preconnected_fiber x)
        exact hx_not_w (hpre hx_m₀ hx_k₁ (hT.uniquePath_isPath u k₁) hw_mem)
      have hu_not_wb : u ∉ (hT.uniquePath w b).support := by
        obtain ⟨p₁, p₂, happ, hp₁len, hp₁v, _⟩ :=
          walk_split_at_index P (m₀ + 1) (Nat.succ_le_of_lt hm₀_lt)
        have hp₂_eq : p₂ = hT.uniquePath w b :=
          hT.uniquePath_eq_of_isPath (isPath_of_append_right (happ.symm ▸ hP))
        rw [← hp₂_eq]
        intro hu_mem
        have hnod := hP.support_nodup
        rw [← happ, Walk.support_append] at hnod
        have hu_p₁ : u ∈ p₁.support := by
          have : p₁.getVert m₀ = u := hp₁v m₀ (Nat.le_succ _)
          rw [← this]
          exact p₁.getVert_mem_support m₀
        have hu_tail : u ∈ p₂.support.tail := by
          have htail_aux : ∀ {c₁ c₂ : I} (r : T.Walk c₁ c₂), u ≠ c₁ → u ∈ r.support →
              u ∈ r.support.tail := by
            intro _ _ r hne hm
            cases r with
            | nil => rw [Walk.support_nil, List.mem_singleton] at hm; exact (hne hm).elim
            | cons _ r' =>
              rw [Walk.support_cons, List.mem_cons] at hm
              rcases hm with h | h'
              · exact (hne h).elim
              · simpa using h'
          exact htail_aux p₂ hadj_uw.ne hu_mem
        exact (List.nodup_append.mp hnod).2.2 u hu_p₁ u hu_tail rfl
      have hsep := separates_inter_of_adj hTD hadj_uw hw_not_uk₁ hu_not_wb hx₁_k₁ hy
      obtain ⟨v, ⟨hv_u, hv_w⟩, hv_q₁⟩ := hsep q₁
      have hv_ne : v ≠ x := fun h ↦ hx_not_q₁ (h ▸ hv_q₁)
      exact ⟨v, hv_w, hNice.2.1 u hx_m₀ hv_u hv_ne.symm⟩
  -- Step 3: take the maximum index `m ≤ P.length` whose bag contains a neighbor of `x`.
  let S₁ : Finset ℕ := (Finset.range (P.length + 1)).filter fun j ↦ ∃ w ∈ X (P.getVert j), G.Adj x w
  have hm₀1_mem : m₀ + 1 ∈ S₁ := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_lt_succ hm₀_lt, hstep_adj⟩
  let m := S₁.max' ⟨m₀ + 1, hm₀1_mem⟩
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S₁ ⟨m₀ + 1, hm₀1_mem⟩)
  have hm_le : m ≤ P.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem.1)
  have hm_gt_m₀ : m₀ < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self m₀) (Finset.le_max' S₁ _ hm₀1_mem)
  obtain ⟨z, hz_mem, hxz⟩ := hm_mem.2
  have hmax_none : ∀ j ≤ P.length, m < j → ∀ w ∈ X (P.getVert j), ¬ G.Adj x w := by
    intro j hj hgt w hw hadj
    have hj_mem : j ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ⟨w, hw, hadj⟩⟩
    have hle := Finset.le_max' S₁ j hj_mem
    omega
  refine ⟨m, hm_le, z, by omega, hz_mem, hxz, hx_not_gt_m₀ m hm_le hm_gt_m₀,
    fun j hj hgt ↦ ⟨hx_not_gt_m₀ j hj (lt_trans hm_gt_m₀ hgt), hmax_none j hj hgt⟩, ?_⟩
  intro hm_lt w hw hxw
  have hadj_m : T.Adj (P.getVert m) (P.getVert (m + 1)) := P.adj_getVert_succ hm_lt
  have hsub := hNice.sdiff_subsingleton_of_adj hadj_m
  have hz_not : z ∉ X (P.getVert (m + 1)) := fun hz' ↦
    hmax_none (m + 1) (Nat.succ_le_of_lt hm_lt) (Nat.lt_succ_self m) z hz' hxz
  have hw_not : w ∉ X (P.getVert (m + 1)) := fun hw' ↦
    hmax_none (m + 1) (Nat.succ_le_of_lt hm_lt) (Nat.lt_succ_self m) w hw' hxw
  exact hsub ⟨hw, hw_not⟩ ⟨hz_mem, hz_not⟩

/-- Core distance-shift lemma underlying **Lemma `tech`** (`main.tex:251-259`): if `K` is a clique
separating `x` and `y`, `x ∉ K`, `z ∈ K` is the unique neighbor of `x` in `K`, then
`G.dist x y = 1 + G.dist z y`. -/
theorem dist_eq_one_add_of_unique_neighbor_sep {G : SimpleGraph V} (hG : G.Connected)
    {K : Set V} (hK : G.IsClique K) {x y z : V}
    (hsep : Separates G K x y) (hxK : x ∉ K) (hzK : z ∈ K) (hxz : G.Adj x z)
    (huniq : ∀ w ∈ K, G.Adj x w → w = z) :
    G.dist x y = 1 + G.dist z y := by
  obtain ⟨w, hwK, hsum⟩ := exists_mem_dist_add_dist_eq hG hsep
  have hup : G.dist x y ≤ 1 + G.dist z y := by
    have htri : G.dist x y ≤ G.dist x z + G.dist z y := hG.dist_triangle
    rwa [G.dist_eq_one_iff_adj.mpr hxz] at htri
  by_cases hwz : w = z
  · subst hwz
    rw [G.dist_eq_one_iff_adj.mpr hxz] at hsum
    omega
  · have hwx : w ≠ x := fun h ↦ hxK (h ▸ hwK)
    have hnot_adj : ¬ G.Adj x w := fun hadj ↦ hwz (huniq w hwK hadj)
    have hdxw : 2 ≤ G.dist x w := by
      have hne0 : G.dist x w ≠ 0 := fun h0 ↦ hwx ((hG.dist_eq_zero_iff).mp h0).symm
      have hne1 : G.dist x w ≠ 1 := fun h1 ↦ hnot_adj (G.dist_eq_one_iff_adj.mp h1)
      omega
    have hzw : G.dist z w = 1 := G.dist_eq_one_iff_adj.mpr (hK hzK hwK (Ne.symm hwz))
    have hzy : G.dist z y ≤ 1 + G.dist w y := by
      have htri : G.dist z y ≤ G.dist z w + G.dist w y := hG.dist_triangle
      rwa [hzw] at htri
    omega

/-- **Lemma `tech` (`arXiv:2303.10646`, `main.tex:251-259`)**: let `(T, X)` be a nice clique tree
decomposition of a connected graph `G`, `a, b` two bags, `x ∈ X a`, `y ∈ X b` with `d(x, y) ≥ 2`.
If `m ≤ P.length` is the closest bag index to `b` on `P = uniquePath a b` containing a neighbor `z`
of `x`, then `z` lies on a shortest path between `x` and `y`, i.e.
`G.dist x y = G.dist x z + G.dist z y`. -/
theorem closest_neighbor_on_shortest_path {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {a b : I} {x y z : V} (hx : x ∈ X a) (hy : y ∈ X b) (hdist : 2 ≤ G.dist x y)
    {m : ℕ} (hm : m ≤ (hNice.1.isTree.uniquePath a b).length)
    (hz : z ∈ X ((hNice.1.isTree.uniquePath a b).getVert m))
    (hxz : G.Adj x z)
    (hmax : ∀ j ≤ (hNice.1.isTree.uniquePath a b).length, m < j →
      ∀ w ∈ X ((hNice.1.isTree.uniquePath a b).getVert j), ¬ G.Adj x w) :
    G.dist x y = G.dist x z + G.dist z y := by
  let P := hNice.1.isTree.uniquePath a b
  have hxz_dist : G.dist x z = 1 := G.dist_eq_one_iff_adj.mpr hxz
  rcases lt_or_eq_of_le hm with hm_lt | rfl
  · -- When `m < P.length`, `x ∉ X (P_m)` and `z` is the unique neighbor of `x` in `X (P_m)`.
    have hadj_m : T.Adj (P.getVert m) (P.getVert (m + 1)) := P.adj_getVert_succ hm_lt
    have hsub := hNice.sdiff_subsingleton_of_adj hadj_m
    have hz_not : z ∉ X (P.getVert (m + 1)) := fun hz' ↦
      hmax (m + 1) (Nat.succ_le_of_lt hm_lt) (Nat.lt_succ_self m) z hz' hxz
    have huniq : ∀ w ∈ X (P.getVert m), G.Adj x w → w = z := fun w hw hxw ↦ by
      have hw_not : w ∉ X (P.getVert (m + 1)) := fun hw' ↦
        hmax (m + 1) (Nat.succ_le_of_lt hm_lt) (Nat.lt_succ_self m) w hw' hxw
      exact hsub ⟨hw, hw_not⟩ ⟨hz, hz_not⟩
    have hx_not_m : x ∉ X (P.getVert m) := by
      intro hxm
      -- If `x ∈ X (P_m)`, `x ∉ X (P_{m+1})` would force `x = z` (contradicting `G.Adj x z`);
      -- if `x ∈ X (P_{m+1})`, then `X (P_{m+1})` separates `x` and `y` so we get a neighbor of `x`
      -- in some bag `> m` by applying `exists_closest_neighbor_on_path` from `P_{m+1}` to `b`.
      by_cases hxm1 : x ∈ X (P.getVert (m + 1))
      · obtain ⟨p₁, p₂, happ, hp₁_len, -, hp₂v⟩ :=
          walk_split_at_index P (m + 1) (Nat.succ_le_of_lt hm_lt)
        have hP_path : P.IsPath := hNice.1.isTree.uniquePath_isPath a b
        have happ_path : (p₁.append p₂).IsPath := by rwa [happ]
        have hp₂_eq : p₂ = hNice.1.isTree.uniquePath (P.getVert (m + 1)) b :=
          hNice.1.isTree.uniquePath_eq_of_isPath (isPath_of_append_right happ_path)
        obtain ⟨m', hm', z', hm'_pos, hz', hxz', -, -, -⟩ :=
          exists_closest_neighbor_on_path hG hNice hxm1 hy hdist
        have hlen_sum : p₁.length + p₂.length = P.length := by rw [← Walk.length_append, happ]
        have hm'_le_p2 : m' ≤ p₂.length := hp₂_eq ▸ hm'
        have hm_le_sum : m + 1 + m' ≤ P.length := by omega
        have hz'_mem : z' ∈ X (P.getVert (m + 1 + m')) := by
          have hv : p₂.getVert m' = P.getVert (m + 1 + m') := hp₂v m' (by omega)
          rw [← hv, hp₂_eq]; exact hz'
        exact hmax (m + 1 + m') hm_le_sum (by omega) z' hz'_mem hxz'
      · exact hxz.ne (hsub ⟨hxm, hxm1⟩ ⟨hz, hz_not⟩)
    have hsep : Separates G (X (P.getVert m)) x y :=
      separates_of_mem_uniquePath hNice.1 (P.getVert_mem_support m) hx hy
    rw [hxz_dist]
    exact dist_eq_one_add_of_unique_neighbor_sep hG (hNice.2.1 _) hsep hx_not_m hz hxz huniq
  · -- When `m = P.length`, `z, y ∈ X b` with `z ≠ y`, so `G.dist z y = 1` and `G.dist x y = 2`.
    rw [Walk.getVert_length] at hz
    have hzy_ne : z ≠ y := by
      intro hzy; subst hzy; omega
    have hzy_dist : G.dist z y = 1 :=
      G.dist_eq_one_iff_adj.mpr (hNice.2.1 b hz hy hzy_ne)
    have htri : G.dist x y ≤ G.dist x z + G.dist z y := hG.dist_triangle
    omega

/-- **Single-step reduction of Lemma `resolve_close` (`main.tex:262-290`)**:
given bags `a, b` with `z = P.getVert k_z` on `P = uniquePath a b`, and `x ∈ X a`, `y ∈ X b`
satisfying `distToSet G x (X z) ≥ 2` and `distToSet G y (X z) ≥ 2`, there exist indices
`1 ≤ i₁ < k_z < i₂ < P.length` and neighbors `x' ∈ X (P.getVert i₁)`, `y' ∈ X (P.getVert i₂)` of
`x` and `y` respectively such that:
1. For every `u ∈ X z`, `G.dist x u = G.dist x' u + 1` and `G.dist y u = G.dist y' u + 1`.
2. `distToSet G x' (X z) + 1 = distToSet G x (X z)` and
   `distToSet G y' (X z) + 1 = distToSet G y (X z)`.
3. Every vertex `s : V` resolving `(x', y')` also resolves `(x, y)`. -/
theorem resolve_close_step {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {a b : I} {k_z : ℕ} (hk_z : k_z ≤ (hNice.1.isTree.uniquePath a b).length)
    {x y : V} (hx : x ∈ X a) (hy : y ∈ X b)
    (hXz_ne : (X ((hNice.1.isTree.uniquePath a b).getVert k_z)).Nonempty)
    (hdx : 2 ≤ distToSet G x (X ((hNice.1.isTree.uniquePath a b).getVert k_z)))
    (hdy : 2 ≤ distToSet G y (X ((hNice.1.isTree.uniquePath a b).getVert k_z))) :
    let P := hNice.1.isTree.uniquePath a b
    let Z := X (P.getVert k_z)
    ∃ (i₁ i₂ : ℕ) (_ : i₁ < k_z) (_ : k_z < i₂) (_ : i₂ < P.length) (x' y' : V),
      1 ≤ i₁ ∧
      x' ∈ X (P.getVert i₁) ∧ G.Adj x x' ∧
      y' ∈ X (P.getVert i₂) ∧ G.Adj y y' ∧
      (∀ u ∈ Z, G.dist x u = G.dist x' u + 1 ∧ G.dist y u = G.dist y' u + 1) ∧
      distToSet G x' Z + 1 = distToSet G x Z ∧
      distToSet G y' Z + 1 = distToSet G y Z ∧
      (∀ s : V, Resolves G s x' y' → Resolves G s x y) := by
  have hTD := hNice.1
  have hT := hTD.isTree
  let P := hT.uniquePath a b
  have hP : P.IsPath := hT.uniquePath_isPath a b
  let z := P.getVert k_z
  let Z := X z
  have hdxZ : 2 ≤ distToSet G x Z := hdx
  have hdyZ : 2 ≤ distToSet G y Z := hdy
  -- First, `G.dist x y ≥ 4` since `Z` separates `x` and `y`.
  have hsep_xy_Z : Separates G Z x y :=
    separates_of_mem_uniquePath hTD (P.getVert_mem_support k_z) hx hy
  have hdxy4 : 4 ≤ G.dist x y := by
    have := distToSet_add_distToSet_le_dist hG hsep_xy_Z
    omega
  -- Apply `exists_closest_neighbor_on_path` to `(x, y)` on `P`.
  obtain ⟨i₁, hi₁_le, x', hi₁_pos, hx'_mem, hxx', hx_not_i₁, hx_after, hx'_uniq⟩ :=
    exists_closest_neighbor_on_path hG hNice hx hy (by omega)
  -- Show `i₁ < k_z`.
  have hi₁_lt_kz : i₁ < k_z := by
    by_contra hge
    have hle_kz : k_z ≤ i₁ := by omega
    obtain ⟨p₁, p₂, happ, hp₁len, hp₁v, _⟩ := walk_split_at_index P i₁ hi₁_le
    have hp₁_eq : p₁ = hT.uniquePath a (P.getVert i₁) :=
      hT.uniquePath_eq_of_isPath (isPath_of_append_left (happ.symm ▸ hP))
    have hz_on_p₁ : z ∈ (hT.uniquePath a (P.getVert i₁)).support := by
      rw [← hp₁_eq]
      have : p₁.getVert k_z = z := hp₁v k_z hle_kz
      rw [← this]; exact p₁.getVert_mem_support k_z
    have hsep_xx' : Separates G Z x x' := separates_of_mem_uniquePath hTD hz_on_p₁ hx hx'_mem
    obtain ⟨u, huZ, hu_supp⟩ := hsep_xx' (Walk.cons hxx' .nil)
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hu_supp
    rcases hu_supp with hux | hux'
    · subst hux; have := distToSet_le (G := G) (x := u) huZ; simp at this; omega
    · subst hux'; have := distToSet_le (G := G) (x := x) huZ
      rw [G.dist_eq_one_iff_adj.mpr hxx'] at this; omega
  have hi₁_lt : i₁ < P.length := lt_of_lt_of_le hi₁_lt_kz hk_z
  -- Apply `exists_closest_neighbor_on_path` to `(y, x)` on `P.reverse = uniquePath b a`.
  have hPrev : hT.uniquePath b a = P.reverse := (hT.uniquePath_reverse a b).symm
  obtain ⟨j₂, hj₂_le, y', hj₂_pos, hy'_mem_rev, hyy', hy_not_j₂_rev, hy_after_rev, hy'_uniq_rev⟩ :=
    exists_closest_neighbor_on_path hG hNice hy hx (by rw [G.dist_comm]; omega)
  have hj₂_le' : j₂ ≤ P.length := by simpa [hPrev] using hj₂_le
  let i₂ := P.length - j₂
  have hrev_vert : ∀ t ≤ P.length, (hT.uniquePath b a).getVert t = P.getVert (P.length - t) := by
    intro t _
    rw [hPrev, Walk.getVert_reverse P t]
  have hy'_mem : y' ∈ X (P.getVert i₂) := by
    simpa [hrev_vert j₂ hj₂_le', i₂] using hy'_mem_rev
  have hy_not_i₂ : y ∉ X (P.getVert i₂) := by
    simpa [hrev_vert j₂ hj₂_le', i₂] using hy_not_j₂_rev
  have hy_before : ∀ j ≤ P.length, j < i₂ →
      y ∉ X (P.getVert j) ∧ ∀ w ∈ X (P.getVert j), ¬ G.Adj y w := by
    intro j hj hlt
    have ht_le : P.length - j ≤ (hT.uniquePath b a).length := by simp [hPrev]
    have ht_gt : j₂ < P.length - j := by omega
    have hres := hy_after_rev (P.length - j) ht_le ht_gt
    have hv : (hT.uniquePath b a).getVert (P.length - j) = P.getVert j := by
      rw [hrev_vert (P.length - j) (Nat.sub_le _ _), Nat.sub_sub_self hj]
    rwa [hv] at hres
  have hi₂_lt : i₂ < P.length := by omega
  have hj₂_lt : j₂ < (hT.uniquePath b a).length := by
    by_contra hge
    have : j₂ = P.length := by simp [hPrev] at hge; omega
    have hi₂0 : i₂ = 0 := by omega
    have hy'_a : y' ∈ X a := by simpa [hi₂0, P] using hy'_mem
    have hsep_yy' : Separates G Z y y' :=
      (separates_of_mem_uniquePath hTD (P.getVert_mem_support k_z) hy'_a hy).symm
    obtain ⟨u, huZ, hu_supp⟩ := hsep_yy' (Walk.cons hyy' .nil)
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hu_supp
    rcases hu_supp with huy | huy'
    · subst huy; have := distToSet_le (G := G) (x := u) huZ; simp at this; omega
    · subst huy'; have := distToSet_le (G := G) (x := y) huZ
      rw [G.dist_eq_one_iff_adj.mpr hyy'] at this; omega
  have hi₂_gt_kz : k_z < i₂ := by
    by_contra hle
    have hi₂_le_kz : i₂ ≤ k_z := by omega
    obtain ⟨p₁, p₂, happ, -, -, hp₂v⟩ := walk_split_at_index P i₂ (Nat.le_of_lt hi₂_lt)
    have hp₂_eq : p₂ = hT.uniquePath (P.getVert i₂) b :=
      hT.uniquePath_eq_of_isPath (isPath_of_append_right (happ.symm ▸ hP))
    have hz_on_p₂ : z ∈ (hT.uniquePath (P.getVert i₂) b).support := by
      rw [← hp₂_eq]
      have hk_z' : k_z ≤ P.length := hk_z
      have hidx : k_z - i₂ ≤ P.length - i₂ := by omega
      have : p₂.getVert (k_z - i₂) = z := by
        rw [hp₂v (k_z - i₂) hidx, Nat.add_sub_of_le hi₂_le_kz]
      rw [← this]; exact p₂.getVert_mem_support (k_z - i₂)
    have hsep_yy' : Separates G Z y y' :=
      (separates_of_mem_uniquePath hTD hz_on_p₂ hy'_mem hy).symm
    obtain ⟨u, huZ, hu_supp⟩ := hsep_yy' (Walk.cons hyy' .nil)
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hu_supp
    rcases hu_supp with huy | huy'
    · subst huy; have := distToSet_le (G := G) (x := u) huZ; simp at this; omega
    · subst huy'; have := distToSet_le (G := G) (x := y) huZ
      rw [G.dist_eq_one_iff_adj.mpr hyy'] at this; omega
  have hy'_uniq : ∀ w ∈ X (P.getVert i₂), G.Adj y w → w = y' := by
    intro w hw hyw
    have hw_rev : w ∈ X ((hT.uniquePath b a).getVert j₂) := by
      rwa [hrev_vert j₂ hj₂_le']
    exact hy'_uniq_rev hj₂_lt w hw_rev hyw
  -- Any `s ∈ X b_s` separated from `a` by `P.getVert i₁` satisfies `d(s, x) = d(s, x') + 1`.
  have hshift_x : ∀ (s : V) (b_s : I), s ∈ X b_s →
      P.getVert i₁ ∈ (hT.uniquePath a b_s).support → G.dist s x = G.dist s x' + 1 := by
    intro s b_s hs hmem
    have hsep := separates_of_mem_uniquePath hTD hmem hx hs
    have h := dist_eq_one_add_of_unique_neighbor_sep hG (hNice.2.1 _) hsep hx_not_i₁ hx'_mem hxx'
      (hx'_uniq hi₁_lt)
    have hc1 : G.dist s x = G.dist x s := G.dist_comm
    have hc2 : G.dist s x' = G.dist x' s := G.dist_comm
    omega
  have hshift_y : ∀ (s : V) (b_s : I), s ∈ X b_s →
      P.getVert i₂ ∈ (hT.uniquePath b b_s).support → G.dist s y = G.dist s y' + 1 := by
    intro s b_s hs hmem
    have hsep := separates_of_mem_uniquePath hTD hmem hy hs
    have h := dist_eq_one_add_of_unique_neighbor_sep hG (hNice.2.1 _) hsep hy_not_i₂ hy'_mem hyy'
      hy'_uniq
    have hc1 : G.dist s y = G.dist y s := G.dist_comm
    have hc2 : G.dist s y' = G.dist y' s := G.dist_comm
    omega
  -- Distances to `Z`: `P.getVert i₁ ∈ uniquePath a z` and `P.getVert i₂ ∈ uniquePath b z`.
  have hi₁_on_az : P.getVert i₁ ∈ (hT.uniquePath a z).support := by
    obtain ⟨p₁, p₂, happ, -, hp₁v, _⟩ := walk_split_at_index P k_z hk_z
    have hp₁_eq : p₁ = hT.uniquePath a z :=
      hT.uniquePath_eq_of_isPath (isPath_of_append_left (happ.symm ▸ hP))
    rw [← hp₁_eq, ← hp₁v i₁ (Nat.le_of_lt hi₁_lt_kz)]
    exact p₁.getVert_mem_support i₁
  have hi₂_on_bz : P.getVert i₂ ∈ (hT.uniquePath b z).support := by
    obtain ⟨p₁, p₂, happ, -, -, hp₂v⟩ := walk_split_at_index P k_z hk_z
    have hp₂_eq : p₂ = hT.uniquePath z b :=
      hT.uniquePath_eq_of_isPath (isPath_of_append_right (happ.symm ▸ hP))
    rw [← hT.uniquePath_reverse z b, Walk.support_reverse, List.mem_reverse, ← hp₂_eq]
    have hidx : i₂ - k_z ≤ P.length - k_z := by omega
    have hadd : k_z + (i₂ - k_z) = i₂ := Nat.add_sub_of_le (Nat.le_of_lt hi₂_gt_kz)
    rw [← hadd, ← hp₂v (i₂ - k_z) hidx]
    exact p₂.getVert_mem_support (i₂ - k_z)
  have hdist_Z : ∀ u ∈ Z, G.dist x u = G.dist x' u + 1 ∧ G.dist y u = G.dist y' u + 1 := by
    intro u huZ
    constructor
    · have hc1 : G.dist x u = G.dist u x := G.dist_comm
      have hc2 : G.dist x' u = G.dist u x' := G.dist_comm
      rw [hc1, hc2]; exact hshift_x u z huZ hi₁_on_az
    · have hc1 : G.dist y u = G.dist u y := G.dist_comm
      have hc2 : G.dist y' u = G.dist u y' := G.dist_comm
      rw [hc1, hc2]; exact hshift_y u z huZ hi₂_on_bz
  have hZne : Z.Nonempty := hXz_ne
  have hdx'_eq : distToSet G x' Z + 1 = distToSet G x Z := by
    obtain ⟨u₁, hu₁Z, heq₁⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x') hZne
    obtain ⟨u₂, hu₂Z, heq₂⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x) hZne
    have h1 := (hdist_Z u₁ hu₁Z).1
    have h2 := (hdist_Z u₂ hu₂Z).1
    have hle1 := distToSet_le (G := G) (x := x) hu₁Z
    have hle2 := distToSet_le (G := G) (x := x') hu₂Z
    omega
  have hdy'_eq : distToSet G y' Z + 1 = distToSet G y Z := by
    obtain ⟨u₁, hu₁Z, heq₁⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y') hZne
    obtain ⟨u₂, hu₂Z, heq₂⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y) hZne
    have h1 := (hdist_Z u₁ hu₁Z).2
    have h2 := (hdist_Z u₂ hu₂Z).2
    have hle1 := distToSet_le (G := G) (x := y) hu₁Z
    have hle2 := distToSet_le (G := G) (x := y') hu₂Z
    omega
  -- Now prove the resolution propagation `∀ s, Resolves G s x' y' → Resolves G s x y`.
  refine ⟨i₁, i₂, hi₁_lt_kz, hi₂_gt_kz, hi₂_lt, x', y', hi₁_pos, hx'_mem, hxx', hy'_mem, hyy',
    hdist_Z, hdx'_eq, hdy'_eq, ?_⟩
  intro s hs_res
  by_cases hdsx : G.dist s x ≤ 1
  · have htri : G.dist x y ≤ G.dist x s + G.dist s y := hG.dist_triangle
    have hc : G.dist x s = G.dist s x := G.dist_comm
    intro heq; omega
  · by_cases hdsy : G.dist s y ≤ 1
    · have htri : G.dist x y ≤ G.dist x s + G.dist s y := hG.dist_triangle
      have hc : G.dist x s = G.dist s x := G.dist_comm
      intro heq; omega
    · have hs_in : s ∈ ⋃ t, X t := by rw [hTD.2.1]; trivial
      obtain ⟨b_s, hs_mem⟩ := Set.mem_iUnion.mp hs_in
      by_cases h1 : P.getVert i₁ ∈ (hT.uniquePath a b_s).support
      · by_cases h2 : P.getVert i₂ ∈ (hT.uniquePath b b_s).support
        · have hx_eq := hshift_x s b_s hs_mem h1
          have hy_eq := hshift_y s b_s hs_mem h2
          intro heq; exact hs_res (by omega)
        · -- `P.getVert i₂ ∉ uniquePath b b_s`: then `P.getVert i₂ ∈ uniquePath b_s (P.getVert i₁)`.
          have hx_eq := hshift_x s b_s hs_mem h1
          have hi₂_on_bs_a : P.getVert i₂ ∈ (hT.uniquePath b_s a).support := by
            rcases mem_uniquePath_or_mem_uniquePath hT b a b_s
              (by rw [← hT.uniquePath_reverse a b, Walk.support_reverse, List.mem_reverse]
                  exact P.getVert_mem_support i₂) with h2' | h2'
            · exact (h2 h2').elim
            · exact h2'
          have hi₂_on_bs_i₁ : P.getVert i₂ ∈ (hT.uniquePath b_s (P.getVert i₁)).support := by
            have happ := hT.uniquePath_append_of_mem_support hi₂_on_bs_a
            obtain ⟨p₁, p₂, hpapp, -, hp₁v, _⟩ := walk_split_at_index P i₂ (Nat.le_of_lt hi₂_lt)
            have hp₁_eq : p₁ = hT.uniquePath a (P.getVert i₂) :=
              hT.uniquePath_eq_of_isPath (isPath_of_append_left (hpapp.symm ▸ hP))
            have hi₁_on_i₂a : P.getVert i₁ ∈ (hT.uniquePath (P.getVert i₂) a).support := by
              rw [← hT.uniquePath_reverse a (P.getVert i₂), Walk.support_reverse, List.mem_reverse,
                ← hp₁_eq, ← hp₁v i₁ (by omega)]
              exact p₁.getVert_mem_support i₁
            classical
            let q₁ := (hT.uniquePath (P.getVert i₂) a).takeUntil (P.getVert i₁) hi₁_on_i₂a
            have hpath_bs_i₁ : ((hT.uniquePath b_s (P.getVert i₂)).append q₁).IsPath := by
              have hnod := (hT.uniquePath_isPath b_s a).support_nodup
              rw [← happ, Walk.support_append] at hnod
              have hq₁_path := (hT.uniquePath_isPath (P.getVert i₂) a).takeUntil hi₁_on_i₂a
              rw [Walk.isPath_def, Walk.support_append]
              refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath b_s (P.getVert i₂)).support_nodup,
                hq₁_path.support_nodup.tail, fun u hu1 v hv2 huv ↦ ?_⟩
              subst huv
              have hu_ne : u ≠ P.getVert i₂ := by
                intro heq
                rw [heq] at hv2
                exact start_not_mem_support_tail_of_isPath hq₁_path hv2
              have hu_in := Walk.support_takeUntil_subset_support _ hi₁_on_i₂a
                (List.mem_of_mem_tail hv2)
              have hu_tail : u ∈ (hT.uniquePath (P.getVert i₂) a).support.tail :=
                mem_support_tail_of_ne_start _ hu_ne hu_in
              exact (List.nodup_append.mp hnod).2.2 u hu1 u hu_tail rfl
            have heq_bs_i₁ := hT.uniquePath_eq_of_isPath hpath_bs_i₁
            rw [← heq_bs_i₁, Walk.mem_support_append_iff]
            exact Or.inl (Walk.end_mem_support _)
          -- `X (P.getVert i₂)` separates `s` and `x'`.
          have hsep_sx' : Separates G (X (P.getVert i₂)) s x' :=
            separates_of_mem_uniquePath hTD hi₂_on_bs_i₁ hs_mem hx'_mem
          obtain ⟨w, hw_i₂, hw_sum⟩ := exists_mem_dist_add_dist_eq hG hsep_sx'
          have hwx' : w ≠ x' := fun h ↦
            (hx_after i₂ (Nat.le_of_lt hi₂_lt) (by omega)).2 x' (h ▸ hw_i₂) hxx'
          have hdw_pos : 1 ≤ G.dist w x' := by
            have hne0 : G.dist w x' ≠ 0 := fun h0 ↦ hwx' ((hG.dist_eq_zero_iff).mp h0)
            omega
          have hsy'_le : G.dist s y' ≤ G.dist s w + 1 := by
            have htri : G.dist s y' ≤ G.dist s w + G.dist w y' := hG.dist_triangle
            have hwy' : G.dist w y' ≤ 1 := dist_le_one_of_isClique (hNice.2.1 _) hw_i₂ hy'_mem
            omega
          have hsy'_lt : G.dist s y' < G.dist s x' := by
            have hle : G.dist s y' ≤ G.dist s x' := by omega
            exact lt_of_le_of_ne hle (Ne.symm hs_res)
          have hsy_le : G.dist s y ≤ G.dist s y' + 1 := by
            have htri : G.dist s y ≤ G.dist s y' + G.dist y' y := hG.dist_triangle
            rw [G.dist_eq_one_iff_adj.mpr hyy'.symm] at htri
            exact htri
          intro heq; omega
      · -- `P.getVert i₁ ∉ uniquePath a b_s`: symmetric case!
        have hi₁_on_bs_b : P.getVert i₁ ∈ (hT.uniquePath b_s b).support := by
          rcases mem_uniquePath_or_mem_uniquePath hT a b b_s
            (P.getVert_mem_support i₁) with h1' | h1'
          · exact (h1 h1').elim
          · exact h1'
        have hi₂_on_bs_b : P.getVert i₂ ∈ (hT.uniquePath b_s b).support := by
          have happ := hT.uniquePath_append_of_mem_support hi₁_on_bs_b
          obtain ⟨p₁, p₂, hpapp, -, -, hp₂v⟩ := walk_split_at_index P i₁ (Nat.le_of_lt hi₁_lt)
          have hp₂_eq : p₂ = hT.uniquePath (P.getVert i₁) b :=
            hT.uniquePath_eq_of_isPath (isPath_of_append_right (hpapp.symm ▸ hP))
          rw [← happ, Walk.mem_support_append_iff]
          right
          rw [← hp₂_eq]
          have hidx : i₂ - i₁ ≤ P.length - i₁ := by omega
          have hadd : i₁ + (i₂ - i₁) = i₂ := Nat.add_sub_of_le (by omega)
          rw [← hadd, ← hp₂v (i₂ - i₁) hidx]
          exact p₂.getVert_mem_support (i₂ - i₁)
        have hi₂_on_b_bs : P.getVert i₂ ∈ (hT.uniquePath b b_s).support := by
          rwa [← hT.uniquePath_reverse b_s b, Walk.support_reverse, List.mem_reverse]
        have hy_eq := hshift_y s b_s hs_mem hi₂_on_b_bs
        have hi₁_on_bs_i₂ : P.getVert i₁ ∈ (hT.uniquePath b_s (P.getVert i₂)).support := by
          have happ := hT.uniquePath_append_of_mem_support hi₁_on_bs_b
          obtain ⟨p₁, p₂, hpapp, -, -, hp₂v⟩ := walk_split_at_index P i₁ (Nat.le_of_lt hi₁_lt)
          have hp₂_eq : p₂ = hT.uniquePath (P.getVert i₁) b :=
            hT.uniquePath_eq_of_isPath (isPath_of_append_right (hpapp.symm ▸ hP))
          have hi₂_on_i₁b : P.getVert i₂ ∈ (hT.uniquePath (P.getVert i₁) b).support := by
            rw [← hp₂_eq]
            have hidx : i₂ - i₁ ≤ P.length - i₁ := by omega
            have hadd : i₁ + (i₂ - i₁) = i₂ := Nat.add_sub_of_le (by omega)
            rw [← hadd, ← hp₂v (i₂ - i₁) hidx]
            exact p₂.getVert_mem_support (i₂ - i₁)
          classical
          let q₁ := (hT.uniquePath (P.getVert i₁) b).takeUntil (P.getVert i₂) hi₂_on_i₁b
          have hpath_bs_i₂ : ((hT.uniquePath b_s (P.getVert i₁)).append q₁).IsPath := by
            have hnod := (hT.uniquePath_isPath b_s b).support_nodup
            rw [← happ, Walk.support_append] at hnod
            have hq₁_path := (hT.uniquePath_isPath (P.getVert i₁) b).takeUntil hi₂_on_i₁b
            rw [Walk.isPath_def, Walk.support_append]
            refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath b_s (P.getVert i₁)).support_nodup,
              hq₁_path.support_nodup.tail, fun u hu1 v hv2 huv ↦ ?_⟩
            subst huv
            have hu_ne : u ≠ P.getVert i₁ := by
              intro heq
              rw [heq] at hv2
              exact start_not_mem_support_tail_of_isPath hq₁_path hv2
            have hu_in := Walk.support_takeUntil_subset_support _ hi₂_on_i₁b
              (List.mem_of_mem_tail hv2)
            have hu_tail : u ∈ (hT.uniquePath (P.getVert i₁) b).support.tail :=
              mem_support_tail_of_ne_start _ hu_ne hu_in
            exact (List.nodup_append.mp hnod).2.2 u hu1 u hu_tail rfl
          have heq_bs_i₂ := hT.uniquePath_eq_of_isPath hpath_bs_i₂
          rw [← heq_bs_i₂, Walk.mem_support_append_iff]
          exact Or.inl (Walk.end_mem_support _)
        have hsep_sy' : Separates G (X (P.getVert i₁)) s y' :=
          separates_of_mem_uniquePath hTD hi₁_on_bs_i₂ hs_mem hy'_mem
        obtain ⟨w, hw_i₁, hw_sum⟩ := exists_mem_dist_add_dist_eq hG hsep_sy'
        have hwy' : w ≠ y' := fun h ↦
          (hy_before i₁ (Nat.le_of_lt hi₁_lt) (by omega)).2 y' (h ▸ hw_i₁) hyy'
        have hdw_pos : 1 ≤ G.dist w y' := by
          have hne0 : G.dist w y' ≠ 0 := fun h0 ↦ hwy' ((hG.dist_eq_zero_iff).mp h0)
          omega
        have hsx'_le : G.dist s x' ≤ G.dist s w + 1 := by
          have htri : G.dist s x' ≤ G.dist s w + G.dist w x' := hG.dist_triangle
          have hwx' : G.dist w x' ≤ 1 := dist_le_one_of_isClique (hNice.2.1 _) hw_i₁ hx'_mem
          omega
        have hsx'_lt : G.dist s x' < G.dist s y' := by
          have hle : G.dist s x' ≤ G.dist s y' := by omega
          exact lt_of_le_of_ne hle hs_res
        have hsx_le : G.dist s x ≤ G.dist s x' + 1 := by
          have htri : G.dist s x ≤ G.dist s x' + G.dist x' x := hG.dist_triangle
          rw [G.dist_eq_one_iff_adj.mpr hxx'.symm] at htri
          exact htri
        intro heq; omega

/-- **Lemma `resolve_close` (`arXiv:2303.10646`, `main.tex:262-290`, with corrected `(x, y)`
conclusion)**: let `a, b` be bags of a nice clique tree decomposition `(T, X)` of a connected
graph `G`, `z = P.getVert k_z` a bag on `P = uniquePath a b` with nonempty `Z = X z`, and
`x ∈ X a`, `y ∈ X b` with `d(x, Z) ≥ 2` and `d(y, Z) ≥ 2`. If every pair `(u, v)` with `u` in
some bag `P.getVert i` (`1 ≤ i ≤ k_z`), `v` in some bag `P.getVert j` (`k_z ≤ j ≤ P.length`),
`d(u, Z) < d(x, Z)`, and `d(v, Z) < d(y, Z)` is resolved by `S`, then `(x, y)` is resolved by
`S`. -/
theorem resolve_close {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {S : Set V} {a b : I} {k_z : ℕ} (hk_z : k_z ≤ (hNice.1.isTree.uniquePath a b).length)
    {x y : V} (hx : x ∈ X a) (hy : y ∈ X b)
    (hXz_ne : (X ((hNice.1.isTree.uniquePath a b).getVert k_z)).Nonempty)
    (hdx : 2 ≤ distToSet G x (X ((hNice.1.isTree.uniquePath a b).getVert k_z)))
    (hdy : 2 ≤ distToSet G y (X ((hNice.1.isTree.uniquePath a b).getVert k_z)))
    (hclose : ∀ u v,
      (∃ i, 1 ≤ i ∧ i ≤ k_z ∧ u ∈ X ((hNice.1.isTree.uniquePath a b).getVert i)) →
      (∃ j, k_z ≤ j ∧ j ≤ (hNice.1.isTree.uniquePath a b).length ∧
        v ∈ X ((hNice.1.isTree.uniquePath a b).getVert j)) →
      distToSet G u (X ((hNice.1.isTree.uniquePath a b).getVert k_z)) <
        distToSet G x (X ((hNice.1.isTree.uniquePath a b).getVert k_z)) →
      distToSet G v (X ((hNice.1.isTree.uniquePath a b).getVert k_z)) <
        distToSet G y (X ((hNice.1.isTree.uniquePath a b).getVert k_z)) →
      SetResolves G S u v) :
    SetResolves G S x y := by
  obtain ⟨i₁, i₂, hi₁_lt, hi₂_gt, hi₂_lt, x', y', hi₁_pos, hx'_mem, -, hy'_mem, -, -, hdx', hdy',
    hprop⟩ := resolve_close_step hG hNice hk_z hx hy hXz_ne hdx hdy
  obtain ⟨s, hsS, hs_res⟩ := hclose x' y'
    ⟨i₁, hi₁_pos, Nat.le_of_lt hi₁_lt, hx'_mem⟩
    ⟨i₂, Nat.le_of_lt hi₂_gt, Nat.le_of_lt hi₂_lt, hy'_mem⟩
    (by omega) (by omega)
  exact ⟨s, hsS, hprop s hs_res⟩

/-- Generalized **Corollary `resolve_dec`** supporting both a resolving vertex set `S` and an
arbitrary shift-invariant external resolution relation `R` (used in `DPJoin` for `D_ext(I)`). -/
theorem resolve_dec_general {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {z : I} (hXz_ne : (X z).Nonempty)
    {T₁ T₂ : Set I}
    (hT₁_closed : ∀ a ∈ T₁, ∀ b ∈ T₂, ∀ k,
      k < (hNice.1.isTree.uniquePath a b).length →
      (hNice.1.isTree.uniquePath a b).getVert k = z →
      (∀ i < k, (hNice.1.isTree.uniquePath a b).getVert i ∈ T₁) ∧
      (∀ j, k < j → j ≤ (hNice.1.isTree.uniquePath a b).length →
        (hNice.1.isTree.uniquePath a b).getVert j ∈ T₂))
    (hz_between : ∀ a ∈ T₁, ∀ b ∈ T₂, z ∈ (hNice.1.isTree.uniquePath a b).support)
    {S : Set V} {R : V → V → Prop}
    (hR_shift : ∀ x y x' y',
      (∀ u ∈ X z, G.dist x u = G.dist x' u + 1 ∧ G.dist y u = G.dist y' u + 1) →
      R x' y' → R x y)
    (hbase : ∀ u v, u ∈ (⋃ i ∈ T₁, X i) ∪ X z → v ∈ (⋃ j ∈ T₂, X j) ∪ X z →
      u ≠ v → distToSet G u (X z) ≤ 2 → distToSet G v (X z) ≤ 2 →
      SetResolves G S u v ∨ R u v) :
    ∀ u v, u ∈ ⋃ i ∈ T₁, X i → v ∈ ⋃ j ∈ T₂, X j → u ≠ v →
      distToSet G u (X z) ≤ distToSet G v (X z) + 1 →
      distToSet G v (X z) ≤ distToSet G u (X z) + 1 →
      SetResolves G S u v ∨ R u v := by
  intro u v hu hv hne hduv hdvu
  generalize hq : distToSet G u (X z) + distToSet G v (X z) = q
  induction q using Nat.strongRecOn generalizing u v with
  | ind q ih =>
    by_cases hq4 : q ≤ 4
    · have hdu2 : distToSet G u (X z) ≤ 2 := by omega
      have hdv2 : distToSet G v (X z) ≤ 2 := by omega
      exact hbase u v (Or.inl hu) (Or.inl hv) hne hdu2 hdv2
    · have hdu2 : 2 ≤ distToSet G u (X z) := by omega
      have hdv2 : 2 ≤ distToSet G v (X z) := by omega
      rcases Set.mem_iUnion₂.mp hu with ⟨a, haT₁, hua⟩
      rcases Set.mem_iUnion₂.mp hv with ⟨b, hbT₂, hvb⟩
      let P := hNice.1.isTree.uniquePath a b
      have hz_supp : z ∈ P.support := hz_between a haT₁ b hbT₂
      obtain ⟨k_z, hk_z_le, hk_z_eq⟩ : ∃ k ≤ P.length, P.getVert k = z := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hz_supp
        have hlen_supp : P.support.length = P.length + 1 := Walk.length_support P
        have hk_le : k ≤ P.length := by omega
        exact ⟨k, hk_le, by rw [Walk.getVert_eq_support_getElem P hk_le]; exact hget⟩
      have hXz_ne' : (X (P.getVert k_z)).Nonempty := hk_z_eq.symm ▸ hXz_ne
      have hdu2' : 2 ≤ distToSet G u (X (P.getVert k_z)) := hk_z_eq.symm ▸ hdu2
      have hdv2' : 2 ≤ distToSet G v (X (P.getVert k_z)) := hk_z_eq.symm ▸ hdv2
      obtain ⟨i₁, i₂, hi₁_lt, hi₂_gt, hi₂_lt, u', v', -, hu'_mem, -, hv'_mem, -, hshift, hdu', hdv',
        hprop⟩ := resolve_close_step hG hNice hk_z_le hua hvb hXz_ne' hdu2' hdv2'
      rw [hk_z_eq] at hshift hdu' hdv'
      have hk_z_lt : k_z < P.length := lt_trans hi₂_gt hi₂_lt
      obtain ⟨hT₁_part, hT₂_part⟩ := hT₁_closed a haT₁ b hbT₂ k_z hk_z_lt hk_z_eq
      have hu'_T₁ : P.getVert i₁ ∈ T₁ := hT₁_part i₁ hi₁_lt
      have hv'_T₂ : P.getVert i₂ ∈ T₂ := hT₂_part i₂ hi₂_gt (Nat.le_of_lt hi₂_lt)
      have hu'_in : u' ∈ ⋃ i ∈ T₁, X i := Set.mem_biUnion hu'_T₁ hu'_mem
      have hv'_in : v' ∈ ⋃ j ∈ T₂, X j := Set.mem_biUnion hv'_T₂ hv'_mem
      have hne' : u' ≠ v' := by
        intro heq
        subst heq
        have hz_on := hz_between (P.getVert i₁) hu'_T₁ (P.getVert i₂) hv'_T₂
        have hpre := (hNice.1.isTree.preconnected_induce_iff_forall_isPath_subset).mp
          (hNice.1.preconnected_fiber u')
        have hu'_z : u' ∈ X z := hpre hu'_mem hv'_mem (hNice.1.isTree.uniquePath_isPath _ _) hz_on
        have h0 : distToSet G u' (X z) = 0 := (distToSet_eq_zero_iff hG hXz_ne).mpr hu'_z
        omega
      have hq' : distToSet G u' (X z) + distToSet G v' (X z) < q := by omega
      rcases ih _ hq' u' v' hu'_in hv'_in hne' (by omega) (by omega) rfl with
          ⟨s, hsS, hs_res⟩ | hR'
      · exact Or.inl ⟨s, hsS, hprop s hs_res⟩
      · exact Or.inr (hR_shift u v u' v' hshift hR')

/-- Connected-component form of **Corollary `resolve_dec`** supporting an optional shift-invariant
external resolution relation `R`. -/
theorem resolve_dec_components {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {z : I} (hXz_ne : (X z).Nonempty)
    {C₁ C₂ : (T.induce {z}ᶜ).ConnectedComponent} (hCne : C₁ ≠ C₂)
    {S : Set V} {R : V → V → Prop}
    (hR_shift : ∀ x y x' y',
      (∀ u ∈ X z, G.dist x u = G.dist x' u + 1 ∧ G.dist y u = G.dist y' u + 1) →
      R x' y' → R x y)
    (hbase : ∀ u v,
      u ∈ (⋃ i ∈ Subtype.val '' C₁.supp, X i) ∪ X z →
      v ∈ (⋃ j ∈ Subtype.val '' C₂.supp, X j) ∪ X z →
      u ≠ v → distToSet G u (X z) ≤ 2 → distToSet G v (X z) ≤ 2 →
      SetResolves G S u v ∨ R u v) :
    ∀ u v, u ∈ ⋃ i ∈ Subtype.val '' C₁.supp, X i →
      v ∈ ⋃ j ∈ Subtype.val '' C₂.supp, X j → u ≠ v →
      distToSet G u (X z) ≤ distToSet G v (X z) + 1 →
      distToSet G v (X z) ≤ distToSet G u (X z) + 1 →
      SetResolves G S u v ∨ R u v := by
  have hT := hNice.1.isTree
  have hbetween : ∀ a ∈ Subtype.val '' C₁.supp, ∀ b ∈ Subtype.val '' C₂.supp,
      z ∈ (hT.uniquePath a b).support := by
    rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩
    by_contra hz_not
    have hreach : (T.induce {z}ᶜ).Reachable a' b' := by
      have hwalk : ∀ (u w : I) (p : T.Walk u w), z ∉ p.support →
          ∀ (hu : u ≠ z) (hw : w ≠ z), (T.induce {z}ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
        intro u w p hp hu hw
        induction p with
        | nil => exact Reachable.refl _
        | @cons u₁ u₂ u₃ hadj q ih =>
          have hu₂_ne : u₂ ≠ z := fun h ↦ hp (by
            rw [Walk.support_cons]
            exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support q))
          have hq_not : z ∉ q.support := fun h ↦
            hp (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h)
          have hadj' : (T.induce {z}ᶜ).Adj ⟨u₁, hu⟩ ⟨u₂, hu₂_ne⟩ := hadj
          exact (Adj.reachable hadj').trans (ih hq_not hu₂_ne hw)
      exact hwalk a'.1 b'.1 (hT.uniquePath a'.1 b'.1) hz_not a'.2 b'.2
    have heq : C₁ = C₂ := by
      rw [← ha', ← hb']
      exact ConnectedComponent.eq.mpr hreach
    exact hCne heq
  have hclosed : ∀ a ∈ Subtype.val '' C₁.supp, ∀ b ∈ Subtype.val '' C₂.supp, ∀ k,
      k < (hT.uniquePath a b).length →
      (hT.uniquePath a b).getVert k = z →
      (∀ i < k, (hT.uniquePath a b).getVert i ∈ Subtype.val '' C₁.supp) ∧
      (∀ j, k < j → j ≤ (hT.uniquePath a b).length →
        (hT.uniquePath a b).getVert j ∈ Subtype.val '' C₂.supp) := by
    rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ k hk hkz
    let P := hT.uniquePath a'.1 b'.1
    have hk' : k < P.length := hk
    have hP_nodup : P.support.Nodup := (hT.uniquePath_isPath a'.1 b'.1).support_nodup
    have hne_z : ∀ t ≤ P.length, t ≠ k → P.getVert t ∈ ({z}ᶜ : Set I) := by
      intro t ht htk heq
      have h1 : P.support[t]'(by rw [Walk.length_support]; omega) = z := by
        rw [← Walk.getVert_eq_support_getElem P ht]; exact heq
      have h2 : P.support[k]'(by rw [Walk.length_support]; omega) = z := by
        rw [← Walk.getVert_eq_support_getElem P (Nat.le_of_lt hk')]; exact hkz
      exact htk ((List.Nodup.getElem_inj_iff hP_nodup).mp (h1.trans h2.symm))
    have hstep_comp : ∀ (t : ℕ) (ht : t < P.length) (htk : t ≠ k) (ht1k : t + 1 ≠ k),
        (T.induce {z}ᶜ).Adj ⟨P.getVert t, hne_z t (Nat.le_of_lt ht) htk⟩
          ⟨P.getVert (t + 1), hne_z (t + 1) (Nat.succ_le_of_lt ht) ht1k⟩ :=
      fun t ht _ _ ↦ P.adj_getVert_succ ht
    constructor
    · intro i hi
      have hreach_i : ∀ (m : ℕ) (_hm : m ≤ i), (T.induce {z}ᶜ).Reachable a'
          ⟨P.getVert m, hne_z m (by omega) (by omega)⟩ := by
        intro m hm
        induction m with
        | zero =>
          have h0 : (⟨P.getVert 0, hne_z 0 (Nat.zero_le _) (by omega)⟩ : ({z}ᶜ : Set I)) = a' :=
            Subtype.ext (Walk.getVert_zero P)
          exact h0.symm ▸ Reachable.refl _
        | succ m ihm =>
          exact (ihm (by omega)).trans
            (Adj.reachable (hstep_comp m (by omega) (by omega) (by omega)))
      refine ⟨⟨P.getVert i, hne_z i (by omega) (by omega)⟩, ?_, rfl⟩
      change (T.induce {z}ᶜ).connectedComponentMk _ = C₁
      rw [← ha']
      exact ConnectedComponent.eq.mpr (hreach_i i le_rfl).symm
    · intro j hj_gt hj_le
      have hj_le' : j ≤ P.length := hj_le
      have hreach_j : ∀ (d : ℕ) (_hd : d ≤ P.length - j), (T.induce {z}ᶜ).Reachable
          ⟨P.getVert (P.length - d), hne_z (P.length - d) (Nat.sub_le _ _) (by omega)⟩ b' := by
        intro d hd
        induction d with
        | zero =>
          have h0 : (⟨P.getVert (P.length - 0),
              hne_z (P.length - 0) (Nat.sub_le _ _) (by omega)⟩ : ({z}ᶜ : Set I)) = b' :=
            Subtype.ext (by simp [P])
          rw [h0]
        | succ d ihd =>
          have hidx : P.length - (d + 1) + 1 = P.length - d := by omega
          have hadj := hstep_comp (P.length - (d + 1)) (by omega) (by omega) (by omega)
          have hadj' : (T.induce {z}ᶜ).Adj
              ⟨P.getVert (P.length - (d + 1)), hne_z _ (Nat.sub_le _ _) (by omega)⟩
              ⟨P.getVert (P.length - d), hne_z _ (Nat.sub_le _ _) (by omega)⟩ := by
            simpa [hidx] using hadj
          exact (Adj.reachable hadj').trans (ihd (by omega))
      have hsub_eq : P.length - (P.length - j) = j := Nat.sub_sub_self hj_le'
      refine ⟨⟨P.getVert j, hne_z j hj_le' (by omega)⟩, ?_, rfl⟩
      change (T.induce {z}ᶜ).connectedComponentMk _ = C₂
      rw [← hb']
      have hr := hreach_j (P.length - j) le_rfl
      have hsub' : (⟨P.getVert (P.length - (P.length - j)),
          hne_z _ (Nat.sub_le _ _) (by omega)⟩ : ({z}ᶜ : Set I)) =
          ⟨P.getVert j, hne_z j hj_le' (by omega)⟩ := Subtype.ext (congrArg P.getVert hsub_eq)
      exact ConnectedComponent.eq.mpr (hsub' ▸ hr)
  exact resolve_dec_general hG hNice hXz_ne hclosed hbetween hR_shift hbase

/-- **Corollary `resolve_dec` (`arXiv:2303.10646`, `main.tex:296-305`)**: if `z` is a node of a nice
clique tree decomposition `(T, X)` of a connected graph `G`, `C₁ ≠ C₂` are two distinct connected
components of `T \ {z}`, and `S` resolves every pair `(u, v)` with `u ∈ (⋃_{i ∈ C₁} X i) ∪ X z`,
`v ∈ (⋃_{j ∈ C₂} X j) ∪ X z`, `d(u, X z) ≤ 2`, `d(v, X z) ≤ 2`, then `S` resolves every pair
`(u, v)` with `u ∈ ⋃_{i ∈ C₁} X i`, `v ∈ ⋃_{j ∈ C₂} X j`, and `|d(u, X z) - d(v, X z)| ≤ 1`. -/
theorem resolve_dec {G : SimpleGraph V} (hG : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hNice : IsNiceCliqueTreeDecomp G T X root)
    {z : I} (hXz_ne : (X z).Nonempty)
    {C₁ C₂ : (T.induce {z}ᶜ).ConnectedComponent} (hCne : C₁ ≠ C₂)
    {S : Set V}
    (hbase : ∀ u v,
      u ∈ (⋃ i ∈ Subtype.val '' C₁.supp, X i) ∪ X z →
      v ∈ (⋃ j ∈ Subtype.val '' C₂.supp, X j) ∪ X z →
      u ≠ v → distToSet G u (X z) ≤ 2 → distToSet G v (X z) ≤ 2 → SetResolves G S u v) :
    ∀ u v, u ∈ ⋃ i ∈ Subtype.val '' C₁.supp, X i →
      v ∈ ⋃ j ∈ Subtype.val '' C₂.supp, X j → u ≠ v →
      distToSet G u (X z) ≤ distToSet G v (X z) + 1 →
      distToSet G v (X z) ≤ distToSet G u (X z) + 1 →
      SetResolves G S u v :=
  fun u v hu hv hne h1 h2 ↦
    (resolve_dec_components hG hNice hXz_ne hCne (R := fun _ _ ↦ False)
      (fun _ _ _ _ _ h ↦ h) (fun x y hx hy hxy hdx hdy ↦ Or.inl (hbase x y hx hy hxy hdx hdy))
      u v hu hv hne h1 h2).resolve_right id

end TreeDecompResolving

end Papers.arxiv_2303_10646

