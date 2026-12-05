module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt DeVos, "Longer cycles in vertex
   transitive graphs", arXiv:2302.04255, https://arxiv.org/abs/2302.04255. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Cycle Splitting, Four-Segment Gluing, and Rerouting Identities

This module provides the cycle-decomposition and cycle-rerouting machinery used in Matt DeVos,
*Longer cycles in vertex transitive graphs* (`arXiv:2302.04255`):

- **Two-path cycle rerouting** (`main.tex:104`, proof of Lemma 3): given two cycles $C_1, C_2$ and
  two vertex-disjoint paths $P, P'$ internally disjoint from $V(C_1) \cup V(C_2)$ whose endpoints
  lie in avoiding arcs of $C_1 \setminus V(C_2)$ and $C_2 \setminus V(C_1)$, we construct two new
  cycles $C_1', C_2'$ satisfying the exact length-sum identity
  $$|V(C_1')| + |V(C_2')| = |V(C_1)| + |V(C_2)| + 2|E(P)| + 2|E(P')|$$
  (note: `main.tex:104` prints `$2|V(P)| + 2|V(P')|$` instead of `$2|E(P)| + 2|E(P')|$`; see
  `README.md#formalization-notes` and `two_path_rerouting_vertex_vs_edge_discrepancy`).
- **Avoiding-arc predecessor map** (`cyclePrevAnchor`): maps every vertex of $V(C) \setminus I$ to
  the immediately preceding vertex of $I$ along the cycle $C$, providing the $|I|$-bucket
  partition of components of $C \setminus I$ used in the pigeonhole step of Lemma 3
  (`main.tex:104`).
- **Single-path rerouting for $|V(C_1) \cap V(C_2)| = 2$**
  (`exists_two_cycles_of_two_inter_one_path`): given two cycles intersecting in exactly two
  vertices $\{x, y\}$ and a path $P$ in $X - \{x, y\}$ internally disjoint from
  $V(C_1) \cup V(C_2)$ between $V(C_1) \setminus \{x, y\}$ and $V(C_2) \setminus \{x, y\}$, we
  construct two cycles $D_1, D_2$ with $|V(D_1)| + |V(D_2)| = |V(C_1)| + |V(C_2)| + 2|E(P)|$,
  used for the $3$-connected longest-cycle intersection step of Babai's Theorem (`main.tex:95`).
-/

public section

namespace Papers.arxiv_2302_04255

open SimpleGraph

variable {V : Type*} {X : SimpleGraph V}

section PathAndCycleSplitting

private lemma mem_support_append_iff {a b c v : V} {p : X.Walk a b} {q : X.Walk b c} :
    v ∈ (p.append q).support ↔ v ∈ p.support ∨ v ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact .inl h
    · cases q with
      | nil =>
        have hv : v = b := by simpa using h
        exact .inl (hv ▸ p.end_mem_support)
      | cons _ r =>
        simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at h ⊢
        rcases h with rfl | ht
        · exact .inl p.end_mem_support
        · exact .inr ht

/-- Concatenating two simple paths `p : X.Walk a m` and `q : X.Walk m b` whose supports meet only
at their shared endpoint `m` yields a simple path `p.append q`. -/
theorem isPath_append_of_inter_eq_mid {a m b : V} {p : X.Walk a m} {q : X.Walk m b}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ v ∈ p.support, v ∈ q.support → v = m) :
    (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  intro v hvp hvqt
  have hvq : v ∈ q.support := List.mem_of_mem_tail hvqt
  have hvm : v = m := hinter v hvp hvq
  exact hq.start_notMem_tail_support (hvm ▸ hvqt)

/-- Rotating a cycle `c : X.Walk u u` to any vertex `v ∈ c.support` yields a cycle. -/
theorem isCycle_rotate [DecidableEq V] {u v : V} {c : X.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) : (c.rotate v hv).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨(Walk.rotate_edges c v hv).nodup_iff.mpr hc.edges_nodup⟩, ?_,
    (Walk.support_rotate c v hv).nodup_iff.mpr hc.support_nodup⟩
  intro hnil
  have hrot_nil : (c.rotate v hv).Nil := hnil ▸ Walk.Nil.nil
  exact hc.not_nil ((Walk.nil_rotate hv).mp hrot_nil)

/-- Along a cycle `c : X.Walk u u`, the prefix `c.takeUntil v hv` up to any vertex `v ≠ u` is a
simple path. -/
theorem isPath_takeUntil_of_isCycle [DecidableEq V] {u v : V} {c : X.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) (hvu : v ≠ u) :
    (c.takeUntil v hv).IsPath := by
  have hnnil : ¬ (c.dropUntil v hv).Nil := fun hnil ↦
    hvu (Walk.eq_of_length_eq_zero ((Walk.length_eq_zero_iff).mpr hnil))
  have hspec : (c.takeUntil v hv).append (c.dropUntil v hv) = c := Walk.take_spec c hv
  rw [← hspec] at hc
  exact Walk.IsCycle.isPath_of_append_left hnnil hc

/-- Along a cycle `c : X.Walk u u`, the suffix `c.dropUntil v hv` from any vertex `v ≠ u` back to
`u` is a simple path. -/
theorem isPath_dropUntil_of_isCycle [DecidableEq V] {u v : V} {c : X.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) (hvu : v ≠ u) :
    (c.dropUntil v hv).IsPath := by
  have hnnil : ¬ (c.takeUntil v hv).Nil := fun hnil ↦
    hvu (Walk.eq_of_length_eq_zero ((Walk.length_eq_zero_iff).mpr hnil)).symm
  have hspec : (c.takeUntil v hv).append (c.dropUntil v hv) = c := Walk.take_spec c hv
  rw [← hspec] at hc
  exact Walk.IsCycle.isPath_of_append_right hnnil hc

/-- Splitting a cycle `c` at any two distinct vertices `a, b ∈ c.support` yields two internally
disjoint simple paths `q₁, q₂ : X.Walk a b` whose lengths sum to `c.length` and whose supports
cover `c.support`. -/
theorem exists_split_cycle_of_ne {u a b : V} {c : X.Walk u u}
    (hc : c.IsCycle) (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b) :
    ∃ q₁ q₂ : X.Walk a b,
      q₁.IsPath ∧ q₂.IsPath ∧ q₁.InternallyDisjoint q₂ ∧
      q₁.length + q₂.length = c.length ∧
      (∀ v ∈ q₁.support, v ∈ c.support) ∧
      (∀ v ∈ q₂.support, v ∈ c.support) ∧
      (∀ v ∈ c.support, v ∈ q₁.support ∨ v ∈ q₂.support) := by
  classical
  let c' : X.Walk a a := c.rotate a ha
  have hc' : c'.IsCycle := isCycle_rotate hc ha
  have hb' : b ∈ c'.support := (Walk.mem_support_rotate_iff c a ha).mpr hb
  refine ⟨c'.takeUntil b hb', (c'.dropUntil b hb').reverse,
    isPath_takeUntil_of_isCycle hc' hb' hab.symm,
    (isPath_dropUntil_of_isCycle hc' hb' hab.symm).reverse,
    hc'.takeUntil_internallyDisjoint_dropUntil_reverse hb', ?_, ?_, ?_, ?_⟩
  · rw [Walk.length_reverse, ← Walk.length_append, Walk.take_spec, Walk.length_rotate]
  · intro v hv
    exact (Walk.mem_support_rotate_iff c a ha).mp (Walk.support_takeUntil_subset_support c' hb' hv)
  · intro v hv
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact (Walk.mem_support_rotate_iff c a ha).mp (Walk.support_dropUntil_subset_support c' hb' hv)
  · intro v hv
    have hv' : v ∈ c'.support := (Walk.mem_support_rotate_iff c a ha).mpr hv
    have hmem : v ∈ (c'.takeUntil b hb').support ∨ v ∈ (c'.dropUntil b hb').support := by
      have hspec := Walk.take_spec c' hb'
      rw [← hspec] at hv'
      exact mem_support_append_iff.mp hv'
    rcases hmem with h1 | h2
    · exact .inl h1
    · exact .inr (by rwa [Walk.support_reverse, List.mem_reverse])

/-- **Four-segment cycle gluing lemma**: given two vertex-disjoint simple paths
`q₁ : X.Walk a₁ a₂` and `q₂ : X.Walk b₁ b₂`, and two vertex-disjoint simple paths
`p₁ : X.Walk a₁ b₁` and `p₂ : X.Walk a₂ b₂` whose internal vertices avoid both `q₁` and `q₂`,
the closed walk `(q₁.append p₂).append (p₁.append q₂).reverse` is a simple cycle of length
`q₁.length + p₂.length + q₂.length + p₁.length`. -/
theorem isCycle_four_segment {a₁ a₂ b₁ b₂ : V}
    {q₁ : X.Walk a₁ a₂} {q₂ : X.Walk b₁ b₂}
    {p₁ : X.Walk a₁ b₁} {p₂ : X.Walk a₂ b₂}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hq_disj : q₁.support.Disjoint q₂.support)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp_disj : p₁.support.Disjoint p₂.support)
    (hp₁_int : ∀ v ∈ p₁.support, v ≠ a₁ → v ≠ b₁ → v ∉ q₁.support ∧ v ∉ q₂.support)
    (hp₂_int : ∀ v ∈ p₂.support, v ≠ a₂ → v ≠ b₂ → v ∉ q₁.support ∧ v ∉ q₂.support) :
    ((q₁.append p₂).append (p₁.append q₂).reverse).IsCycle ∧
      ((q₁.append p₂).append (p₁.append q₂).reverse).length =
        q₁.length + p₂.length + q₂.length + p₁.length := by
  have hw₁ : (q₁.append p₂).IsPath := by
    refine isPath_append_of_inter_eq_mid hq₁ hp₂ fun v hvq hvp ↦ ?_
    by_contra hva₂
    have hvb₂ : v ≠ b₂ := fun h ↦ hq_disj hvq (h ▸ q₂.end_mem_support)
    exact (hp₂_int v hvp hva₂ hvb₂).1 hvq
  have hw₂ : (p₁.append q₂).IsPath := by
    refine isPath_append_of_inter_eq_mid hp₁ hq₂ fun v hvp hvq ↦ ?_
    by_contra hvb₁
    have hva₁ : v ≠ a₁ := fun h ↦ hq_disj (h ▸ q₁.start_mem_support) hvq
    exact (hp₁_int v hvp hva₁ hvb₁).2 hvq
  have hint : (q₁.append p₂).InternallyDisjoint (p₁.append q₂) := by
    rw [Walk.internallyDisjoint_def]
    intro v hv₁ hv₂
    have hv₁' : v ∈ q₁.support ∨ v ∈ p₂.support := mem_support_append_iff.mp hv₁
    have hv₂' : v ∈ p₁.support ∨ v ∈ q₂.support := mem_support_append_iff.mp hv₂
    rcases hv₁' with hvq₁ | hvp₂ <;> rcases hv₂' with hvp₁ | hvq₂
    · by_cases hva₁ : v = a₁
      · exact .inl hva₁
      · have hvb₁ : v ≠ b₁ := fun h ↦ hq_disj hvq₁ (h ▸ q₂.start_mem_support)
        exact ((hp₁_int v hvp₁ hva₁ hvb₁).1 hvq₁).elim
    · exact (hq_disj hvq₁ hvq₂).elim
    · exact (hp_disj hvp₁ hvp₂).elim
    · by_cases hvb₂ : v = b₂
      · exact .inr hvb₂
      · have hva₂ : v ≠ a₂ := fun h ↦ hq_disj (h ▸ q₁.end_mem_support) hvq₂
        exact ((hp₂_int v hvp₂ hva₂ hvb₂).2 hvq₂).elim
  have hne : q₁.append p₂ ≠ p₁.append q₂ := by
    intro heq
    have ha₂_in : a₂ ∈ (q₁.append p₂).support :=
      mem_support_append_iff.mpr (.inl q₁.end_mem_support)
    rw [heq] at ha₂_in
    rcases mem_support_append_iff.mp ha₂_in with ha₂p₁ | ha₂q₂
    · exact hp_disj ha₂p₁ p₂.start_mem_support
    · exact hq_disj q₁.end_mem_support ha₂q₂
  refine ⟨hint.isCycle_append_reverse hw₁ hw₂ hne, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  omega

/-- **Two-path cycle rerouting** (`main.tex:104`, proof of Lemma 3):
Given two cycles $C_1, C_2$ split at pairs $(a_1, a_2)$ and $(b_1, b_2)$ into paths
$(q_{1,M}, q_{1,R})$ and $(q_{2,M}, q_{2,R})$ where $q_{1,M}$ avoids $V(C_2)$ and $q_{2,M}$ avoids
$V(C_1)$, together with two vertex-disjoint paths $P_1 : a_1 \leadsto b_1$ and
$P_2 : a_2 \leadsto b_2$ internally disjoint from $V(C_1) \cup V(C_2)$, there exist two cycles
$C_1', C_2'$ whose lengths satisfy
$$|V(C_1')| + |V(C_2')| = |V(C_1)| + |V(C_2)| + 2|E(P_1)| + 2|E(P_2)|.$$ -/
theorem exists_two_cycles_of_two_paths_rerouting {u₁ u₂ a₁ a₂ b₁ b₂ : V}
    {c₁ : X.Walk u₁ u₁} {c₂ : X.Walk u₂ u₂}
    {q₁M q₁R : X.Walk a₁ a₂} {q₂M q₂R : X.Walk b₁ b₂}
    {p₁ : X.Walk a₁ b₁} {p₂ : X.Walk a₂ b₂}
    (hq₁M : q₁M.IsPath) (hq₁R : q₁R.IsPath) (hq₁_len : q₁M.length + q₁R.length = c₁.length)
    (hq₁M_sub : ∀ v ∈ q₁M.support, v ∈ c₁.support)
    (hq₁R_sub : ∀ v ∈ q₁R.support, v ∈ c₁.support)
    (hq₁M_avoid : ∀ v ∈ q₁M.support, v ∉ c₂.support)
    (hq₂M : q₂M.IsPath) (hq₂R : q₂R.IsPath) (hq₂_len : q₂M.length + q₂R.length = c₂.length)
    (hq₂M_sub : ∀ v ∈ q₂M.support, v ∈ c₂.support)
    (hq₂R_sub : ∀ v ∈ q₂R.support, v ∈ c₂.support)
    (hq₂M_avoid : ∀ v ∈ q₂M.support, v ∉ c₁.support)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp_disj : p₁.support.Disjoint p₂.support)
    (hp₁_int : ∀ v ∈ p₁.support, v ≠ a₁ → v ≠ b₁ → v ∉ c₁.support ∧ v ∉ c₂.support)
    (hp₂_int : ∀ v ∈ p₂.support, v ≠ a₂ → v ≠ b₂ → v ∉ c₁.support ∧ v ∉ c₂.support) :
    ∃ (c₁' : X.Walk a₁ a₁) (c₂' : X.Walk b₁ b₁),
      c₁'.IsCycle ∧ c₂'.IsCycle ∧
      c₁'.length + c₂'.length = c₁.length + c₂.length + 2 * p₁.length + 2 * p₂.length := by
  have h1 := isCycle_four_segment hq₁R hq₂M
    (fun v hv1 hv2 ↦ hq₂M_avoid v hv2 (hq₁R_sub v hv1))
    hp₁ hp₂ hp_disj
    (fun v hv hne1 hne2 ↦
      ⟨fun h ↦ (hp₁_int v hv hne1 hne2).1 (hq₁R_sub v h),
       fun h ↦ (hp₁_int v hv hne1 hne2).2 (hq₂M_sub v h)⟩)
    (fun v hv hne1 hne2 ↦
      ⟨fun h ↦ (hp₂_int v hv hne1 hne2).1 (hq₁R_sub v h),
       fun h ↦ (hp₂_int v hv hne1 hne2).2 (hq₂M_sub v h)⟩)
  have h2 := isCycle_four_segment hq₂R hq₁M
    (fun v hv1 hv2 ↦ hq₁M_avoid v hv2 (hq₂R_sub v hv1))
    hp₁.reverse hp₂.reverse
    (fun v hv1 hv2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hv1 hv2
      exact hp_disj hv1 hv2)
    (fun v hv hne1 hne2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact ⟨fun h ↦ (hp₁_int v hv hne2 hne1).2 (hq₂R_sub v h),
             fun h ↦ (hp₁_int v hv hne2 hne1).1 (hq₁M_sub v h)⟩)
    (fun v hv hne1 hne2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact ⟨fun h ↦ (hp₂_int v hv hne2 hne1).2 (hq₂R_sub v h),
             fun h ↦ (hp₂_int v hv hne2 hne1).1 (hq₁M_sub v h)⟩)
  refine ⟨_, _, h1.1, h2.1, ?_⟩
  rw [h1.2, h2.2, Walk.length_reverse, Walk.length_reverse]
  omega

/-- No two longest cycles in a finite graph can admit a two-path avoiding-arc rerouting. -/
theorem not_two_paths_rerouting_of_circumference [Finite V] {u₁ u₂ a₁ a₂ b₁ b₂ : V}
    {c₁ : X.Walk u₁ u₁} {c₂ : X.Walk u₂ u₂}
    (hlen₁ : c₁.length = X.circumference) (hlen₂ : c₂.length = X.circumference)
    {q₁M q₁R : X.Walk a₁ a₂} {q₂M q₂R : X.Walk b₁ b₂}
    {p₁ : X.Walk a₁ b₁} {p₂ : X.Walk a₂ b₂}
    (hq₁M : q₁M.IsPath) (hq₁R : q₁R.IsPath) (hq₁_len : q₁M.length + q₁R.length = c₁.length)
    (hq₁M_sub : ∀ v ∈ q₁M.support, v ∈ c₁.support)
    (hq₁R_sub : ∀ v ∈ q₁R.support, v ∈ c₁.support)
    (hq₁M_avoid : ∀ v ∈ q₁M.support, v ∉ c₂.support)
    (hq₂M : q₂M.IsPath) (hq₂R : q₂R.IsPath) (hq₂_len : q₂M.length + q₂R.length = c₂.length)
    (hq₂M_sub : ∀ v ∈ q₂M.support, v ∈ c₂.support)
    (hq₂R_sub : ∀ v ∈ q₂R.support, v ∈ c₂.support)
    (hq₂M_avoid : ∀ v ∈ q₂M.support, v ∉ c₁.support)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp_disj : p₁.support.Disjoint p₂.support)
    (hp₁_int : ∀ v ∈ p₁.support, v ≠ a₁ → v ≠ b₁ → v ∉ c₁.support ∧ v ∉ c₂.support)
    (hp₂_int : ∀ v ∈ p₂.support, v ≠ a₂ → v ≠ b₂ → v ∉ c₁.support ∧ v ∉ c₂.support) :
    False := by
  obtain ⟨c₁', c₂', hc₁', hc₂', hsum⟩ :=
    exists_two_cycles_of_two_paths_rerouting
      hq₁M hq₁R hq₁_len hq₁M_sub hq₁R_sub hq₁M_avoid
      hq₂M hq₂R hq₂_len hq₂M_sub hq₂R_sub hq₂M_avoid
      hp₁ hp₂ hp_disj hp₁_int hp₂_int
  have hle₁ : c₁'.length ≤ X.circumference :=
    (show X.HasCycleOfLength c₁'.length from ⟨a₁, c₁', hc₁', rfl⟩).le_circumference
  have hle₂ : c₂'.length ≤ X.circumference :=
    (show X.HasCycleOfLength c₂'.length from ⟨b₁, c₂', hc₂', rfl⟩).le_circumference
  have hab₁ : a₁ ≠ b₁ := fun h ↦
    hq₁M_avoid a₁ q₁M.start_mem_support (h ▸ hq₂M_sub b₁ q₂M.start_mem_support)
  have hp₁_pos : 0 < p₁.length := by
    by_contra h0
    have h0' : p₁.length = 0 := by omega
    exact hab₁ (Walk.eq_of_length_eq_zero h0')
  omega

/-- **Erratum check (`main.tex:104`, proof of Lemma 3)**: in the two-path rerouting identity,
because every path $P$ has $|V(P)| = |E(P)| + 1$, the actual sum of cycle vertex counts satisfies
$|V(C_1')| + |V(C_2')| = |V(C_1)| + |V(C_2)| + 2|V(P_1)| + 2|V(P_2)| - 4$, which differs by $4$ from
the formula $|V(C_1)| + |V(C_2)| + 2|V(P_1)| + 2|V(P_2)|$ printed in `main.tex:104`. -/
theorem two_path_rerouting_vertex_vs_edge_discrepancy {a₁ a₂ b₁ b₂ : V}
    {p₁ : X.Walk a₁ b₁} {p₂ : X.Walk a₂ b₂} (n₁ n₂ : ℕ) :
    n₁ + n₂ + 2 * p₁.length + 2 * p₂.length + 4 =
      n₁ + n₂ + 2 * p₁.support.length + 2 * p₂.support.length := by
  rw [p₁.length_support, p₂.length_support]
  omega

end PathAndCycleSplitting

section AvoidingArcAnchor

private lemma getVert_inj_of_isCycle {u : V} {c : X.Walk u u} (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have hnd : c.support.dropLast.Nodup := hc.nodup_dropLast_support
  have hlen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, c.length_support, Nat.add_sub_cancel]
  have hget : ∀ {k : ℕ} (hk : k < c.length),
      c.support.dropLast[k]'(by omega) = c.getVert k := by
    intro k hk
    rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem c (by omega)]
  have hget_eq :
      c.support.dropLast[i]'(by omega) = c.support.dropLast[j]'(by omega) := by
    rw [hget hi, hget hj, heq]
  have hfin : (⟨i, by omega⟩ : Fin c.support.dropLast.length) = ⟨j, by omega⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) hget_eq
  exact congrArg Fin.val hfin

/-- Given a closed walk `c : X.Walk u u` and a finite vertex set `I : Finset V`,
`cyclePrevAnchorIdx c I v` is the largest step index `i < (c.takeUntil v hv).length` with
`c.getVert i ∈ I` (defaulting to `0` when no such index exists). -/
def cyclePrevAnchorIdx [DecidableEq V] {u : V} (c : X.Walk u u) (I : Finset V) (v : V) : ℕ :=
  if hv : v ∈ c.support then
    let S := (Finset.range (c.takeUntil v hv).length).filter fun i ↦ c.getVert i ∈ I
    if hS : S.Nonempty then S.max' hS else 0
  else 0

/-- Definitional expansion of `cyclePrevAnchorIdx`. -/
theorem cyclePrevAnchorIdx_def [DecidableEq V] {u : V} (c : X.Walk u u) (I : Finset V) (v : V) :
    cyclePrevAnchorIdx c I v =
      if hv : v ∈ c.support then
        let S := (Finset.range (c.takeUntil v hv).length).filter fun i ↦ c.getVert i ∈ I
        if hS : S.Nonempty then S.max' hS else 0
      else 0 := by
  rfl

/-- The vertex of `I` immediately preceding `v` along a cycle `c : X.Walk u u` (with `u ∈ I`). -/
def cyclePrevAnchor [DecidableEq V] {u : V} (c : X.Walk u u) (I : Finset V) (v : V) : V :=
  c.getVert (cyclePrevAnchorIdx c I v)

/-- Definitional expansion of `cyclePrevAnchor`. -/
theorem cyclePrevAnchor_def [DecidableEq V] {u : V} (c : X.Walk u u) (I : Finset V) (v : V) :
    cyclePrevAnchor c I v = c.getVert (cyclePrevAnchorIdx c I v) := by
  rfl

private lemma cyclePrevAnchorIdx_spec [DecidableEq V] {u : V} {c : X.Walk u u}
    {I : Finset V} (huI : u ∈ I) {v : V} (hv : v ∈ c.support) (hvI : v ∉ I) :
    cyclePrevAnchorIdx c I v < (c.takeUntil v hv).length ∧
      c.getVert (cyclePrevAnchorIdx c I v) ∈ I ∧
      ∀ r, cyclePrevAnchorIdx c I v < r → r < (c.takeUntil v hv).length → c.getVert r ∉ I := by
  have hvu : v ≠ u := fun h ↦ hvI (h ▸ huI)
  have hk_pos : 0 < (c.takeUntil v hv).length := by
    by_contra h0
    have hnil : (c.takeUntil v hv).Nil := Walk.length_eq_zero_iff.mp (by omega)
    exact hvu ((Walk.nil_takeUntil c hv).mp hnil).symm
  let S := (Finset.range (c.takeUntil v hv).length).filter fun i ↦ c.getVert i ∈ I
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Walk.getVert_zero]
    exact ⟨hk_pos, huI⟩
  have hS : S.Nonempty := ⟨0, h0S⟩
  have hidx : cyclePrevAnchorIdx c I v = S.max' hS := by
    simp [cyclePrevAnchorIdx_def, hv, S, hS]
  rw [hidx]
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨hmem.1, hmem.2, fun r hr1 hr2 hrI ↦ ?_⟩
  have hrS : r ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hr2, hrI⟩
  have hle := Finset.le_max' S r hrS
  omega

/-- For any vertex `v ∈ c.support \ I` along a cycle `c : X.Walk u u` rooted at `u ∈ I`,
`cyclePrevAnchor c I v` lies in `I`. -/
theorem cyclePrevAnchor_mem [DecidableEq V] {u : V} {c : X.Walk u u}
    {I : Finset V} (huI : u ∈ I) {v : V} (hv : v ∈ c.support) (hvI : v ∉ I) :
    cyclePrevAnchor c I v ∈ I :=
  (cyclePrevAnchorIdx_spec huI hv hvI).2.1

private lemma exists_avoiding_split_of_lt [DecidableEq V] {u a b : V} {c : X.Walk u u}
    (hc : c.IsCycle) {I : Finset V} (ha : a ∈ c.support) (hb : b ∈ c.support)
    (haI : a ∉ I) (hbI : b ∉ I)
    (hlt : (c.takeUntil a ha).length < (c.takeUntil b hb).length)
    (hnoI : ∀ r, (c.takeUntil a ha).length < r → r < (c.takeUntil b hb).length →
      c.getVert r ∉ I) :
    ∃ qM qR : X.Walk a b,
      qM.IsPath ∧ qR.IsPath ∧ qM.length + qR.length = c.length ∧
      (∀ v ∈ qM.support, v ∈ c.support) ∧
      (∀ v ∈ qR.support, v ∈ c.support) ∧
      (∀ v ∈ qM.support, v ∉ I) := by
  let i₁ := (c.takeUntil a ha).length
  let i₂ := (c.takeUntil b hb).length
  have hbu : b ≠ u := by
    intro hbu
    have h0 : i₂ = 0 := by simp [i₂, hbu]
    omega
  have ha_in_tb : a ∈ (c.takeUntil b hb).support := by
    rw [Walk.mem_support_iff_exists_getVert]
    refine ⟨i₁, ?_, by omega⟩
    rw [Walk.getVert_takeUntil hb (by omega)]
    exact Walk.getVert_length_takeUntil ha
  let p₁ : X.Walk u a := (c.takeUntil b hb).takeUntil a ha_in_tb
  let qM : X.Walk a b := (c.takeUntil b hb).dropUntil a ha_in_tb
  let p₃ : X.Walk b u := c.dropUntil b hb
  have hp₁_eq : p₁ = c.takeUntil a ha := Walk.takeUntil_takeUntil c hb ha_in_tb
  have h12 : p₁.append qM = c.takeUntil b hb := Walk.take_spec (c.takeUntil b hb) ha_in_tb
  have h123 : (p₁.append qM).append p₃ = c := by
    rw [h12]
    exact Walk.take_spec c hb
  have htb_path : (c.takeUntil b hb).IsPath := isPath_takeUntil_of_isCycle hc hb hbu
  have hqM_path : qM.IsPath := (h12.symm ▸ htb_path).of_append_right
  have hab : a ≠ b := by
    rintro rfl
    omega
  have hqM_nnil : ¬ qM.Nil := fun hnil ↦
    hab (Walk.eq_of_length_eq_zero (Walk.length_eq_zero_iff.mpr hnil))
  have hc_assoc : (p₁.append (qM.append p₃)).IsCycle := by
    rw [Walk.append_assoc, h123]
    exact hc
  have hqR_path : (p₃.append p₁).reverse.IsPath :=
    (Walk.IsCycle.isPath_append_of_append_append hc_assoc hqM_nnil).reverse
  refine ⟨qM, (p₃.append p₁).reverse, hqM_path, hqR_path, ?_, ?_, ?_, ?_⟩
  · have hlen := congrArg Walk.length h123
    simp only [Walk.length_append, Walk.length_reverse] at hlen ⊢
    omega
  · intro v hv
    exact Walk.support_takeUntil_subset_support c hb
      (Walk.support_dropUntil_subset_support (c.takeUntil b hb) ha_in_tb hv)
  · intro v hv
    rw [Walk.support_reverse, List.mem_reverse] at hv
    rcases mem_support_append_iff.mp hv with h1 | h2
    · exact Walk.support_dropUntil_subset_support c hb h1
    · rw [hp₁_eq] at h2
      exact Walk.support_takeUntil_subset_support c ha h2
  · intro v hv
    obtain ⟨m, hvm, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hm_len : p₁.length + qM.length = i₂ := by
      simpa [i₂, Walk.length_append] using congrArg Walk.length h12
    have hp₁_len : p₁.length = i₁ := congrArg Walk.length hp₁_eq
    have hgv : qM.getVert m = c.getVert (i₁ + m) := by
      have h1 : (p₁.append qM).getVert (i₁ + m) = qM.getVert m := by
        rw [Walk.getVert_append, hp₁_len]
        have hnot : ¬ (i₁ + m < i₁) := by omega
        simp [hnot]
      rw [← h1, h12, Walk.getVert_takeUntil hb (by omega)]
    rw [hgv] at hvm
    subst hvm
    have hga : c.getVert i₁ = a := Walk.getVert_length_takeUntil ha
    have hgb : c.getVert i₂ = b := Walk.getVert_length_takeUntil hb
    by_cases hm0 : m = 0
    · rw [hm0, add_zero, hga]
      exact haI
    · by_cases hm2 : i₁ + m = i₂
      · rw [hm2, hgb]
        exact hbI
      · exact hnoI (i₁ + m) (by omega) (by omega)

/-- **Avoiding-arc split from equal anchors (`main.tex:104`, Lemma 3)**:
If two distinct vertices `a, b ∈ c.support \ I` along a cycle `c : X.Walk u u` (with `u ∈ I`) have
the same predecessor anchor `cyclePrevAnchor c I a = cyclePrevAnchor c I b`, then `c` splits at
`a, b` into two simple paths `qM, qR : X.Walk a b` with `qM.length + qR.length = c.length` such
that `qM` completely avoids `I`. -/
theorem exists_avoiding_split_of_cyclePrevAnchor_eq [DecidableEq V] {u a b : V}
    {c : X.Walk u u} (hc : c.IsCycle) {I : Finset V} (huI : u ∈ I)
    (ha : a ∈ c.support) (hb : b ∈ c.support) (haI : a ∉ I) (hbI : b ∉ I)
    (hab : a ≠ b) (hanc : cyclePrevAnchor c I a = cyclePrevAnchor c I b) :
    ∃ qM qR : X.Walk a b,
      qM.IsPath ∧ qR.IsPath ∧ qM.length + qR.length = c.length ∧
      (∀ v ∈ qM.support, v ∈ c.support) ∧
      (∀ v ∈ qR.support, v ∈ c.support) ∧
      (∀ v ∈ qM.support, v ∉ I) := by
  have hau : a ≠ u := fun h ↦ haI (h ▸ huI)
  have hbu : b ≠ u := fun h ↦ hbI (h ▸ huI)
  have hspec_a := cyclePrevAnchorIdx_spec huI ha haI
  have hspec_b := cyclePrevAnchorIdx_spec huI hb hbI
  have hia_lt : (c.takeUntil a ha).length < c.length := Walk.length_takeUntil_lt_length ha hau
  have hib_lt : (c.takeUntil b hb).length < c.length := Walk.length_takeUntil_lt_length hb hbu
  have hidx_eq : cyclePrevAnchorIdx c I a = cyclePrevAnchorIdx c I b :=
    getVert_inj_of_isCycle hc (by omega) (by omega) hanc
  have hne_len : (c.takeUntil a ha).length ≠ (c.takeUntil b hb).length := by
    intro heq
    have h1 := Walk.getVert_length_takeUntil ha
    have h2 := Walk.getVert_length_takeUntil hb
    rw [heq] at h1
    exact hab (h1.symm.trans h2)
  rcases lt_or_gt_of_ne hne_len with hlt | hgt
  · refine exists_avoiding_split_of_lt hc ha hb haI hbI hlt fun r hr1 hr2 ↦ ?_
    exact hspec_b.2.2 r (by omega) hr2
  · obtain ⟨qM, qR, hqM, hqR, hlen, hsubM, hsubR, havoid⟩ :=
      exists_avoiding_split_of_lt hc hb ha hbI haI hgt fun r hr1 hr2 ↦
        hspec_a.2.2 r (by omega) hr2
    refine ⟨qM.reverse, qR.reverse, hqM.reverse, hqR.reverse, ?_, ?_, ?_, ?_⟩
    · rw [Walk.length_reverse, Walk.length_reverse, hlen]
    · intro v hv
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact hsubM v hv
    · intro v hv
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact hsubR v hv
    · intro v hv
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact havoid v hv

end AvoidingArcAnchor

section TwoIntersectionRerouting

private lemma exists_two_cycles_of_two_inter_one_path_aux
    {u₁ u₂ x y a b : V} {c₁ : X.Walk u₁ u₁} {c₂ : X.Walk u₂ u₂}
    {A₁ A₂ B₁ B₂ : X.Walk x y} {p : X.Walk a b}
    (hA₁ : A₁.IsPath) (hA₂ : A₂.IsPath) (hA_int : A₁.InternallyDisjoint A₂)
    (hA_len : A₁.length + A₂.length = c₁.length)
    (hA₁_sub : ∀ v ∈ A₁.support, v ∈ c₁.support) (hA₂_sub : ∀ v ∈ A₂.support, v ∈ c₁.support)
    (hB₁ : B₁.IsPath) (hB₂ : B₂.IsPath) (hB_int : B₁.InternallyDisjoint B₂)
    (hB_len : B₁.length + B₂.length = c₂.length)
    (hB₁_sub : ∀ v ∈ B₁.support, v ∈ c₂.support) (hB₂_sub : ∀ v ∈ B₂.support, v ∈ c₂.support)
    (hinter : ∀ v, v ∈ c₁.support → v ∈ c₂.support → v = x ∨ v = y)
    (haA₁ : a ∈ A₁.support) (ha₂ : a ∉ c₂.support)
    (hbB₁ : b ∈ B₁.support) (hb₁ : b ∉ c₁.support)
    (hx₂ : x ∈ c₂.support) (hy₁ : y ∈ c₁.support)
    (hp : p.IsPath)
    (hp_int : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ c₁.support ∧ v ∉ c₂.support) :
    ∃ (d₁ d₂ : X.Walk a a),
      d₁.IsCycle ∧ d₂.IsCycle ∧
      d₁.length + d₂.length = c₁.length + c₂.length + 2 * p.length := by
  classical
  have hx₁ : x ∈ c₁.support := hA₁_sub x A₁.start_mem_support
  have hy₂ : y ∈ c₂.support := hB₁_sub y B₁.end_mem_support
  have hax : a ≠ x := fun h ↦ ha₂ (h ▸ hx₂)
  have hay : a ≠ y := fun h ↦ ha₂ (h ▸ hy₂)
  have hbx : b ≠ x := fun h ↦ hb₁ (h ▸ hx₁)
  have hby : b ≠ y := fun h ↦ hb₁ (h ▸ hy₁)
  let A₁x : X.Walk a x := (A₁.takeUntil a haA₁).reverse
  let A₁y : X.Walk a y := A₁.dropUntil a haA₁
  let B₁x : X.Walk b x := (B₁.takeUntil b hbB₁).reverse
  let B₁y : X.Walk b y := B₁.dropUntil b hbB₁
  have hA₁_spec : (A₁.takeUntil a haA₁).append A₁y = A₁ := Walk.take_spec A₁ haA₁
  have hB₁_spec : (B₁.takeUntil b hbB₁).append B₁y = B₁ := Walk.take_spec B₁ hbB₁
  have hA₁_app : ((A₁.takeUntil a haA₁).append A₁y).IsPath := by
    rw [hA₁_spec]
    exact hA₁
  have hB₁_app : ((B₁.takeUntil b hbB₁).append B₁y).IsPath := by
    rw [hB₁_spec]
    exact hB₁
  have hA₁x_p : A₁x.IsPath := hA₁_app.of_append_left.reverse
  have hA₁y_p : A₁y.IsPath := hA₁_app.of_append_right
  have hB₁x_p : B₁x.IsPath := hB₁_app.of_append_left.reverse
  have hB₁y_p : B₁y.IsPath := hB₁_app.of_append_right
  have hA₁x_not_y : y ∉ A₁x.support := by
    intro hy
    rw [Walk.support_reverse, List.mem_reverse] at hy
    exact Walk.IsPath.ne_of_mem_support_of_append hA₁_app hay.symm hy A₁y.end_mem_support rfl
  have hA₁y_not_x : x ∉ A₁y.support := by
    intro hx
    exact Walk.IsPath.ne_of_mem_support_of_append hA₁_app hax.symm
      (A₁.takeUntil a haA₁).start_mem_support hx rfl
  have hB₁x_not_y : y ∉ B₁x.support := by
    intro hy
    rw [Walk.support_reverse, List.mem_reverse] at hy
    exact Walk.IsPath.ne_of_mem_support_of_append hB₁_app hby.symm hy B₁y.end_mem_support rfl
  have hB₁y_not_x : x ∉ B₁y.support := by
    intro hx
    exact Walk.IsPath.ne_of_mem_support_of_append hB₁_app hbx.symm
      (B₁.takeUntil b hbB₁).start_mem_support hx rfl
  have hA₁x_sub : ∀ v ∈ A₁x.support, v ∈ c₁.support := fun v hv ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact hA₁_sub v (Walk.support_takeUntil_subset_support A₁ haA₁ hv)
  have hA₁y_sub : ∀ v ∈ A₁y.support, v ∈ c₁.support := fun v hv ↦
    hA₁_sub v (Walk.support_dropUntil_subset_support A₁ haA₁ hv)
  have hB₁x_sub : ∀ v ∈ B₁x.support, v ∈ c₂.support := fun v hv ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact hB₁_sub v (Walk.support_takeUntil_subset_support B₁ hbB₁ hv)
  have hB₁y_sub : ∀ v ∈ B₁y.support, v ∈ c₂.support := fun v hv ↦
    hB₁_sub v (Walk.support_dropUntil_subset_support B₁ hbB₁ hv)
  have hB₂_B₁y : (B₂.append B₁y.reverse).IsPath := by
    refine isPath_append_of_inter_eq_mid hB₂ hB₁y_p.reverse fun v hv2 hv1 ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hv1
    have hvB₁ : v ∈ B₁.support := Walk.support_dropUntil_subset_support B₁ hbB₁ hv1
    rcases (Walk.internallyDisjoint_def.mp hB_int) v hvB₁ hv2 with rfl | rfl
    · exact (hB₁y_not_x hv1).elim
    · rfl
  let w₁ : X.Walk a b := A₁x.append (B₂.append B₁y.reverse)
  have hw₁_p : w₁.IsPath := by
    refine isPath_append_of_inter_eq_mid hA₁x_p hB₂_B₁y fun v hvA hvB ↦ ?_
    have hv1 : v ∈ c₁.support := hA₁x_sub v hvA
    have hv2 : v ∈ c₂.support := by
      rcases mem_support_append_iff.mp hvB with h1 | h2
      · exact hB₂_sub v h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2
        exact hB₁y_sub v h2
    rcases hinter v hv1 hv2 with rfl | rfl
    · rfl
    · exact (hA₁x_not_y hvA).elim
  have hw₁_sub : ∀ v ∈ w₁.support, v ∈ c₁.support ∨ v ∈ c₂.support := fun v hv ↦ by
    rcases mem_support_append_iff.mp hv with h1 | h2
    · exact .inl (hA₁x_sub v h1)
    · rcases mem_support_append_iff.mp h2 with h21 | h22
      · exact .inr (hB₂_sub v h21)
      · rw [Walk.support_reverse, List.mem_reverse] at h22
        exact .inr (hB₁y_sub v h22)
  have hw₁_int : w₁.InternallyDisjoint p := by
    rw [Walk.internallyDisjoint_def]
    intro v hvw hvp
    by_contra hne
    push Not at hne
    rcases hw₁_sub v hvw with h1 | h2
    · exact (hp_int v hvp hne.1 hne.2).1 h1
    · exact (hp_int v hvp hne.1 hne.2).2 h2
  have hx_not_p : x ∉ p.support := fun hxp ↦ (hp_int x hxp hax.symm hbx.symm).1 hx₁
  have hw₁_ne : w₁ ≠ p := fun heq ↦
    hx_not_p (heq ▸ mem_support_append_iff.mpr (.inl A₁x.end_mem_support))
  have hA₁y_A₂ : (A₁y.append A₂.reverse).IsPath := by
    refine isPath_append_of_inter_eq_mid hA₁y_p hA₂.reverse fun v hv1 hv2 ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hv2
    have hvA₁ : v ∈ A₁.support := Walk.support_dropUntil_subset_support A₁ haA₁ hv1
    rcases (Walk.internallyDisjoint_def.mp hA_int) v hvA₁ hv2 with rfl | rfl
    · exact (hA₁y_not_x hv1).elim
    · rfl
  let w₂ : X.Walk a b := (A₁y.append A₂.reverse).append B₁x.reverse
  have hw₂_p : w₂.IsPath := by
    refine isPath_append_of_inter_eq_mid hA₁y_A₂ hB₁x_p.reverse fun v hvA hvB ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hvB
    have hv1 : v ∈ c₁.support := by
      rcases mem_support_append_iff.mp hvA with h1 | h2
      · exact hA₁y_sub v h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2
        exact hA₂_sub v h2
    have hv2 : v ∈ c₂.support := hB₁x_sub v hvB
    rcases hinter v hv1 hv2 with rfl | rfl
    · rfl
    · exact (hB₁x_not_y hvB).elim
  have hw₂_sub : ∀ v ∈ w₂.support, v ∈ c₁.support ∨ v ∈ c₂.support := fun v hv ↦ by
    rcases mem_support_append_iff.mp hv with h1 | h2
    · rcases mem_support_append_iff.mp h1 with h11 | h12
      · exact .inl (hA₁y_sub v h11)
      · rw [Walk.support_reverse, List.mem_reverse] at h12
        exact .inl (hA₂_sub v h12)
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact .inr (hB₁x_sub v h2)
  have hw₂_int : w₂.InternallyDisjoint p := by
    rw [Walk.internallyDisjoint_def]
    intro v hvw hvp
    by_contra hne
    push Not at hne
    rcases hw₂_sub v hvw with h1 | h2
    · exact (hp_int v hvp hne.1 hne.2).1 h1
    · exact (hp_int v hvp hne.1 hne.2).2 h2
  have hw₂_ne : w₂ ≠ p := fun heq ↦
    hx_not_p (heq ▸ mem_support_append_iff.mpr (.inl (A₁y.append A₂.reverse).end_mem_support))
  refine ⟨w₁.append p.reverse, w₂.append p.reverse,
    hw₁_int.isCycle_append_reverse hw₁_p hp hw₁_ne,
    hw₂_int.isCycle_append_reverse hw₂_p hp hw₂_ne, ?_⟩
  have hA₁_len : A₁x.length + A₁y.length = A₁.length := by
    simp only [A₁x, A₁y, Walk.length_reverse, ← Walk.length_append, hA₁_spec]
  have hB₁_len : B₁x.length + B₁y.length = B₁.length := by
    simp only [B₁x, B₁y, Walk.length_reverse, ← Walk.length_append, hB₁_spec]
  simp only [w₁, w₂, Walk.length_append, Walk.length_reverse]
  omega

/-- **Single-path cycle rerouting for $|V(C_1) \cap V(C_2)| = 2$** (`main.tex:95`):
Given two cycles $C_1, C_2$ whose vertex sets intersect in $\{x, y\}$ ($x \ne y$) and a simple path
$P : a \leadsto b$ internally disjoint from $V(C_1) \cup V(C_2)$ with
$a \in V(C_1) \setminus V(C_2)$ and $b \in V(C_2) \setminus V(C_1)$, there exist two cycles
$D_1, D_2$ whose lengths satisfy $|V(D_1)| + |V(D_2)| = |V(C_1)| + |V(C_2)| + 2|E(P)|$. -/
theorem exists_two_cycles_of_two_inter_one_path
    {u₁ u₂ x y a b : V} {c₁ : X.Walk u₁ u₁} {c₂ : X.Walk u₂ u₂} {p : X.Walk a b}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hxy : x ≠ y)
    (hx₁ : x ∈ c₁.support) (hy₁ : y ∈ c₁.support)
    (hx₂ : x ∈ c₂.support) (hy₂ : y ∈ c₂.support)
    (hinter : ∀ v, v ∈ c₁.support → v ∈ c₂.support → v = x ∨ v = y)
    (ha₁ : a ∈ c₁.support) (ha₂ : a ∉ c₂.support)
    (hb₂ : b ∈ c₂.support) (hb₁ : b ∉ c₁.support)
    (hp : p.IsPath)
    (hp_int : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ c₁.support ∧ v ∉ c₂.support) :
    ∃ (d₁ d₂ : X.Walk a a),
      d₁.IsCycle ∧ d₂.IsCycle ∧
      d₁.length + d₂.length = c₁.length + c₂.length + 2 * p.length := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA_int, hA_len, hA₁_sub, hA₂_sub, hA_cov⟩ :=
    exists_split_cycle_of_ne hc₁ hx₁ hy₁ hxy
  obtain ⟨B₁, B₂, hB₁, hB₂, hB_int, hB_len, hB₁_sub, hB₂_sub, hB_cov⟩ :=
    exists_split_cycle_of_ne hc₂ hx₂ hy₂ hxy
  rcases hA_cov a ha₁ with haA₁ | haA₂ <;> rcases hB_cov b hb₂ with hbB₁ | hbB₂
  · exact exists_two_cycles_of_two_inter_one_path_aux
      hA₁ hA₂ hA_int hA_len hA₁_sub hA₂_sub
      hB₁ hB₂ hB_int hB_len hB₁_sub hB₂_sub
      hinter haA₁ ha₂ hbB₁ hb₁ hx₂ hy₁ hp hp_int
  · exact exists_two_cycles_of_two_inter_one_path_aux
      hA₁ hA₂ hA_int hA_len hA₁_sub hA₂_sub
      hB₂ hB₁ hB_int.symm (by omega) hB₂_sub hB₁_sub
      hinter haA₁ ha₂ hbB₂ hb₁ hx₂ hy₁ hp hp_int
  · exact exists_two_cycles_of_two_inter_one_path_aux
      hA₂ hA₁ hA_int.symm (by omega) hA₂_sub hA₁_sub
      hB₁ hB₂ hB_int hB_len hB₁_sub hB₂_sub
      hinter haA₂ ha₂ hbB₁ hb₁ hx₂ hy₁ hp hp_int
  · exact exists_two_cycles_of_two_inter_one_path_aux
      hA₂ hA₁ hA_int.symm (by omega) hA₂_sub hA₁_sub
      hB₂ hB₁ hB_int.symm (by omega) hB₂_sub hB₁_sub
      hinter haA₂ ha₂ hbB₂ hb₁ hx₂ hy₁ hp hp_int

end TwoIntersectionRerouting

end Papers.arxiv_2302_04255
