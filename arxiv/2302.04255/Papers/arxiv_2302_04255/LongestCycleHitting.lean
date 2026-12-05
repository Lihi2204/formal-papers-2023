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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2302_04255.CycleRerouting
public import Papers.arxiv_2302_04255.DoubleCounting
public import Papers.arxiv_2302_04255.VertexTransitiveConnectivity

/-!
# Longest-Cycle Intersections, Babai's Theorem (Theorem 1), and Hitting Sets (Lemma 3)

This module formalizes the core graph-theoretic results of Matt DeVos,
*Longer cycles in vertex transitive graphs* (`arXiv:2302.04255`):

1. **Longest-cycle intersection in $2$-connected and $3$-connected graphs** (`main.tex:95, 104`):
   - `Papers.arxiv_2302_04255.two_le_card_inter_of_isVertexConnected_two`: any two longest
     cycles in a finite $2$-vertex-connected graph intersect in at least $2$ vertices (in
     particular, they must intersect).
   - `Papers.arxiv_2302_04255.three_le_card_inter_of_isVertexConnected_three`: any two longest
     cycles in a finite $3$-vertex-connected graph intersect in at least $3$ vertices.
2. **Theorem 1 (Babai's Theorem)** (`\label{thetheorem}`, `main.tex:75-78, 95`):
   - `Papers.arxiv_2302_04255.babai_theorem`: every finite connected vertex-transitive graph on
     $n \ge 3$ vertices contains a cycle of length at least $\sqrt{3n}$.
3. **Lemma 3** (`main.tex:99-105`):
   - `Papers.arxiv_2302_04255.exists_hittingSet_card_le_sq_add`: if $X$ is a finite
     $2$-connected graph and $C_1, C_2$ are longest cycles with $|V(C_1) \cap V(C_2)| = k$, then
     there exists a vertex set $B$ of size at most $k^2 + k$ hitting every longest cycle of $X$.
-/

public section

namespace Papers.arxiv_2302_04255

open SimpleGraph Finset

variable {V : Type*} {X : SimpleGraph V}

section MengerHelpers

private lemma mem_support_map_induce {s : Set V} {a b : s} {q : (X.induce s).Walk a b} {v : V}
    (hv : v ∈ (q.map (Embedding.induce s).toHom).support) :
    ∃ z ∈ q.support, z.1 = v := by
  have hsup : (q.map (Embedding.induce s).toHom).support =
      q.support.map (Embedding.induce s).toHom :=
    Walk.support_map (Embedding.induce s).toHom q
  rw [hsup] at hv
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
  exact ⟨z, hz, rfl⟩

private lemma mem_support_of_mem_support_induce {s : Set V} {a b : V}
    (w : X.Walk a b) (hw : ∀ v ∈ w.support, v ∈ s) {z : s}
    (hz : z ∈ (w.induce s hw).support) : z.1 ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hz
    simp [hz]
  | cons hadj tail ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | htail
    · exact .inl rfl
    · exact .inr (ih _ htail)

private lemma exists_one_internally_disjoint_path_induce [Finite V] [DecidableEq V]
    {I : Finset V} {A B : Finset V}
    (hpre : (X.induce (I : Set V)ᶜ).Preconnected)
    (hA_ne : (A \ I).Nonempty) (hB_ne : (B \ I).Nonempty) :
    ∃ (a b : V) (p : X.Walk a b),
      a ∈ A \ I ∧ b ∈ B \ I ∧ p.IsPath ∧
      (∀ v ∈ p.support, v ∉ I) ∧
      (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ A ∧ v ∉ B) := by
  cases nonempty_fintype V
  let A' : Finset ↥((I : Set V)ᶜ) := Finset.univ.filter fun v ↦ v.1 ∈ A
  let B' : Finset ↥((I : Set V)ᶜ) := Finset.univ.filter fun v ↦ v.1 ∈ B
  have hwalk : ∀ S : Finset ↥((I : Set V)ᶜ), #S < 1 →
      ∃ a ∈ A', ∃ b ∈ B', ∃ p : (X.induce (I : Set V)ᶜ).Walk a b, ∀ v ∈ p.support, v ∉ S := by
    intro S hS
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have ha₀A : a₀ ∈ A := (Finset.mem_sdiff.mp ha₀).1
    have ha₀I : a₀ ∉ I := (Finset.mem_sdiff.mp ha₀).2
    have hb₀B : b₀ ∈ B := (Finset.mem_sdiff.mp hb₀).1
    have hb₀I : b₀ ∉ I := (Finset.mem_sdiff.mp hb₀).2
    obtain ⟨q⟩ := hpre ⟨a₀, ha₀I⟩ ⟨b₀, hb₀I⟩
    refine ⟨⟨a₀, ha₀I⟩, by simp [A', ha₀A], ⟨b₀, hb₀I⟩, by simp [B', hb₀B], q, ?_⟩
    simp [hS0]
  obtain ⟨a', b', P', ha', hb', hP', hint', -⟩ :=
    (SimpleGraph.forall_exists_walk_iff_exists_paths (G := X.induce (I : Set V)ᶜ) A' B' 1).mp hwalk
  let p : X.Walk (a' 0).1 (b' 0).1 := (P' 0).map (Embedding.induce (I : Set V)ᶜ).toHom
  have ha0 : (a' 0).1 ∈ A \ I := by
    have h := ha' 0
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Finset.mem_sdiff.mpr ⟨h, (a' 0).2⟩
  have hb0 : (b' 0).1 ∈ B \ I := by
    have h := hb' 0
    simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Finset.mem_sdiff.mpr ⟨h, (b' 0).2⟩
  refine ⟨(a' 0).1, (b' 0).1, p, ha0, hb0, (hP' 0).map Subtype.val_injective, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, _, rfl⟩ := mem_support_map_induce hv
    exact z.2
  · intro v hv hva hvb
    obtain ⟨z, hz, rfl⟩ := mem_support_map_induce hv
    have hza : z ≠ a' 0 := fun h ↦ hva (congrArg Subtype.val h)
    have hzb : z ≠ b' 0 := fun h ↦ hvb (congrArg Subtype.val h)
    have hnot := hint' 0 z hz hza hzb
    simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact hnot

end MengerHelpers

section LongestCycleIntersection

/-- In a finite $2$-vertex-connected graph, any two longest cycles intersect in at least $2$
vertices (`main.tex:104`). -/
theorem two_le_card_inter_of_isVertexConnected_two [Finite V] [DecidableEq V]
    (h2 : X.IsVertexConnected 2) {C₁ C₂ : Finset V}
    (hC₁ : IsLongestCycleSet X C₁) (hC₂ : IsLongestCycleSet X C₂) :
    2 ≤ #(C₁ ∩ C₂) := by
  cases nonempty_fintype V
  obtain ⟨u₁, c₁, hc₁, hlen₁, hsup₁⟩ := isLongestCycleSet_iff.mp hC₁
  obtain ⟨u₂, c₂, hc₂, hlen₂, hsup₂⟩ := isLongestCycleSet_iff.mp hC₂
  have hcard₁ : 3 ≤ #C₁ := by
    rw [← hsup₁, card_support_toFinset_of_isCycle hc₁]
    exact hc₁.three_le_length
  have hcard₂ : 3 ≤ #C₂ := by
    rw [← hsup₂, card_support_toFinset_of_isCycle hc₂]
    exact hc₂.three_le_length
  by_contra hlt
  have hle1 : #(C₁ ∩ C₂) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hdisj : Disjoint C₁ C₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hwalk : ∀ S : Finset V, #S < 2 →
        ∃ a ∈ C₁, ∃ b ∈ C₂, ∃ p : X.Walk a b, ∀ v ∈ p.support, v ∉ S := by
      intro S hS
      have hA_ne : (C₁ \ S).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_inter C₁ S
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C₁) (s₂ := S))
        omega)
      have hB_ne : (C₂ \ S).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_inter C₂ S
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C₂) (s₂ := S))
        omega)
      obtain ⟨a, ha⟩ := hA_ne
      obtain ⟨b, hb⟩ := hB_ne
      have hS_lt2 : (S : Set V).encard < 2 := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast hS
      obtain ⟨q⟩ := (isVertexConnected_iff.mp h2).2 hS_lt2
        ⟨a, (Finset.mem_sdiff.mp ha).2⟩ ⟨b, (Finset.mem_sdiff.mp hb).2⟩
      refine ⟨a, (Finset.mem_sdiff.mp ha).1, b, (Finset.mem_sdiff.mp hb).1,
        q.map (Embedding.induce (S : Set V)ᶜ).toHom, ?_⟩
      intro v hv
      obtain ⟨z, _, rfl⟩ := mem_support_map_induce hv
      exact z.2
    obtain ⟨a, b, P, ha, hb, hP, hint, hPdisj⟩ :=
      (SimpleGraph.forall_exists_walk_iff_exists_paths (G := X) C₁ C₂ 2).mp hwalk
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have ha_ne : a 0 ≠ a 1 := by
      intro h
      have hmem : a 0 ∈ (P 1).support := by rw [h]; exact (P 1).start_mem_support
      exact hPdisj h01 (P 0).start_mem_support hmem
    have hb_ne : b 0 ≠ b 1 := by
      intro h
      have hmem : b 0 ∈ (P 1).support := by rw [h]; exact (P 1).end_mem_support
      exact hPdisj h01 (P 0).end_mem_support hmem
    have ha0_sup : a 0 ∈ c₁.support := by
      simpa [← List.mem_toFinset, hsup₁] using ha 0
    have ha1_sup : a 1 ∈ c₁.support := by
      simpa [← List.mem_toFinset, hsup₁] using ha 1
    have hb0_sup : b 0 ∈ c₂.support := by
      simpa [← List.mem_toFinset, hsup₂] using hb 0
    have hb1_sup : b 1 ∈ c₂.support := by
      simpa [← List.mem_toFinset, hsup₂] using hb 1
    obtain ⟨q₁M, q₁R, hq₁M, hq₁R, -, hq₁_len, hq₁M_sub, hq₁R_sub, -⟩ :=
      exists_split_cycle_of_ne hc₁ ha0_sup ha1_sup ha_ne
    obtain ⟨q₂M, q₂R, hq₂M, hq₂R, -, hq₂_len, hq₂M_sub, hq₂R_sub, -⟩ :=
      exists_split_cycle_of_ne hc₂ hb0_sup hb1_sup hb_ne
    have havoid₁ : ∀ v ∈ q₁M.support, v ∉ c₂.support := fun v hv hv2 ↦
      Finset.disjoint_left.mp hdisj
        (hsup₁ ▸ List.mem_toFinset.mpr (hq₁M_sub v hv))
        (hsup₂ ▸ List.mem_toFinset.mpr hv2)
    have havoid₂ : ∀ v ∈ q₂M.support, v ∉ c₁.support := fun v hv hv1 ↦
      Finset.disjoint_left.mp hdisj
        (hsup₁ ▸ List.mem_toFinset.mpr hv1)
        (hsup₂ ▸ List.mem_toFinset.mpr (hq₂M_sub v hv))
    have hint_sup : ∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i →
        v ∉ c₁.support ∧ v ∉ c₂.support := by
      intro i v hv hne1 hne2
      have h := hint i v hv hne1 hne2
      exact ⟨fun h1 ↦ h.1 (hsup₁ ▸ List.mem_toFinset.mpr h1),
             fun h2 ↦ h.2 (hsup₂ ▸ List.mem_toFinset.mpr h2)⟩
    exact not_two_paths_rerouting_of_circumference hlen₁ hlen₂
      hq₁M hq₁R hq₁_len hq₁M_sub hq₁R_sub havoid₁
      hq₂M hq₂R hq₂_len hq₂M_sub hq₂R_sub havoid₂
      (hP 0) (hP 1) (hPdisj h01) (hint_sup 0) (hint_sup 1)
  · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    have hxI : x ∈ C₁ ∩ C₂ := hx_eq ▸ Finset.mem_singleton_self x
    have hx₁ : x ∈ c₁.support := by
      simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_inter.mp hxI).1
    have hx₂ : x ∈ c₂.support := by
      simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_inter.mp hxI).2
    have hpre : (X.induce (({x} : Finset V) : Set V)ᶜ).Preconnected := by
      have hlt2 : (({x} : Finset V) : Set V).encard < 2 := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        norm_num
      exact (isVertexConnected_iff.mp h2).2 hlt2
    have hA_ne : (C₁ \ {x}).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter C₁ {x}
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C₁) (s₂ := {x}))
      simp only [Finset.card_singleton] at this
      omega)
    have hB_ne : (C₂ \ {x}).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter C₂ {x}
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C₂) (s₂ := {x}))
      simp only [Finset.card_singleton] at this
      omega)
    have hAB_disj : Disjoint (C₁ \ {x}) (C₂ \ {x}) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvI : v ∈ C₁ ∩ C₂ := Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hv1).1, (Finset.mem_sdiff.mp hv2).1⟩
      rw [hx_eq, Finset.mem_singleton] at hvI
      exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_singleton.mpr hvI)
    obtain ⟨a, b, p, ha, hb, hp, hp_not_x, hp_int⟩ :=
      exists_one_internally_disjoint_path_induce hpre hA_ne hB_ne
    have hax : x ≠ a := fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr h.symm)
    have hbx : x ≠ b := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_singleton.mpr h.symm)
    have ha₁ : a ∈ c₁.support := by
      simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_sdiff.mp ha).1
    have hb₂ : b ∈ c₂.support := by
      simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_sdiff.mp hb).1
    obtain ⟨q₁a, q₁b, hq₁a, hq₁b, -, hq₁_len, hq₁a_sub, hq₁b_sub, -⟩ :=
      exists_split_cycle_of_ne hc₁ hx₁ ha₁ hax
    obtain ⟨q₂a, q₂b, hq₂a, hq₂b, -, hq₂_len, hq₂a_sub, hq₂b_sub, -⟩ :=
      exists_split_cycle_of_ne hc₂ hx₂ hb₂ hbx
    have hQ₁ : ∃ Q₁ : X.Walk x a, Q₁.IsPath ∧ c₁.length ≤ 2 * Q₁.length ∧
        ∀ v ∈ Q₁.support, v ∈ c₁.support := by
      by_cases h : q₁a.length ≤ q₁b.length
      · exact ⟨q₁b, hq₁b, by omega, hq₁b_sub⟩
      · exact ⟨q₁a, hq₁a, by omega, hq₁a_sub⟩
    have hQ₂ : ∃ Q₂ : X.Walk x b, Q₂.IsPath ∧ c₂.length ≤ 2 * Q₂.length ∧
        ∀ v ∈ Q₂.support, v ∈ c₂.support := by
      by_cases h : q₂a.length ≤ q₂b.length
      · exact ⟨q₂b, hq₂b, by omega, hq₂b_sub⟩
      · exact ⟨q₂a, hq₂a, by omega, hq₂a_sub⟩
    obtain ⟨Q₁, hQ₁p, hQ₁len, hQ₁sub⟩ := hQ₁
    obtain ⟨Q₂, hQ₂p, hQ₂len, hQ₂sub⟩ := hQ₂
    have hw_p : (Q₁.reverse.append Q₂).IsPath := by
      refine isPath_append_of_inter_eq_mid hQ₁p.reverse hQ₂p fun v hv1 hv2 ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hv1
      have hvI : v ∈ C₁ ∩ C₂ := Finset.mem_inter.mpr
        ⟨hsup₁ ▸ List.mem_toFinset.mpr (hQ₁sub v hv1),
         hsup₂ ▸ List.mem_toFinset.mpr (hQ₂sub v hv2)⟩
      exact Finset.mem_singleton.mp (hx_eq ▸ hvI)
    have hw_int : (Q₁.reverse.append Q₂).InternallyDisjoint p := by
      rw [Walk.internallyDisjoint_def]
      intro v hvw hvp
      by_contra hne
      push Not at hne
      have hnot := hp_int v hvp hne.1 hne.2
      rw [Walk.support_append, List.mem_append] at hvw
      rcases hvw with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1
        exact hnot.1 (hsup₁ ▸ List.mem_toFinset.mpr (hQ₁sub v h1))
      · exact hnot.2 (hsup₂ ▸ List.mem_toFinset.mpr (hQ₂sub v (List.mem_of_mem_tail h2)))
    have hx_not_p : x ∉ p.support := fun hxp ↦
      hp_not_x x hxp (Finset.mem_singleton_self x)
    have hw_ne : Q₁.reverse.append Q₂ ≠ p := fun heq ↦ by
      have hx_in : x ∈ (Q₁.reverse.append Q₂).support := by
        rw [Walk.support_append, List.mem_append]
        exact .inl Q₁.reverse.end_mem_support
      exact hx_not_p (heq ▸ hx_in)
    have hcyc : ((Q₁.reverse.append Q₂).append p.reverse).IsCycle :=
      hw_int.isCycle_append_reverse hw_p hp hw_ne
    have hle : ((Q₁.reverse.append Q₂).append p.reverse).length ≤ X.circumference :=
      (show X.HasCycleOfLength _ from ⟨a, _, hcyc, rfl⟩).le_circumference
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
    have hp_pos : 0 < p.length := by
      by_contra h0
      have h0' : p.length = 0 := by omega
      exact hab (Walk.eq_of_length_eq_zero h0')
    simp only [Walk.length_append, Walk.length_reverse] at hle
    omega

/-- In a finite $2$-vertex-connected graph, any two longest cycles must intersect (`main.tex:104`).
-/
theorem nonempty_inter_of_isVertexConnected_two [Finite V] [DecidableEq V]
    (h2 : X.IsVertexConnected 2) {C₁ C₂ : Finset V}
    (hC₁ : IsLongestCycleSet X C₁) (hC₂ : IsLongestCycleSet X C₂) :
    (C₁ ∩ C₂).Nonempty :=
  Finset.card_pos.mp (by
    have := two_le_card_inter_of_isVertexConnected_two h2 hC₁ hC₂
    omega)

/-- In a finite $3$-vertex-connected graph, any two longest cycles intersect in at least $3$
vertices (`main.tex:95`). -/
theorem three_le_card_inter_of_isVertexConnected_three [Finite V] [DecidableEq V]
    (h3 : X.IsVertexConnected 3) {C₁ C₂ : Finset V}
    (hC₁ : IsLongestCycleSet X C₁) (hC₂ : IsLongestCycleSet X C₂) :
    3 ≤ #(C₁ ∩ C₂) := by
  cases nonempty_fintype V
  have h2 : X.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by norm_num) h3.1, fun _ hlt ↦ h3.2 (lt_trans hlt (by norm_num))⟩
  have hge2 : 2 ≤ #(C₁ ∩ C₂) := two_le_card_inter_of_isVertexConnected_two h2 hC₁ hC₂
  by_contra hlt
  have hcard2 : #(C₁ ∩ C₂) = 2 := by omega
  obtain ⟨u₁, c₁, hc₁, hlen₁, hsup₁⟩ := isLongestCycleSet_iff.mp hC₁
  obtain ⟨u₂, c₂, hc₂, hlen₂, hsup₂⟩ := isLongestCycleSet_iff.mp hC₂
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hcard2
  have hx₁ : x ∈ c₁.support := by
    have : x ∈ C₁ ∩ C₂ := hxy_eq ▸ Finset.mem_insert_self x {y}
    simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_inter.mp this).1
  have hy₁ : y ∈ c₁.support := by
    have : y ∈ C₁ ∩ C₂ := hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_inter.mp this).1
  have hx₂ : x ∈ c₂.support := by
    have : x ∈ C₁ ∩ C₂ := hxy_eq ▸ Finset.mem_insert_self x {y}
    simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_inter.mp this).2
  have hy₂ : y ∈ c₂.support := by
    have : y ∈ C₁ ∩ C₂ := hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_inter.mp this).2
  have hcard₁ : 3 ≤ #C₁ := by
    rw [← hsup₁, card_support_toFinset_of_isCycle hc₁]
    exact hc₁.three_le_length
  have hcard₂ : 3 ≤ #C₂ := by
    rw [← hsup₂, card_support_toFinset_of_isCycle hc₂]
    exact hc₂.three_le_length
  let I : Finset V := C₁ ∩ C₂
  have hI2 : #I = 2 := hcard2
  have hpre : (X.induce (I : Set V)ᶜ).Preconnected := by
    have hlt3 : (I : Set V).encard < 3 := by
      rw [Set.encard_coe_eq_coe_finsetCard, hI2]
      norm_num
    exact (isVertexConnected_iff.mp h3).2 hlt3
  have hA_ne : (C₁ \ I).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter C₁ I
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C₁) (s₂ := I))
    omega)
  have hB_ne : (C₂ \ I).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter C₂ I
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C₂) (s₂ := I))
    omega)
  obtain ⟨a, b, p, ha, hb, hp, -, hp_int⟩ :=
    exists_one_internally_disjoint_path_induce hpre hA_ne hB_ne
  have ha₁ : a ∈ c₁.support := by
    simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_sdiff.mp ha).1
  have ha₂ : a ∉ c₂.support := fun h ↦
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp ha).1, hsup₂ ▸ List.mem_toFinset.mpr h⟩)
  have hb₂ : b ∈ c₂.support := by
    simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_sdiff.mp hb).1
  have hb₁ : b ∉ c₁.support := fun h ↦
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr
      ⟨hsup₁ ▸ List.mem_toFinset.mpr h, (Finset.mem_sdiff.mp hb).1⟩)
  have hinter : ∀ v, v ∈ c₁.support → v ∈ c₂.support → v = x ∨ v = y := by
    intro v hv1 hv2
    have hvI : v ∈ I := Finset.mem_inter.mpr
      ⟨hsup₁ ▸ List.mem_toFinset.mpr hv1, hsup₂ ▸ List.mem_toFinset.mpr hv2⟩
    simpa [I, hxy_eq] using hvI
  have hp_int_sup : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ c₁.support ∧ v ∉ c₂.support := by
    intro v hv hne1 hne2
    have h := hp_int v hv hne1 hne2
    exact ⟨fun h1 ↦ h.1 (hsup₁ ▸ List.mem_toFinset.mpr h1),
           fun h2 ↦ h.2 (hsup₂ ▸ List.mem_toFinset.mpr h2)⟩
  obtain ⟨d₁, d₂, hd₁, hd₂, hsum⟩ :=
    exists_two_cycles_of_two_inter_one_path hc₁ hc₂ hxy hx₁ hy₁ hx₂ hy₂ hinter
      ha₁ ha₂ hb₂ hb₁ hp hp_int_sup
  have hle₁ : d₁.length ≤ X.circumference :=
    (show X.HasCycleOfLength d₁.length from ⟨a, d₁, hd₁, rfl⟩).le_circumference
  have hle₂ : d₂.length ≤ X.circumference :=
    (show X.HasCycleOfLength d₂.length from ⟨a, d₂, hd₂, rfl⟩).le_circumference
  have hab : a ≠ b := fun h ↦ ha₂ (h ▸ hb₂)
  have hp_pos : 0 < p.length := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    exact hab (Walk.eq_of_length_eq_zero h0')
  omega

end LongestCycleIntersection

section BabaiTheorem

/-- **Theorem 1 (Babai's Theorem, natural-number form)** (`\label{thetheorem}`,
`main.tex:75-78, 95`): in every finite connected vertex-transitive graph $X$ on $n \ge 3$ vertices,
$3n \le c(X)^2$. -/
theorem three_mul_natCard_le_circumference_sq_of_isVertexTransitive [Finite V]
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    3 * Nat.card V ≤ X.circumference ^ 2 := by
  classical
  rcases isVertexConnected_three_or_circumference_eq_natCard_of_isVertexTransitive
      hconn hvt hn with h3 | ⟨-, hcirc⟩
  · have hacyc : ¬ X.IsAcyclic := h3.not_isAcyclic_of_three
    obtain ⟨C, hC⟩ := exists_isLongestCycleSet hacyc
    have hhit : IsLongestCycleHittingSet X C 3 :=
      isLongestCycleHittingSet_iff.mpr fun C' hC' ↦
        three_le_card_inter_of_isVertexConnected_three h3 hC hC'
    have hbd := mul_natCard_le_card_mul_circumference_of_isLongestCycleHittingSet hvt hacyc hhit
    rw [hC.card_eq_circumference, ← sq] at hbd
    exact hbd
  · rw [hcirc, sq]
    exact Nat.mul_le_mul_right (Nat.card V) hn

/-- **Theorem 1 (Babai's Theorem, circumference form)** (`\label{thetheorem}`, `main.tex:75-78`):
every finite connected vertex-transitive graph $X$ on $n \ge 3$ vertices has circumference at least
$\sqrt{3n}$. -/
theorem sqrt_three_mul_natCard_le_circumference [Finite V]
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    Real.sqrt (3 * (Nat.card V : ℝ)) ≤ (X.circumference : ℝ) := by
  have hnat := three_mul_natCard_le_circumference_sq_of_isVertexTransitive hconn hvt hn
  have hreal : (3 : ℝ) * (Nat.card V : ℝ) ≤ ((X.circumference : ℝ)) ^ 2 := by
    exact_mod_cast hnat
  calc Real.sqrt (3 * (Nat.card V : ℝ))
      ≤ Real.sqrt (((X.circumference : ℝ)) ^ 2) := Real.sqrt_le_sqrt hreal
    _ = (X.circumference : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- **Theorem 1 (Babai's Theorem)** (`\label{thetheorem}`, `main.tex:75-78`):
every finite connected vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length at
least $\sqrt{3n}$. -/
theorem babai_theorem [Finite V] (hconn : X.Connected) (hvt : X.IsVertexTransitive)
    (hn : 3 ≤ Nat.card V) :
    ∃ m : ℕ, X.HasCycleOfLength m ∧ Real.sqrt (3 * (Nat.card V : ℝ)) ≤ (m : ℝ) := by
  have h2 : X.IsVertexConnected 2 := isVertexConnected_two_of_isVertexTransitive hconn hvt hn
  exact ⟨X.circumference, hasCycleOfLength_circumference_of_isVertexConnected_two h2,
    sqrt_three_mul_natCard_le_circumference hconn hvt hn⟩

end BabaiTheorem

section Lemma3HittingSet

/-- **Lemma 3** (`main.tex:99-105`):
Let $X$ be a finite $2$-connected graph and let $C_1, C_2$ be longest cycles in $X$. If
$|V(C_1) \cap V(C_2)| = k$, then there exists a set $B \subseteq V$ of at most $k^2 + k$ vertices
hitting every longest cycle of $X$ in at least $1$ vertex. -/
theorem exists_hittingSet_card_le_sq_add [Finite V] [DecidableEq V]
    (h2 : X.IsVertexConnected 2) {C₁ C₂ : Finset V} {k : ℕ}
    (hC₁ : IsLongestCycleSet X C₁) (hC₂ : IsLongestCycleSet X C₂)
    (hk : #(C₁ ∩ C₂) = k) :
    ∃ B : Finset V, #B ≤ k ^ 2 + k ∧ IsLongestCycleHittingSet X B 1 := by
  cases nonempty_fintype V
  let I : Finset V := C₁ ∩ C₂
  have hI_ne : I.Nonempty := nonempty_inter_of_isVertexConnected_two h2 hC₁ hC₂
  obtain ⟨u₀, hu₀I⟩ := hI_ne
  obtain ⟨u₁, c₁₀, hc₁₀, hlen₁₀, hsup₁₀⟩ := isLongestCycleSet_iff.mp hC₁
  obtain ⟨u₂, c₂₀, hc₂₀, hlen₂₀, hsup₂₀⟩ := isLongestCycleSet_iff.mp hC₂
  have hu₀₁ : u₀ ∈ c₁₀.support := by
    simpa [← List.mem_toFinset, hsup₁₀] using (Finset.mem_inter.mp hu₀I).1
  have hu₀₂ : u₀ ∈ c₂₀.support := by
    simpa [← List.mem_toFinset, hsup₂₀] using (Finset.mem_inter.mp hu₀I).2
  let c₁ : X.Walk u₀ u₀ := c₁₀.rotate u₀ hu₀₁
  let c₂ : X.Walk u₀ u₀ := c₂₀.rotate u₀ hu₀₂
  have hc₁ : c₁.IsCycle := isCycle_rotate hc₁₀ hu₀₁
  have hc₂ : c₂.IsCycle := isCycle_rotate hc₂₀ hu₀₂
  have hlen₁ : c₁.length = X.circumference := by rw [Walk.length_rotate, hlen₁₀]
  have hlen₂ : c₂.length = X.circumference := by rw [Walk.length_rotate, hlen₂₀]
  have hsup₁ : c₁.support.toFinset = C₁ := by
    rw [← hsup₁₀]
    ext v
    simp [c₁, Walk.mem_support_rotate_iff]
  have hsup₂ : c₂.support.toFinset = C₂ := by
    rw [← hsup₂₀]
    ext v
    simp [c₂, Walk.mem_support_rotate_iff]
  let A' : Finset ↥((I : Set V)ᶜ) := Finset.univ.filter fun v ↦ v.1 ∈ C₁
  let B' : Finset ↥((I : Set V)ᶜ) := Finset.univ.filter fun v ↦ v.1 ∈ C₂
  obtain ⟨m, a, b, P, B₀', ha, hb, hP, hint, hPdisj, hsep, hB₀'_card⟩ :=
    SimpleGraph.exists_paths_setSeparator_card_eq (G := X.induce (I : Set V)ᶜ) A' B'
  have hm_le : m ≤ k ^ 2 := by
    by_contra hm_gt
    let f : Fin m → ↥(I ×ˢ I) := fun i ↦
      ⟨(cyclePrevAnchor c₁ I (a i).1, cyclePrevAnchor c₂ I (b i).1), by
        have hai_C₁ : (a i).1 ∈ C₁ := (Finset.mem_filter.mp (ha i)).2
        have hbi_C₂ : (b i).1 ∈ C₂ := (Finset.mem_filter.mp (hb i)).2
        have hai_sup : (a i).1 ∈ c₁.support := by simpa [← List.mem_toFinset, hsup₁] using hai_C₁
        have hbi_sup : (b i).1 ∈ c₂.support := by simpa [← List.mem_toFinset, hsup₂] using hbi_C₂
        exact Finset.mem_product.mpr
          ⟨cyclePrevAnchor_mem hu₀I hai_sup (a i).2,
           cyclePrevAnchor_mem hu₀I hbi_sup (b i).2⟩⟩
    have hcard_lt : Fintype.card ↥(I ×ˢ I) < Fintype.card (Fin m) := by
      rw [Fintype.card_coe, Finset.card_product, Fintype.card_fin, hk, ← sq]
      omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have hpair := congrArg Subtype.val hfeq
    have hanc₁ : cyclePrevAnchor c₁ I (a i).1 = cyclePrevAnchor c₁ I (a j).1 :=
      congrArg Prod.fst hpair
    have hanc₂ : cyclePrevAnchor c₂ I (b i).1 = cyclePrevAnchor c₂ I (b j).1 :=
      congrArg Prod.snd hpair
    have ha_ne : (a i).1 ≠ (a j).1 := by
      intro h
      have hsub : a i = a j := Subtype.ext h
      have hmem : a i ∈ (P j).support := by rw [hsub]; exact (P j).start_mem_support
      exact hPdisj hij (P i).start_mem_support hmem
    have hb_ne : (b i).1 ≠ (b j).1 := by
      intro h
      have hsub : b i = b j := Subtype.ext h
      have hmem : b i ∈ (P j).support := by rw [hsub]; exact (P j).end_mem_support
      exact hPdisj hij (P i).end_mem_support hmem
    have hai_sup : (a i).1 ∈ c₁.support := by
      simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_filter.mp (ha i)).2
    have haj_sup : (a j).1 ∈ c₁.support := by
      simpa [← List.mem_toFinset, hsup₁] using (Finset.mem_filter.mp (ha j)).2
    have hbi_sup : (b i).1 ∈ c₂.support := by
      simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_filter.mp (hb i)).2
    have hbj_sup : (b j).1 ∈ c₂.support := by
      simpa [← List.mem_toFinset, hsup₂] using (Finset.mem_filter.mp (hb j)).2
    obtain ⟨q₁M, q₁R, hq₁M, hq₁R, hq₁_len, hq₁M_sub, hq₁R_sub, hq₁M_avoidI⟩ :=
      exists_avoiding_split_of_cyclePrevAnchor_eq hc₁ hu₀I hai_sup haj_sup
        (a i).2 (a j).2 ha_ne hanc₁
    obtain ⟨q₂M, q₂R, hq₂M, hq₂R, hq₂_len, hq₂M_sub, hq₂R_sub, hq₂M_avoidI⟩ :=
      exists_avoiding_split_of_cyclePrevAnchor_eq hc₂ hu₀I hbi_sup hbj_sup
        (b i).2 (b j).2 hb_ne hanc₂
    have hq₁M_avoid : ∀ v ∈ q₁M.support, v ∉ c₂.support := fun v hv hv2 ↦
      hq₁M_avoidI v hv (Finset.mem_inter.mpr
        ⟨hsup₁ ▸ List.mem_toFinset.mpr (hq₁M_sub v hv),
         hsup₂ ▸ List.mem_toFinset.mpr hv2⟩)
    have hq₂M_avoid : ∀ v ∈ q₂M.support, v ∉ c₁.support := fun v hv hv1 ↦
      hq₂M_avoidI v hv (Finset.mem_inter.mpr
        ⟨hsup₁ ▸ List.mem_toFinset.mpr hv1,
         hsup₂ ▸ List.mem_toFinset.mpr (hq₂M_sub v hv)⟩)
    let p₁ : X.Walk (a i).1 (b i).1 := (P i).map (Embedding.induce (I : Set V)ᶜ).toHom
    let p₂ : X.Walk (a j).1 (b j).1 := (P j).map (Embedding.induce (I : Set V)ᶜ).toHom
    have hp_disj : p₁.support.Disjoint p₂.support := by
      intro v hv1 hv2
      obtain ⟨z₁, hz₁, rfl⟩ := mem_support_map_induce hv1
      obtain ⟨z₂, hz₂, hzeq⟩ := mem_support_map_induce hv2
      have : z₁ = z₂ := Subtype.ext hzeq.symm
      exact hPdisj hij hz₁ (this ▸ hz₂)
    have hp_int : ∀ r, ∀ v ∈ ((P r).map (Embedding.induce (I : Set V)ᶜ).toHom).support,
        v ≠ (a r).1 → v ≠ (b r).1 → v ∉ c₁.support ∧ v ∉ c₂.support := by
      intro r v hv hne1 hne2
      obtain ⟨z, hz, rfl⟩ := mem_support_map_induce hv
      have hza : z ≠ a r := fun h ↦ hne1 (congrArg Subtype.val h)
      have hzb : z ≠ b r := fun h ↦ hne2 (congrArg Subtype.val h)
      have hnot := hint r z hz hza hzb
      simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact ⟨fun h1 ↦ hnot.1 (hsup₁ ▸ List.mem_toFinset.mpr h1),
             fun h2 ↦ hnot.2 (hsup₂ ▸ List.mem_toFinset.mpr h2)⟩
    exact not_two_paths_rerouting_of_circumference hlen₁ hlen₂
      hq₁M hq₁R hq₁_len hq₁M_sub hq₁R_sub hq₁M_avoid
      hq₂M hq₂R hq₂_len hq₂M_sub hq₂R_sub hq₂M_avoid
      ((hP i).map Subtype.val_injective) ((hP j).map Subtype.val_injective)
      hp_disj (hp_int i) (hp_int j)
  let B : Finset V := B₀'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ I
  refine ⟨B, ?_, isLongestCycleHittingSet_iff.mpr ?_⟩
  · calc #B
        ≤ #(B₀'.map ⟨Subtype.val, Subtype.val_injective⟩) + #I := Finset.card_union_le _ _
      _ = #B₀' + #I := by rw [Finset.card_map]
      _ = m + k := by rw [hB₀'_card, hk]
      _ ≤ k ^ 2 + k := Nat.add_le_add_right hm_le k
  · intro C hC
    by_contra hlt
    have hdisj_BC : Disjoint B C :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    obtain ⟨v₁, hv₁⟩ := nonempty_inter_of_isVertexConnected_two h2 hC hC₁
    obtain ⟨v₂, hv₂⟩ := nonempty_inter_of_isVertexConnected_two h2 hC hC₂
    obtain ⟨u, c, -, -, hsup⟩ := isLongestCycleSet_iff.mp hC
    have hv₁_C : v₁ ∈ C := (Finset.mem_inter.mp hv₁).1
    have hv₁_C₁ : v₁ ∈ C₁ := (Finset.mem_inter.mp hv₁).2
    have hv₂_C : v₂ ∈ C := (Finset.mem_inter.mp hv₂).1
    have hv₂_C₂ : v₂ ∈ C₂ := (Finset.mem_inter.mp hv₂).2
    have hv₁_sup : v₁ ∈ c.support := by simpa [← List.mem_toFinset, hsup] using hv₁_C
    have hv₂_sup : v₂ ∈ c.support := by simpa [← List.mem_toFinset, hsup] using hv₂_C
    let c_rot : X.Walk v₁ v₁ := c.rotate v₁ hv₁_sup
    have hv₂_rot : v₂ ∈ c_rot.support := (Walk.mem_support_rotate_iff c v₁ hv₁_sup).mpr hv₂_sup
    let w : X.Walk v₁ v₂ := c_rot.takeUntil v₂ hv₂_rot
    have hw_not_I : ∀ v ∈ w.support, v ∈ (I : Set V)ᶜ := by
      intro v hv hvI
      have hv_rot : v ∈ c_rot.support := Walk.support_takeUntil_subset_support c_rot hv₂_rot hv
      have hv_sup : v ∈ c.support := (Walk.mem_support_rotate_iff c v₁ hv₁_sup).mp hv_rot
      have hv_C : v ∈ C := hsup ▸ List.mem_toFinset.mpr hv_sup
      exact Finset.disjoint_left.mp hdisj_BC (Finset.mem_union_right _ hvI) hv_C
    let w' : (X.induce (I : Set V)ᶜ).Walk ⟨v₁, hw_not_I v₁ w.start_mem_support⟩
        ⟨v₂, hw_not_I v₂ w.end_mem_support⟩ := w.induce (I : Set V)ᶜ hw_not_I
    have hv₁_A' : (⟨v₁, hw_not_I v₁ w.start_mem_support⟩ : ↥((I : Set V)ᶜ)) ∈ A' := by
      simp [A', hv₁_C₁]
    have hv₂_B' : (⟨v₂, hw_not_I v₂ w.end_mem_support⟩ : ↥((I : Set V)ᶜ)) ∈ B' := by
      simp [B', hv₂_C₂]
    obtain ⟨z, hz_w', hz_B₀'⟩ := hsep _ hv₁_A' _ hv₂_B' w'
    have hz_w : z.1 ∈ w.support := mem_support_of_mem_support_induce w hw_not_I hz_w'
    have hz_C : z.1 ∈ C := by
      have hz_rot : z.1 ∈ c_rot.support := Walk.support_takeUntil_subset_support c_rot hv₂_rot hz_w
      have hz_sup : z.1 ∈ c.support := (Walk.mem_support_rotate_iff c v₁ hv₁_sup).mp hz_rot
      exact hsup ▸ List.mem_toFinset.mpr hz_sup
    have hz_B : z.1 ∈ B := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨z, hz_B₀', rfl⟩)
    exact Finset.disjoint_left.mp hdisj_BC hz_B hz_C

end Lemma3HittingSet

end Papers.arxiv_2302_04255
