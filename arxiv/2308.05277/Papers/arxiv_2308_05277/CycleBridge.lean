module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cooper McDonald, "A note on
   Hadwiger's conjecture: Another proof that every 4-chromatic graph has a $K_4$ minor",
   arXiv:2308.05277, https://arxiv.org/abs/2308.05277. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05277.CriticalColoring

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Walk Extraction, Closest Odd-Cycle Path `P`, and Cycle Bridge `Q`

Second part of the formalization of Daniel Cooper McDonald, *A note on Hadwiger's conjecture:
Another proof that every 4-chromatic graph has a $K_4$ minor* (`arXiv:2308.05277`).

## Main declarations

- `Papers.arxiv_2308_05277.connected_induce_support`: the vertex support of any walk induces a
  connected subgraph.
- `Papers.arxiv_2308_05277.exists_isPath_of_isCycle_mem_edges`: deleting an edge `s(x, y)` from a
  simple cycle produces a simple path from `x` to `y` with the same vertex support.
- `Papers.arxiv_2308_05277.exists_closest_odd_cycle_path`: chooses closest odd-cycle vertices
  `u ∈ C₂` (`ρ u = 1`) and `v ∈ C₃` (`ρ v = 2`) in `H - ρ₁` connected by a shortest path `P`,
  producing the nonempty connected branch set `H₂ = P - {v}` disjoint from `C₃` and meeting `C₂`
  solely at `u`, with an edge `H.Adj v' v` (`v' ∈ H₂`).
- `Papers.arxiv_2308_05277.exists_bridge_path_in_C3`: extracts `C₃ - {xy}` as a path containing
  `v`, finds the shortest `C₂`-bridge `Q` through `v` with distinct endpoints `w, z ∈ V(C₂)`, and
  produces the nonempty connected branch set `H₁ = Q - {w, z}` disjoint from `V(C₂)`, containing
  `v`, and containing neighbors `w', z'` of `w, z`.

## Source correspondence

Corresponds to `main.tex`, Section , paragraph 4
(line 85):
- Closest odd-cycle path `P` and `H₂ = P - {v}`: `exists_closest_odd_cycle_path`.
- Path `C₃ - {xy}`, shortest bridge `Q` with endpoints `w, z`, and `H₁ = Q - {w, z}`:
  `exists_isPath_of_isCycle_mem_edges`, `exists_bridge_path_in_C3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05277

open SimpleGraph

section WalkAndCycleHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex support of any walk `p` induces a connected subgraph of `G`. -/
theorem connected_induce_support {a b : V} (p : G.Walk a b) :
    (G.induce {v | v ∈ p.support}).Connected := by
  classical
  rw [connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨a, p.start_mem_support⟩⟩⟩
  let p' : (G.induce {v | v ∈ p.support}).Walk ⟨a, p.start_mem_support⟩ ⟨b, p.end_mem_support⟩ :=
    p.induce {v | v ∈ p.support} fun _ h ↦ h
  have hu' : ⟨u, hu⟩ ∈ p'.support := by
    rw [Walk.support_induce, List.mem_attachWith]
    exact hu
  have hv' : ⟨v, hv⟩ ∈ p'.support := by
    rw [Walk.support_induce, List.mem_attachWith]
    exact hv
  exact ⟨(p'.takeUntil ⟨u, hu⟩ hu').reverse.append (p'.takeUntil ⟨v, hv⟩ hv')⟩

private lemma exists_cons_of_isPath_mem_edges {u w y : V} {p : G.Walk u w}
    (hp : p.IsPath) (he : s(u, y) ∈ p.edges) :
    ∃ (hadj : G.Adj u y) (p' : G.Walk y w), p = Walk.cons hadj p' := by
  cases p with
  | nil => simp at he
  | @cons _ z _ h₁ p₁ =>
    by_cases hzy : z = y
    · subst hzy
      exact ⟨h₁, p₁, rfl⟩
    · exfalso
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | he'
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨huz, _⟩
        · exact hzy rfl
        · exact G.ne_of_adj h₁ huz
      · have hu_mem : u ∈ p₁.support := p₁.fst_mem_support_of_mem_edges he'
        exact hp.start_notMem_tail_support (by simpa using hu_mem)

/-- Deleting an edge `s(x, y)` traversed by a simple cycle `c` yields a simple path `R : G.Walk x y`
of length at least `2` with the exact same vertex support as `c`. -/
theorem exists_isPath_of_isCycle_mem_edges {u₀ x y : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) (he : s(x, y) ∈ c.edges) :
    ∃ R : G.Walk x y, R.IsPath ∧ 2 ≤ R.length ∧ ∀ v, v ∈ R.support ↔ v ∈ c.support := by
  classical
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges he
  let c₁ := c.rotate x hx
  have hc₁ : c₁.IsCycle := (Walk.isCycle_rotate hx).mpr hc
  have he₁ : s(x, y) ∈ c₁.edges := (c.rotate_edges x hx).perm.mem_iff.mpr he
  cases h_c₁ : c₁ with
  | nil =>
    rw [h_c₁] at hc₁
    exact False.elim (hc₁.not_nil .nil)
  | @cons _ w _ hadj q =>
    rw [h_c₁] at hc₁ he₁
    have hq_path : q.IsPath := (Walk.cons_isCycle_iff q hadj).mp hc₁ |>.1
    have hlen_c₁ : 3 ≤ (Walk.cons hadj q).length := hc₁.three_le_length
    by_cases hwy : w = y
    · subst hwy
      refine ⟨q.reverse, hq_path.reverse, ?_, fun v ↦ ?_⟩
      · simp only [Walk.length_reverse]
        simp only [Walk.length_cons] at hlen_c₁
        omega
      · rw [Walk.support_reverse, List.mem_reverse, ← Walk.mem_support_rotate_iff c x hx]
        change v ∈ q.support ↔ v ∈ c₁.support
        rw [h_c₁, Walk.support_cons, List.mem_cons]
        constructor
        · intro hv; exact Or.inr hv
        · rintro (rfl | hv)
          · exact q.end_mem_support
          · exact hv
    · have he_q : s(x, y) ∈ q.edges := by
        rw [Walk.edges_cons, List.mem_cons] at he₁
        refine he₁.resolve_left fun hse ↦ ?_
        rw [Sym2.eq_iff] at hse
        rcases hse with ⟨_, rfl⟩ | ⟨hxw, _⟩
        · exact hwy rfl
        · exact G.ne_of_adj hadj hxw
      have hqrev_edge : s(x, y) ∈ q.reverse.edges := by simpa using he_q
      obtain ⟨hxy, q', hqrev⟩ := exists_cons_of_isPath_mem_edges hq_path.reverse hqrev_edge
      have hc₂ : (Walk.cons hxy (q'.concat hadj.symm)).IsCycle := by
        have hrev : c₁.reverse.IsCycle := by rw [h_c₁]; exact hc₁.reverse
        have hrew : c₁.reverse = Walk.cons hxy (q'.concat hadj.symm) := by
          rw [h_c₁, Walk.reverse_cons, hqrev]; rfl
        rwa [hrew] at hrev
      have hpath_cat : (q'.concat hadj.symm).IsPath := (Walk.cons_isCycle_iff _ hxy).mp hc₂ |>.1
      refine ⟨(q'.concat hadj.symm).reverse, hpath_cat.reverse, ?_, fun v ↦ ?_⟩
      · have hlen2 : (Walk.cons hxy (q'.concat hadj.symm)).length = c₁.length := by
          have hrew : c₁.reverse = Walk.cons hxy (q'.concat hadj.symm) := by
            rw [h_c₁, Walk.reverse_cons, hqrev]; rfl
          rw [← hrew, Walk.length_reverse]
        have hlen3 : 3 ≤ c₁.length := by rw [h_c₁]; exact hlen_c₁
        simp only [Walk.length_reverse]
        simp only [Walk.length_cons] at hlen2
        omega
      · have hrew : c₁.reverse = Walk.cons hxy (q'.concat hadj.symm) := by
          rw [h_c₁, Walk.reverse_cons, hqrev]; rfl
        have hc₁_mem : ∀ w, w ∈ c₁.support ↔ w ∈ c₁.reverse.support := fun w ↦ by
          rw [Walk.support_reverse, List.mem_reverse]
        rw [Walk.support_reverse, List.mem_reverse, ← Walk.mem_support_rotate_iff c x hx]
        change v ∈ (q'.concat hadj.symm).support ↔ v ∈ c₁.support
        rw [hc₁_mem, hrew, Walk.support_cons, List.mem_cons]
        constructor
        · intro hv; exact Or.inr hv
        · rintro (rfl | hv)
          · exact (q'.concat hadj.symm).end_mem_support
          · exact hv

end WalkAndCycleHelpers

section ClosestOddCyclePath

variable {V : Type*} {H : SimpleGraph V} {x y : V}

/-- Chooses closest vertices `u ∈ V(C₂) \ ρ₁` and `v ∈ V(C₃) \ ρ₁` connected by a shortest path
`P` in `H - ρ₁`. Produces `u, v, v'` and the nonempty connected branch set `H₂ = P - {v}` such
that `H₂` contains `u` and `v'`, `H.Adj v' v`, `v ∉ H₂`, `H₂` is disjoint from `V(C₃)`, and
`H₂ ∩ V(C₂) = {u}`. -/
theorem exists_closest_odd_cycle_path
    (ρ : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (hx : ρ x = 0) (hy : ρ y = 0)
    {u₂ : {a | ρ a ≠ 2}} {C₂ : (H.induce {a | ρ a ≠ 2}).Walk u₂ u₂}
    {u₃ : {a | ρ a ≠ 1}} {C₃ : (H.induce {a | ρ a ≠ 1}).Walk u₃ u₃}
    {u₀ v₀ : V} {hu₂₀ : ρ u₀ ≠ 2} {hv₃₀ : ρ v₀ ≠ 1} {hu₀ : ρ u₀ ≠ 0} {hv₀ : ρ v₀ ≠ 0}
    (hu₀_C₂ : ⟨u₀, hu₂₀⟩ ∈ C₂.support) (hv₀_C₃ : ⟨v₀, hv₃₀⟩ ∈ C₃.support)
    (hreach : (H.induce {a | ρ a ≠ 0}).Reachable ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩) :
    ∃ (u v v' : V) (H₂ : Set V),
      (∃ hu2 : ρ u ≠ 2, ⟨u, hu2⟩ ∈ C₂.support) ∧
      (∃ hv1 : ρ v ≠ 1, ⟨v, hv1⟩ ∈ C₃.support) ∧
      ρ u = 1 ∧ ρ v = 2 ∧
      u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧
      ¬ (∃ hv2 : ρ v ≠ 2, ⟨v, hv2⟩ ∈ C₂.support) ∧
      ¬ (∃ hu1 : ρ u ≠ 1, ⟨u, hu1⟩ ∈ C₃.support) ∧
      u ∈ H₂ ∧ v' ∈ H₂ ∧ v ∉ H₂ ∧ H.Adj v' v ∧
      (H.induce H₂).Connected ∧
      (∀ w ∈ H₂, (∃ hw2 : ρ w ≠ 2, ⟨w, hw2⟩ ∈ C₂.support) → w = u) ∧
      (∀ w ∈ H₂, ¬ (∃ hw1 : ρ w ≠ 1, ⟨w, hw1⟩ ∈ C₃.support)) := by
  classical
  let L : Set ℕ :=
    {n : ℕ | ∃ (u v : V) (hu2 : ρ u ≠ 2) (hv1 : ρ v ≠ 1) (hu0 : ρ u ≠ 0) (hv0 : ρ v ≠ 0),
      ⟨u, hu2⟩ ∈ C₂.support ∧ ⟨v, hv1⟩ ∈ C₃.support ∧
      ∃ P : (H.induce {a | ρ a ≠ 0}).Walk ⟨u, hu0⟩ ⟨v, hv0⟩, P.IsPath ∧ P.length = n}
  have hL : L.Nonempty := by
    obtain ⟨W₀⟩ := hreach
    exact ⟨W₀.bypass.length, u₀, v₀, hu₂₀, hv₃₀, hu₀, hv₀, hu₀_C₂, hv₀_C₃,
      W₀.bypass, W₀.bypass_isPath, rfl⟩
  let n₀ := Nat.find hL
  obtain ⟨u, v, hu2, hv1, hu0, hv0, hu_C₂, hv_C₃, P, hP_path, hP_len⟩ := Nat.find_spec hL
  have hρu : ρ u = 1 := by omega
  have hρv : ρ v = 2 := by omega
  have huv : u ≠ v := fun h ↦ by rw [h, hρv] at hρu; exact absurd hρu (by decide)
  have hux : u ≠ x := fun h ↦ by rw [h, hx] at hρu; exact absurd hρu (by decide)
  have huy : u ≠ y := fun h ↦ by rw [h, hy] at hρu; exact absurd hρu (by decide)
  have hvx : v ≠ x := fun h ↦ by rw [h, hx] at hρv; exact absurd hρv (by decide)
  have hvy : v ≠ y := fun h ↦ by rw [h, hy] at hρv; exact absurd hρv (by decide)
  have hv_not_C₂ : ¬ (∃ hv2 : ρ v ≠ 2, ⟨v, hv2⟩ ∈ C₂.support) := by
    rintro ⟨hv2, _⟩; exact hv2 hρv
  have hu_not_C₃ : ¬ (∃ hu1 : ρ u ≠ 1, ⟨u, hu1⟩ ∈ C₃.support) := by
    rintro ⟨hu1, _⟩; exact hu1 hρu
  -- No internal vertex of `P` lies in `C₂` or `C₃`.
  have hP_int_C₂ : ∀ w ∈ P.support, w.1 ≠ u → ¬ (∃ hw2 : ρ w.1 ≠ 2, ⟨w.1, hw2⟩ ∈ C₂.support) := by
    rintro w hw hwu ⟨hw2, hwC₂⟩
    let Q' := P.dropUntil w hw
    have hlt : Q'.length < n₀ := by
      dsimp only [n₀]
      rw [← hP_len]
      exact Walk.length_dropUntil_lt_length hw (fun h ↦ hwu (congrArg Subtype.val h))
    exact Nat.find_min hL hlt
      ⟨w.1, v, hw2, hv1, w.2, hv0, hwC₂, hv_C₃, Q', hP_path.dropUntil hw, rfl⟩
  have hP_int_C₃ : ∀ w ∈ P.support, w.1 ≠ v → ¬ (∃ hw1 : ρ w.1 ≠ 1, ⟨w.1, hw1⟩ ∈ C₃.support) := by
    rintro w hw hwv ⟨hw1, hwC₃⟩
    let Q' := P.takeUntil w hw
    have hlt : Q'.length < n₀ := by
      dsimp only [n₀]
      rw [← hP_len]
      exact Walk.length_takeUntil_lt_length hw (fun h ↦ hwv (congrArg Subtype.val h))
    exact Nat.find_min hL hlt
      ⟨u, w.1, hu2, hw1, hu0, w.2, hu_C₂, hwC₃, Q', hP_path.takeUntil hw, rfl⟩
  -- Strip `v` from `P` by matching `P.reverse`.
  cases hPrev : P.reverse with
  | nil =>
    exact False.elim (huv rfl)
  | @cons _ v'_sub _ hv_adj P' =>
    have hPrev_path : (Walk.cons hv_adj P').IsPath := by
      rw [← hPrev]
      exact hP_path.reverse
    have hv_not_P' : ⟨v, hv0⟩ ∉ P'.support := by
      simpa using hPrev_path.start_notMem_tail_support
    let P₂ : H.Walk v'_sub.1 u := P'.map (Embedding.induce {a | ρ a ≠ 0}).toHom
    have hP₂_supp : P₂.support = P'.support.map Subtype.val := Walk.support_map _ P'
    let H₂ : Set V := {w : V | w ∈ P₂.support}
    have hP'_sub_P : ∀ z ∈ P'.support, z ∈ P.support := by
      intro z hz
      rw [← List.mem_reverse, ← Walk.support_reverse, hPrev, Walk.support_cons, List.mem_cons]
      exact Or.inr hz
    refine ⟨u, v, v'_sub.1, H₂, ⟨hu2, hu_C₂⟩, ⟨hv1, hv_C₃⟩, hρu, hρv,
      hux, huy, hvx, hvy, hv_not_C₂, hu_not_C₃, ?_, ?_, ?_, hv_adj.symm,
      connected_induce_support P₂, ?_, ?_⟩
    · change u ∈ P₂.support
      exact P₂.end_mem_support
    · change v'_sub.1 ∈ P₂.support
      exact P₂.start_mem_support
    · intro hvH₂
      change v ∈ P₂.support at hvH₂
      rw [hP₂_supp, List.mem_map] at hvH₂
      obtain ⟨z, hz, hzv⟩ := hvH₂
      have hzv_sub : z = ⟨v, hv0⟩ := Subtype.ext hzv
      exact hv_not_P' (hzv_sub ▸ hz)
    · intro w hwH₂ hwC₂
      change w ∈ P₂.support at hwH₂
      rw [hP₂_supp, List.mem_map] at hwH₂
      obtain ⟨z, hz, rfl⟩ := hwH₂
      by_contra hwu
      exact hP_int_C₂ z (hP'_sub_P z hz) hwu hwC₂
    · intro w hwH₂ hwC₃
      change w ∈ P₂.support at hwH₂
      rw [hP₂_supp, List.mem_map] at hwH₂
      obtain ⟨z, hz, rfl⟩ := hwH₂
      have hzv : z.1 ≠ v := fun h ↦ by
        have hzv_eq : z = ⟨v, hv0⟩ := Subtype.ext h
        exact hv_not_P' (hzv_eq ▸ hz)
      exact hP_int_C₃ z (hP'_sub_P z hz) hzv hwC₃

end ClosestOddCyclePath

section CycleBridgeQ

variable {V : Type*} {H : SimpleGraph V} {x y : V}

/-- Given an odd cycle `C₃` in `H - ρ₂` containing `v ∉ V(C₂)` (`ρ v = 2`) and an odd closed
walk `C₂` in `H - ρ₃` (so both traverse `s(x, y)`), extracts the shortest path `Q` inside
`C₃ - {xy}` through `v` with distinct endpoints `w, z ∈ V(C₂)`. Produces `w, z, w', z'` and the
nonempty connected branch set `H₁ = Q - {w, z}` containing `v, w', z'`, adjacent to `w` (via `w'`)
and `z` (via `z'`), and completely disjoint from `V(C₂)`. -/
theorem exists_bridge_path_in_C3
    (ρ : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (hx : ρ x = 0) (hy : ρ y = 0)
    {u₂ : {a | ρ a ≠ 2}} {C₂ : (H.induce {a | ρ a ≠ 2}).Walk u₂ u₂} (hC₂odd : Odd C₂.length)
    {u₃ : {a | ρ a ≠ 1}} {C₃ : (H.induce {a | ρ a ≠ 1}).Walk u₃ u₃}
    (hC₃ : C₃.IsCycle) (hC₃odd : Odd C₃.length)
    {v : V} {hv1 : ρ v ≠ 1} (hv_C₃ : ⟨v, hv1⟩ ∈ C₃.support)
    (hv_not_C₂ : ¬ (∃ hv2 : ρ v ≠ 2, ⟨v, hv2⟩ ∈ C₂.support)) :
    ∃ (w z w' z' : V) (H₁ : Set V),
      w ≠ z ∧
      (∃ hw2 : ρ w ≠ 2, ⟨w, hw2⟩ ∈ C₂.support) ∧
      (∃ hz2 : ρ z ≠ 2, ⟨z, hz2⟩ ∈ C₂.support) ∧
      (∃ hw1 : ρ w ≠ 1, ⟨w, hw1⟩ ∈ C₃.support) ∧
      (∃ hz1 : ρ z ≠ 1, ⟨z, hz1⟩ ∈ C₃.support) ∧
      v ∈ H₁ ∧ w' ∈ H₁ ∧ z' ∈ H₁ ∧
      H.Adj w w' ∧ H.Adj z z' ∧
      (H.induce H₁).Connected ∧
      (∀ a ∈ H₁, ¬ (∃ ha2 : ρ a ≠ 2, ⟨a, ha2⟩ ∈ C₂.support)) ∧
      (∀ a ∈ H₁, ∃ ha1 : ρ a ≠ 1, ⟨a, ha1⟩ ∈ C₃.support) := by
  classical
  have hx1 : ρ x ≠ 1 := by rw [hx]; decide
  have hy1 : ρ y ≠ 1 := by rw [hy]; decide
  have hx2 : ρ x ≠ 2 := by rw [hx]; decide
  have hy2 : ρ y ≠ 2 := by rw [hy]; decide
  have he₃ : s(⟨x, hx1⟩, ⟨y, hy1⟩) ∈ C₃.edges :=
    edge_mem_edges_of_odd_walk_induce ρ hx hy (Or.inl rfl) hx1 hy1 hC₃odd
  have he₂ : s(⟨x, hx2⟩, ⟨y, hy2⟩) ∈ C₂.edges :=
    edge_mem_edges_of_odd_walk_induce ρ hx hy (Or.inr rfl) hx2 hy2 hC₂odd
  obtain ⟨R₃, hR₃_path, _, hR₃_supp⟩ := exists_isPath_of_isCycle_mem_edges hC₃ he₃
  let R₃H : H.Walk x y := R₃.map (Embedding.induce {a | ρ a ≠ 1}).toHom
  have hR₃H_supp : R₃H.support = R₃.support.map Subtype.val := Walk.support_map _ R₃
  have hR₃H_path : R₃H.IsPath := hR₃_path.map Subtype.coe_injective
  have hv_R₃ : ⟨v, hv1⟩ ∈ R₃.support := (hR₃_supp ⟨v, hv1⟩).mpr hv_C₃
  have hv_R₃H : v ∈ R₃H.support := by
    rw [hR₃H_supp, List.mem_map]
    exact ⟨⟨v, hv1⟩, hv_R₃, rfl⟩
  let R₃₁ : H.Walk x v := R₃H.takeUntil v hv_R₃H
  let R₃₂ : H.Walk v y := R₃H.dropUntil v hv_R₃H
  have hR₃_eq : R₃H = R₃₁.append R₃₂ := (R₃H.take_spec hv_R₃H).symm
  let C₂F : Finset V := (C₂.support.map Subtype.val).toFinset
  have hmem_C₂F : ∀ a : V, a ∈ C₂F ↔ ∃ ha2 : ρ a ≠ 2, ⟨a, ha2⟩ ∈ C₂.support := by
    intro a
    simp only [C₂F, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2, hb⟩
    · rintro ⟨ha2, ha⟩
      exact ⟨⟨a, ha2⟩, ha, rfl⟩
  have hx_C₂ : x ∈ C₂F := (hmem_C₂F x).mpr ⟨hx2, C₂.fst_mem_support_of_mem_edges he₂⟩
  have hy_C₂ : y ∈ C₂F := (hmem_C₂F y).mpr ⟨hy2, C₂.snd_mem_support_of_mem_edges he₂⟩
  obtain ⟨w, Q₁, T₁, hQ₁_eq, hw_C₂, hQ₁_int, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support C₂F R₃₁.reverse
      ⟨x, by rw [Walk.support_reverse, List.mem_reverse]; exact R₃₁.start_mem_support, hx_C₂⟩
  obtain ⟨z, Q₂, T₂, hQ₂_eq, hz_C₂, hQ₂_int, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support C₂F R₃₂
      ⟨y, R₃₂.end_mem_support, hy_C₂⟩
  have hv_not_C₂F : v ∉ C₂F := fun hvF ↦ hv_not_C₂ ((hmem_C₂F v).mp hvF)
  have hvw : v ≠ w := fun h ↦ hv_not_C₂F (h ▸ hw_C₂)
  have hvz : v ≠ z := fun h ↦ hv_not_C₂F (h ▸ hz_C₂)
  cases hQ₁_rev : Q₁.reverse with
  | nil =>
    exact False.elim (hvw rfl)
  | @cons _ w' _ hww' Q₁' =>
    cases hQ₂_rev : Q₂.reverse with
    | nil =>
      exact False.elim (hvz rfl)
    | @cons _ z' _ hzz' Q₂' =>
      -- `R₃H = T₁.reverse ++ (Q₁.reverse ++ Q₂) ++ T₂`, and `Q₁.reverse ++ Q₂` is a path.
      have hR₃H_split : R₃H = (T₁.reverse.append (Q₁.reverse.append Q₂)).append T₂ := by
        have h1 : R₃₁ = T₁.reverse.append Q₁.reverse := by
          have := congrArg Walk.reverse hQ₁_eq
          simpa [Walk.reverse_append] using this
        rw [hR₃_eq, h1, hQ₂_eq, Walk.append_assoc, ← Walk.append_assoc T₁.reverse Q₁.reverse Q₂]
      have hQ_path : (Q₁.reverse.append Q₂).IsPath :=
        Walk.isPath_of_isSubwalk ⟨T₁.reverse, T₂, hR₃H_split⟩ hR₃H_path
      have hwz : w ≠ z := by
        intro hwz_eq
        subst hwz_eq
        have hnd := hQ_path.support_nodup
        rw [hQ₁_rev, Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ((Walk.mem_support_append_iff _ _).mpr (Or.inr Q₂.end_mem_support))
      let Qint : H.Walk w' z' := Q₁'.append Q₂'.reverse
      let H₁ : Set V := {a : V | a ∈ Qint.support}
      have hQint_sub_Q₁ : ∀ a ∈ Q₁'.support, a ∈ Q₁.support ∧ a ≠ w := by
        intro a ha
        have haQ₁ : a ∈ Q₁.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hQ₁_rev, Walk.support_cons]
          exact List.mem_cons_of_mem _ ha
        have haw : a ≠ w := by
          have hnd : (Q₁.reverse).IsPath := hQ_path.of_append_left
          rw [hQ₁_rev] at hnd
          intro heq
          exact hnd.start_notMem_tail_support (by simpa [heq] using ha)
        exact ⟨haQ₁, haw⟩
      have hQint_sub_Q₂ : ∀ a ∈ Q₂'.reverse.support, a ∈ Q₂.support ∧ a ≠ z := by
        intro a ha
        rw [Walk.support_reverse, List.mem_reverse] at ha
        have haQ₂ : a ∈ Q₂.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hQ₂_rev, Walk.support_cons]
          exact List.mem_cons_of_mem _ ha
        have haz : a ≠ z := by
          have hnd : (Q₂.reverse).IsPath := hQ_path.of_append_right.reverse
          rw [hQ₂_rev] at hnd
          intro heq
          exact hnd.start_notMem_tail_support (by simpa [heq] using ha)
        exact ⟨haQ₂, haz⟩
      have h_sub_R₃H : ∀ a ∈ (Q₁.reverse.append Q₂).support, a ∈ R₃H.support := by
        intro a ha
        rw [hR₃H_split]
        exact (Walk.mem_support_append_iff _ _).mpr
          (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inr ha)))
      have hR₃H_C₃ : ∀ a ∈ R₃H.support, ∃ ha1 : ρ a ≠ 1, ⟨a, ha1⟩ ∈ C₃.support := by
        intro a ha
        rw [hR₃H_supp, List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact ⟨b.2, (hR₃_supp b).mp hb⟩
      have hQ₁_sub_Q : ∀ a ∈ Q₁'.support, a ∈ (Q₁.reverse.append Q₂).support := by
        intro a ha
        rw [Walk.mem_support_append_iff, hQ₁_rev, Walk.support_cons]
        exact Or.inl (List.mem_cons_of_mem _ ha)
      have hQ₂_sub_Q : ∀ a ∈ Q₂'.reverse.support, a ∈ (Q₁.reverse.append Q₂).support := by
        intro a ha
        rw [Walk.mem_support_append_iff]
        right
        rw [← List.mem_reverse, ← Walk.support_reverse, hQ₂_rev, Walk.support_cons]
        rw [Walk.support_reverse, List.mem_reverse] at ha
        exact List.mem_cons_of_mem _ ha
      refine ⟨w, z, w', z', H₁, hwz, (hmem_C₂F w).mp hw_C₂, (hmem_C₂F z).mp hz_C₂,
        hR₃H_C₃ w (h_sub_R₃H w (by rw [Walk.mem_support_append_iff, hQ₁_rev]; simp)),
        hR₃H_C₃ z (h_sub_R₃H z
          ((Walk.mem_support_append_iff _ _).mpr (Or.inr Q₂.end_mem_support))),
        ?_, ?_, ?_, hww', hzz', connected_induce_support Qint, ?_, ?_⟩
      · change v ∈ Qint.support
        rw [Walk.mem_support_append_iff]
        exact Or.inl Q₁'.end_mem_support
      · change w' ∈ Qint.support
        exact Qint.start_mem_support
      · change z' ∈ Qint.support
        exact Qint.end_mem_support
      · intro a ha haC₂
        change a ∈ Qint.support at ha
        rw [Walk.mem_support_append_iff] at ha
        rcases ha with ha₁ | ha₂
        · obtain ⟨haQ₁, haw⟩ := hQint_sub_Q₁ a ha₁
          exact hQ₁_int a haQ₁ haw ((hmem_C₂F a).mpr haC₂)
        · obtain ⟨haQ₂, haz⟩ := hQint_sub_Q₂ a ha₂
          exact hQ₂_int a haQ₂ haz ((hmem_C₂F a).mpr haC₂)
      · intro a ha
        change a ∈ Qint.support at ha
        rw [Walk.mem_support_append_iff] at ha
        rcases ha with ha₁ | ha₂
        · exact hR₃H_C₃ a (h_sub_R₃H a (hQ₁_sub_Q a ha₁))
        · exact hR₃H_C₃ a (h_sub_R₃H a (hQ₂_sub_Q a ha₂))

end CycleBridgeQ

end Papers.arxiv_2308_05277
