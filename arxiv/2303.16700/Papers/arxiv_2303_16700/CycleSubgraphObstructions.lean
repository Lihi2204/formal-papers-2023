module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v2), https://arxiv.org/abs/2303.16700v2.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.Defs

/-!
# Spanning-Cycle Subgraph Obstruction Machinery

Extracts a connected `2`-regular spanning subgraph `C ≤ G` from any `HasSpanningCycle G` witness
and provides degree-`2` forced-adjacency propagation and closed-cycle obstruction lemmas for ruling
out spanning cycles in small disjointness graphs, adapted from Section 2.2 (`Hamiltonicity.tex`,
lines 369–419) of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
*Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v2`).

## Main declarations

- `exists_spanningCycleSubgraph`: extracts a connected `2`-regular spanning subgraph `C ≤ G` from
  `HasSpanningCycle G`.
- `cAdj_of_gAdj_two`, `not_cAdj_of_cAdj_two`, `cAdj_of_gAdj_three_not_first`, `cAdj_hop`:
  degree-`2` forced-adjacency and exclusion propagation rules in `C`.
- `false_of_two_cAdj_in_set`, `false_of_cCycle5`, `false_of_cCycle8`: connectivity contradictions
  from closed components, `5`-cycles, and `8`-cycles inside `C`.

## Source correspondence

- Section 2.2 (`Hamiltonicity.tex`, lines 369–419): spanning-cycle
  subgraph extraction, degree-`2` forced-adjacency propagation, and short-cycle obstructions used to
  rule out spanning cycles in $D(P)$ for $|P| = 5$ and convex $|P| = 6$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Spanning-Cycle Subgraph Extraction and Degree-`2` Obstructions -/

section CycleSubgraphHelpers

/-- Every simple graph `G` admitting a spanning cycle contains a connected `2`-regular spanning
subgraph `C ≤ G` (each vertex has exactly two distinct neighbors in `C`). -/
theorem exists_spanningCycleSubgraph {V : Type*} {G : SimpleGraph V}
    (hG : HasSpanningCycle G) :
    ∃ C : SimpleGraph V, C ≤ G ∧ C.Connected ∧
      ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂ := by
  classical
  have hG' := hG
  rw [hasSpanningCycle_def] at hG'
  obtain ⟨_, _, hp⟩ := hG'
  let _ : Fintype V := hp.isHamiltonian_tail.fintype
  have h3 : 3 ≤ Fintype.card V := hG.three_le_card
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  have hcont : SimpleGraph.IsContained (SimpleGraph.cycleGraph (m + 3)) G := by
    rw [← hm]
    exact (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3).mp hG.isHamiltonian
  rcases hcont with ⟨f⟩
  have hbij : Function.Bijective f :=
    ⟨f.injective, f.injective.surjective_of_finite (Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, hm]))⟩
  let e : Fin (m + 3) ≃ V := Equiv.ofBijective f hbij
  have he_apply : ∀ i : Fin (m + 3), e i = f i := fun i ↦ Equiv.ofBijective_apply f hbij i
  let C : SimpleGraph V := {
    Adj := fun u w ↦ (SimpleGraph.cycleGraph (m + 3)).Adj (e.symm u) (e.symm w)
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun u h ↦ (SimpleGraph.cycleGraph (m + 3)).loopless.irrefl (e.symm u) h⟩
  }
  have hC_le : C ≤ G := by
    intro u w hadj
    have hmap := f.toHom.map_adj hadj
    simpa only [SimpleGraph.Copy.toHom_apply, ← he_apply, Equiv.apply_symm_apply] using hmap
  let eIso : SimpleGraph.cycleGraph (m + 3) ≃g C := {
    toEquiv := e
    map_rel_iff' := by simp [C]
  }
  have hC_conn : C.Connected :=
    SimpleGraph.Connected.map eIso.toHom eIso.surjective SimpleGraph.connected_cycleGraph_add_one
  refine ⟨C, hC_le, hC_conn, fun u ↦ ?_⟩
  let i : Fin (m + 3) := e.symm u
  have hne_idx : i - 1 ≠ i + 1 := by
    rw [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    intro h2
    have hval := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  refine ⟨e (i - 1), e (i + 1), e.injective.ne hne_idx, fun w ↦ ?_⟩
  change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj i (e.symm w) ↔
    w = e (i - 1) ∨ w = e (i + 1)
  rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ by rw [← h1, Equiv.apply_symm_apply])
      (fun h2 ↦ by rw [← h2, Equiv.apply_symm_apply]),
    fun h ↦ h.imp (fun h1 ↦ by rw [h1, Equiv.symm_apply_apply])
      (fun h2 ↦ by rw [h2, Equiv.symm_apply_apply])⟩

/-- In a `2`-regular subgraph `C ≤ G`, if all `G`-neighbors of `u` lie in `{a, b}`, then `u` must
be `C`-adjacent to both `a` and `b`. -/
theorem cAdj_of_gAdj_two {V : Type*} {G C : SimpleGraph V} (hC_le : C ≤ G)
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {u a b : V} (hg : ∀ w : V, G.Adj u w → w = a ∨ w = b) :
    C.Adj u a ∧ C.Adj u b := by
  obtain ⟨v₁, v₂, hne, hiff⟩ := hC_deg2 u
  have hv₁ : v₁ = a ∨ v₁ = b := hg v₁ (hC_le ((hiff v₁).mpr (Or.inl rfl)))
  have hv₂ : v₂ = a ∨ v₂ = b := hg v₂ (hC_le ((hiff v₂).mpr (Or.inr rfl)))
  rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨(hiff v₁).mpr (Or.inl rfl), (hiff v₂).mpr (Or.inr rfl)⟩
  · exact ⟨(hiff v₂).mpr (Or.inr rfl), (hiff v₁).mpr (Or.inl rfl)⟩
  · exact False.elim (hne rfl)

/-- In a `2`-regular graph `C`, if `u` is adjacent to two distinct vertices `a` and `b`, then `u`
is not adjacent to any third vertex `c ∉ {a, b}`. -/
theorem not_cAdj_of_cAdj_two {V : Type*} {C : SimpleGraph V}
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {u a b c : V} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : C.Adj u a) (hb : C.Adj u b) :
    ¬ C.Adj u c := by
  obtain ⟨v₁, v₂, _, hiff⟩ := hC_deg2 u
  intro hc
  rcases (hiff a).mp ha with rfl | rfl <;>
    rcases (hiff b).mp hb with rfl | rfl <;>
    rcases (hiff c).mp hc with rfl | rfl
  · exact hab rfl
  · exact hab rfl
  · exact hca rfl
  · exact hcb rfl
  · exact hcb rfl
  · exact hca rfl
  · exact hab rfl
  · exact hab rfl

/-- In a `2`-regular subgraph `C ≤ G`, if all `G`-neighbors of `u` lie in `{a, b, c}` and `u` is
not `C`-adjacent to `a`, then `u` is `C`-adjacent to both `b` and `c`. -/
theorem cAdj_of_gAdj_three_not_first {V : Type*} {G C : SimpleGraph V} (hC_le : C ≤ G)
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {u a b c : V} (hg : ∀ w : V, G.Adj u w → w = a ∨ w = b ∨ w = c)
    (hna : ¬ C.Adj u a) :
    C.Adj u b ∧ C.Adj u c :=
  cAdj_of_gAdj_two le_rfl hC_deg2 fun w hw ↦
    (hg w (hC_le hw)).resolve_left fun hwa ↦ hna (hwa ▸ hw)

/-- Degree-`2` adjacency propagation ("hop" lemma) in a `2`-regular subgraph `C ≤ G`: if `m` is
already `C`-adjacent to distinct vertices `u` and `x`, and all `G`-neighbors of `y ∉ {u, x}` lie
in `{m, z₁, z₂}`, then `y` cannot be `C`-adjacent to `m` and is therefore `C`-adjacent to both
`z₁` and `z₂`. -/
theorem cAdj_hop {V : Type*} {G C : SimpleGraph V} (hC_le : C ≤ G)
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {m u x y z₁ z₂ : V} (hux : u ≠ x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hmu : C.Adj m u) (hmx : C.Adj m x)
    (hgy : ∀ w : V, G.Adj y w → w = m ∨ w = z₁ ∨ w = z₂) :
    C.Adj y z₁ ∧ C.Adj y z₂ :=
  cAdj_of_gAdj_three_not_first hC_le hC_deg2 hgy fun hym ↦
    not_cAdj_of_cAdj_two hC_deg2 hux hyu hyx hmu hmx hym.symm

/-- Connectivity contradiction for a connected `2`-regular graph `C`: no proper nonempty vertex
subset `S` (witnessed by `u₀ ∈ S` and `z₀ ∉ S`) can contain two distinct `C`-neighbors of every
element `u ∈ S`. -/
theorem false_of_two_cAdj_in_set {V : Type*} {C : SimpleGraph V} (hC_conn : C.Connected)
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {S : Set V} {u₀ z₀ : V} (hu₀ : u₀ ∈ S) (hz₀ : z₀ ∉ S)
    (hS : ∀ u ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ C.Adj u a ∧ C.Adj u b) :
    False := by
  have hclosed : ∀ u ∈ S, ∀ w : V, C.Adj u w → w ∈ S := by
    intro u hu w huw
    obtain ⟨a, haS, b, hbS, hab, hua, hub⟩ := hS u hu
    by_cases hwa : w = a
    · exact hwa ▸ haS
    · by_cases hwb : w = b
      · exact hwb ▸ hbS
      · exact False.elim (not_cAdj_of_cAdj_two hC_deg2 hab hwa hwb hua hub huw)
  have hwalk : ∀ {x y : V} (p : C.Walk x y), x ∈ S → y ∈ S := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x m y hadj _ ih => exact fun hx ↦ ih (hclosed x hx m hadj)
  obtain ⟨p⟩ := hC_conn.preconnected u₀ z₀
  exact hz₀ (hwalk p hu₀)

/-- A connected `2`-regular graph `C` cannot contain a `5`-cycle `[x₀, x₁, x₂, x₃, x₄]` while
missing an external vertex `z`. -/
theorem false_of_cCycle5 {V : Type*} {C : SimpleGraph V} (hC_conn : C.Connected)
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {x₀ x₁ x₂ x₃ x₄ : V} (z : V)
    (hnodup : [x₀, x₁, x₂, x₃, x₄, z].Nodup)
    (h01 : C.Adj x₀ x₁) (h12 : C.Adj x₁ x₂) (h23 : C.Adj x₂ x₃)
    (h34 : C.Adj x₃ x₄) (h40 : C.Adj x₄ x₀) :
    False := by
  let L : List V := [x₀, x₁, x₂, x₃, x₄, z]
  have hget : ∀ (i j : Fin 6), i ≠ j →
      L.get (i.cast (rfl : 6 = L.length)) ≠ L.get (j.cast (rfl : 6 = L.length)) :=
    fun _ _ hij h ↦ hij (Fin.cast_injective _ ((List.nodup_iff_injective_get.mp hnodup) h))
  let S : Set V := {x₀, x₁, x₂, x₃, x₄}
  have hzS : z ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hget 5 0 (by decide), hget 5 1 (by decide), hget 5 2 (by decide),
      hget 5 3 (by decide), hget 5 4 (by decide)⟩
  refine false_of_two_cAdj_in_set hC_conn hC_deg2 (S := S) (Set.mem_insert x₀ _) hzS ?_
  intro u hu
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with hu | hu | hu | hu | hu <;> rw [hu]
  · exact ⟨x₄, by simp [S], x₁, by simp [S], hget 4 1 (by decide), h40.symm, h01⟩
  · exact ⟨x₀, by simp [S], x₂, by simp [S], hget 0 2 (by decide), h01.symm, h12⟩
  · exact ⟨x₁, by simp [S], x₃, by simp [S], hget 1 3 (by decide), h12.symm, h23⟩
  · exact ⟨x₂, by simp [S], x₄, by simp [S], hget 2 4 (by decide), h23.symm, h34⟩
  · exact ⟨x₃, by simp [S], x₀, by simp [S], hget 3 0 (by decide), h34.symm, h40⟩

/-- A connected `2`-regular graph `C` cannot contain an `8`-cycle
`[x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇]` while missing an external vertex `z`. -/
theorem false_of_cCycle8 {V : Type*} {C : SimpleGraph V} (hC_conn : C.Connected)
    (hC_deg2 : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, C.Adj u w ↔ w = v₁ ∨ w = v₂)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : V} (z : V)
    (hnodup : [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, z].Nodup)
    (h01 : C.Adj x₀ x₁) (h12 : C.Adj x₁ x₂) (h23 : C.Adj x₂ x₃) (h34 : C.Adj x₃ x₄)
    (h45 : C.Adj x₄ x₅) (h56 : C.Adj x₅ x₆) (h67 : C.Adj x₆ x₇) (h70 : C.Adj x₇ x₀) :
    False := by
  let L : List V := [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, z]
  have hget : ∀ (i j : Fin 9), i ≠ j →
      L.get (i.cast (rfl : 9 = L.length)) ≠ L.get (j.cast (rfl : 9 = L.length)) :=
    fun _ _ hij h ↦ hij (Fin.cast_injective _ ((List.nodup_iff_injective_get.mp hnodup) h))
  let S : Set V := {x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇}
  have hzS : z ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hget 8 0 (by decide), hget 8 1 (by decide), hget 8 2 (by decide),
      hget 8 3 (by decide), hget 8 4 (by decide), hget 8 5 (by decide),
      hget 8 6 (by decide), hget 8 7 (by decide)⟩
  refine false_of_two_cAdj_in_set hC_conn hC_deg2 (S := S) (Set.mem_insert x₀ _) hzS ?_
  intro u hu
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu]
  · exact ⟨x₇, by simp [S], x₁, by simp [S], hget 7 1 (by decide), h70.symm, h01⟩
  · exact ⟨x₀, by simp [S], x₂, by simp [S], hget 0 2 (by decide), h01.symm, h12⟩
  · exact ⟨x₁, by simp [S], x₃, by simp [S], hget 1 3 (by decide), h12.symm, h23⟩
  · exact ⟨x₂, by simp [S], x₄, by simp [S], hget 2 4 (by decide), h23.symm, h34⟩
  · exact ⟨x₃, by simp [S], x₅, by simp [S], hget 3 5 (by decide), h34.symm, h45⟩
  · exact ⟨x₄, by simp [S], x₆, by simp [S], hget 4 6 (by decide), h45.symm, h56⟩
  · exact ⟨x₅, by simp [S], x₇, by simp [S], hget 5 7 (by decide), h56.symm, h67⟩
  · exact ⟨x₆, by simp [S], x₀, by simp [S], hget 6 0 (by decide), h67.symm, h70⟩

end CycleSubgraphHelpers

end Papers.arxiv_2303_16700
