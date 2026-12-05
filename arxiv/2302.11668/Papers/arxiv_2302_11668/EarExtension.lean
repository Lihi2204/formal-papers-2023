module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, Nathaniel Harms,
   George B. Mertzios, Viktor Zamaraev, "Graphs with minimum fractional domatic number",
   arXiv:2302.11668, https://arxiv.org/abs/2302.11668. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11668.Defs

/-!
# `(x, y)`-Nice Configurations and Ear Extension

Monotonicity and isomorphism invariance for `(x, y)`-nice `(2r + 1, r)`-configurations, the ear
extension construction extending an `(x, y)`-nice configuration across a path or binary path, and
the upgrade of any `(2k + 1, k)`-configuration on a finite graph to an `(x, y)`-nice
`(2r + 1, r)`-configuration for some `r ≤ 2k + 1`, formalized under standard Lean axioms.

## Main declarations

- **Monotonicity, isomorphism invariance, and parameter bound**:
  `Papers.arxiv_2302_11668.IsXYNice.two_le`,
  `Papers.arxiv_2302_11668.AdmitsXYNice.two_le`,
  `Papers.arxiv_2302_11668.IsXYNice.of_spanning_le`,
  `Papers.arxiv_2302_11668.AdmitsXYNice.of_spanning_le`,
  `Papers.arxiv_2302_11668.isXYNice_map_of_iso`,
  `Papers.arxiv_2302_11668.admitsXYNice_iff_of_iso`.
- **Ear extension along paths and binary paths**:
  `Papers.arxiv_2302_11668.admitsConfig_of_admitsXYNice_of_isPath`,
  `Papers.arxiv_2302_11668.admitsConfig_of_admitsXYNice_of_isBinaryPath`,
  `Papers.arxiv_2302_11668.admitsConfig_of_admitsXYNice_subgraph`.
- **Upgrading `(2k + 1, k)`-configurations to `(x, y)`-nice configurations**:
  `Papers.arxiv_2302_11668.exists_isXYNice_of_isConfig`,
  `Papers.arxiv_2302_11668.exists_admitsXYNice_of_admitsConfig`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 3:
  - `(x, y)`-nice configuration properties: `IsXYNice.two_le`, `AdmitsXYNice.two_le`,
    `IsXYNice.of_spanning_le`, `AdmitsXYNice.of_spanning_le`, `isXYNice_map_of_iso`,
    `admitsXYNice_iff_of_iso`.
  - `\label{lem:earExtension}`: `admitsConfig_of_admitsXYNice_of_isPath`,
    `admitsConfig_of_admitsXYNice_of_isBinaryPath`, `admitsConfig_of_admitsXYNice_subgraph`.
- Section 3: `exists_isXYNice_of_isConfig`,
  `exists_admitsXYNice_of_admitsConfig`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11668

open SimpleGraph

/-! ### 1. Monotonicity, Isomorphism Invariance, and Parameter Bound for `IsXYNice` -/

/-- Any `(x, y)`-nice `(2r + 1, r)`-configuration has `2 ≤ r`, since both `configOnlyLeft D x y`
and `configBoth D x y` are nonempty and their cardinalities sum to `r`. -/
theorem IsXYNice.two_le {V : Type*} {G : SimpleGraph V} {x y : V} {r : ℕ}
    {D : Multiset (Finset V)} (h : IsXYNice G x y r D) : 2 ≤ r := by
  have h1 : 1 ≤ (configOnlyLeft D x y).card :=
    Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr h.2.2.2.2.1)
  have h2 : 1 ≤ (configBoth D x y).card :=
    Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr h.2.2.2.2.2.2)
  have hcov := vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth D x y
  have hx := h.2.2.1
  omega

/-- If `G` admits an `(x, y)`-nice `(2r + 1, r)`-configuration, then `2 ≤ r`. -/
lemma AdmitsXYNice.two_le {V : Type*} {G : SimpleGraph V} {x y : V} {r : ℕ}
    (h : AdmitsXYNice G x y r) : 2 ≤ r :=
  let ⟨_, hD⟩ := h; hD.two_le

/-- Spanning-subgraph monotonicity for `IsXYNice`: adding edges preserves `(x, y)`-niceness. -/
theorem IsXYNice.of_spanning_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    {x y : V} {r : ℕ} {D : Multiset (Finset V)} (h : IsXYNice G x y r D) :
    IsXYNice H x y r D :=
  ⟨h.1, h.2.1.of_spanning_le hle, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Spanning-subgraph monotonicity for `AdmitsXYNice`. -/
theorem AdmitsXYNice.of_spanning_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    {x y : V} {r : ℕ} (h : AdmitsXYNice G x y r) :
    AdmitsXYNice H x y r :=
  let ⟨D, hD⟩ := h; ⟨D, hD.of_spanning_le hle⟩

private lemma configOnlyLeft_map_embedding {V W : Type*} (f : V ↪ W)
    (D : Multiset (Finset V)) (x y : V) :
    configOnlyLeft (D.map fun S ↦ S.map f) (f x) (f y) =
      (configOnlyLeft D x y).map fun S ↦ S.map f := by
  classical
  simp only [configOnlyLeft_def, Multiset.filter_map]
  congr 2; ext S; simp

private lemma configOnlyRight_map_embedding {V W : Type*} (f : V ↪ W)
    (D : Multiset (Finset V)) (x y : V) :
    configOnlyRight (D.map fun S ↦ S.map f) (f x) (f y) =
      (configOnlyRight D x y).map fun S ↦ S.map f := by
  classical
  simp only [configOnlyRight_def, Multiset.filter_map]
  congr 2; ext S; simp

private lemma configBoth_map_embedding {V W : Type*} (f : V ↪ W)
    (D : Multiset (Finset V)) (x y : V) :
    configBoth (D.map fun S ↦ S.map f) (f x) (f y) =
      (configBoth D x y).map fun S ↦ S.map f := by
  classical
  simp only [configBoth_def, Multiset.filter_map]
  congr 2; ext S; simp

/-- Pushforward of an `(x, y)`-nice `(2r + 1, r)`-configuration along a graph isomorphism. -/
theorem isXYNice_map_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x y : V} {r : ℕ} {D : Multiset (Finset V)} (h : IsXYNice G x y r D) :
    IsXYNice H (e x) (e y) r (D.map fun S ↦ S.map e.toEquiv.toEmbedding) := by
  refine ⟨e.injective.ne h.1, isConfig_map_of_iso e h.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (vertexCoverCount_map_embedding e.toEquiv.toEmbedding D x).trans h.2.2.1
  · simpa using (vertexCoverCount_map_embedding e.toEquiv.toEmbedding D y).trans h.2.2.2.1
  · have hmap := configOnlyLeft_map_embedding e.toEquiv.toEmbedding D x y
    change configOnlyLeft (D.map fun S ↦ S.map e.toEquiv.toEmbedding)
      (e.toEquiv.toEmbedding x) (e.toEquiv.toEmbedding y) ≠ 0
    rw [hmap]
    simp [h.2.2.2.2.1]
  · have hmap := configOnlyRight_map_embedding e.toEquiv.toEmbedding D x y
    change configOnlyRight (D.map fun S ↦ S.map e.toEquiv.toEmbedding)
      (e.toEquiv.toEmbedding x) (e.toEquiv.toEmbedding y) ≠ 0
    rw [hmap]
    simp [h.2.2.2.2.2.1]
  · have hmap := configBoth_map_embedding e.toEquiv.toEmbedding D x y
    change configBoth (D.map fun S ↦ S.map e.toEquiv.toEmbedding)
      (e.toEquiv.toEmbedding x) (e.toEquiv.toEmbedding y) ≠ 0
    rw [hmap]
    simp [h.2.2.2.2.2.2]

/-- Graph isomorphisms preserve the existence of `(x, y)`-nice `(2r + 1, r)`-configurations. -/
theorem admitsXYNice_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {x y : V} {r : ℕ} :
    AdmitsXYNice G x y r ↔ AdmitsXYNice H (e x) (e y) r := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨_, isXYNice_map_of_iso e hD⟩, fun ⟨D, hD⟩ ↦ ?_⟩
  have h' := isXYNice_map_of_iso e.symm hD
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  have hy : e.symm (e y) = y := e.symm_apply_apply y
  exact ⟨_, hx ▸ hy ▸ h'⟩

/-! ### 2. Ear Extension Along Paths and Binary Paths -/

private lemma isChain_getElem {V : Type*} {R : V → V → Prop} :
    ∀ {L : List V}, L.IsChain R → ∀ (k : ℕ) (hk : k + 1 < L.length), R L[k] L[k + 1]
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => (List.isChain_cons_cons.mp h).1
  | _ :: _ :: _, h, k + 1, hk =>
    isChain_getElem (List.isChain_cons_cons.mp h).2 k (by simp at hk ⊢; omega)

private noncomputable def pathResidueFinset {V : Type*} (I : List V) (α : ℕ) : Finset V := by
  classical
  exact (Finset.univ.filter fun j : Fin I.length ↦ (j.1 + 1) % 3 = α).image fun j ↦ I[j]

private lemma mem_pathResidueFinset {V : Type*} {I : List V} {α : ℕ} {v : V} :
    v ∈ pathResidueFinset I α ↔ ∃ j : Fin I.length, (j.1 + 1) % 3 = α ∧ I[j] = v := by
  classical simp [pathResidueFinset]

private lemma mem_list_of_mem_pathResidueFinset {V : Type*} {I : List V} {α : ℕ} {v : V}
    (hv : v ∈ pathResidueFinset I α) : v ∈ I := by
  obtain ⟨j, _, rfl⟩ := mem_pathResidueFinset.mp hv
  exact List.getElem_mem j.2

private lemma eq_of_mem_pathResidueFinset {V : Type*} {I : List V} (hnd : I.Nodup)
    {α β : ℕ} {v : V} (hα : v ∈ pathResidueFinset I α) (hβ : v ∈ pathResidueFinset I β) :
    α = β := by
  obtain ⟨j₁, hj₁, rfl⟩ := mem_pathResidueFinset.mp hα
  obtain ⟨j₂, hj₂, heq⟩ := mem_pathResidueFinset.mp hβ
  have hjeq : j₁.1 = j₂.1 := (hnd.getElem_inj_iff).mp heq.symm
  omega

private lemma vertexCoverCount_map_union {V : Type*} [DecidableEq V]
    (M : Multiset (Finset V)) (R : Finset V) (v : V) :
    vertexCoverCount (M.map (· ∪ R)) v =
      if v ∈ R then M.card else vertexCoverCount M v := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M ih =>
    rw [Multiset.map_cons, vertexCoverCount_cons, vertexCoverCount_cons, ih]
    by_cases hvR : v ∈ R <;> by_cases hvS : v ∈ S <;> simp [hvR, hvS, Nat.add_comm]

private lemma path_internal_adj {V : Type*} {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length) :
    G.Adj x (I[0]'(by omega)) ∧ G.Adj (I[I.length - 1]'(by omega)) y ∧
      ∀ (j : ℕ) (hj : j + 1 < I.length), G.Adj I[j] I[j + 1] := by
  have hlen : (x :: (I ++ [y])).length = I.length + 2 := by simp
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · have h0 := isChain_getElem hchain 0 (by omega)
    simpa [List.getElem_append_left (by omega : 0 < I.length)] using h0
  · have hs1 := isChain_getElem hchain I.length (by omega)
    have hleft : (x :: (I ++ [y]))[I.length]'(by omega) = I[I.length - 1]'(by omega) := by
      rcases I with _ | ⟨a, L⟩
      · simp at hs
      · simp only [List.length_cons, Nat.add_sub_cancel]
        rw [List.getElem_cons_succ, List.getElem_append_left (by simp)]
    have hright : (x :: (I ++ [y]))[I.length + 1]'(by omega) = y := by
      rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
      simp
    rwa [hleft, hright] at hs1
  · have hj1 := isChain_getElem hchain (j + 1) (by omega)
    have hleft : (x :: (I ++ [y]))[j + 1]'(by omega) = I[j] := by
      rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
    have hright : (x :: (I ++ [y]))[j + 2]'(by omega) = I[j + 1] := by
      rw [List.getElem_cons_succ, List.getElem_append_left hj]
    rwa [hleft, hright] at hj1

private lemma dominates_internal_R0_of_mem_left {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length) (hmod : I.length % 3 ≠ 2)
    {S : Finset V} (hxS : x ∈ S) {u : V} (huI : u ∈ I) (hu : u ∉ S ∪ pathResidueFinset I 0) :
    ∃ w ∈ S ∪ pathResidueFinset I 0, G.Adj u w := by
  obtain ⟨hadj_x, _, hadj_step⟩ := path_internal_adj hchain hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huI
  have hnot0 : (j + 1) % 3 ≠ 0 := fun h0 ↦
    hu (Finset.mem_union_right _ (mem_pathResidueFinset.mpr ⟨⟨j, hj⟩, h0, rfl⟩))
  rcases (by omega : (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2) with h1 | h2
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ⟨x, Finset.mem_union_left _ hxS, hadj_x.symm⟩
    · refine ⟨I[j - 1], Finset.mem_union_right _
        (mem_pathResidueFinset.mpr ⟨⟨j - 1, by omega⟩, by dsimp; omega, rfl⟩), ?_⟩
      simpa [Nat.sub_add_cancel hjpos] using (hadj_step (j - 1) (by omega)).symm
  · have hj1 : j + 1 < I.length := by omega
    exact ⟨I[j + 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j + 1, hj1⟩, by dsimp; omega, rfl⟩), hadj_step j hj1⟩

private lemma dominates_internal_R0_of_mem_both {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length)
    {S : Finset V} (hxS : x ∈ S) (hyS : y ∈ S) {u : V} (huI : u ∈ I)
    (hu : u ∉ S ∪ pathResidueFinset I 0) :
    ∃ w ∈ S ∪ pathResidueFinset I 0, G.Adj u w := by
  obtain ⟨hadj_x, hadj_y, hadj_step⟩ := path_internal_adj hchain hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huI
  have hnot0 : (j + 1) % 3 ≠ 0 := fun h0 ↦
    hu (Finset.mem_union_right _ (mem_pathResidueFinset.mpr ⟨⟨j, hj⟩, h0, rfl⟩))
  rcases (by omega : (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2) with h1 | h2
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ⟨x, Finset.mem_union_left _ hxS, hadj_x.symm⟩
    · refine ⟨I[j - 1], Finset.mem_union_right _
        (mem_pathResidueFinset.mpr ⟨⟨j - 1, by omega⟩, by dsimp; omega, rfl⟩), ?_⟩
      simpa [Nat.sub_add_cancel hjpos] using (hadj_step (j - 1) (by omega)).symm
  · by_cases hj1 : j + 1 < I.length
    · exact ⟨I[j + 1], Finset.mem_union_right _
        (mem_pathResidueFinset.mpr ⟨⟨j + 1, hj1⟩, by dsimp; omega, rfl⟩), hadj_step j hj1⟩
    · have hjeq : j = I.length - 1 := by omega
      exact ⟨y, Finset.mem_union_left _ hyS, hjeq ▸ hadj_y⟩

private lemma dominates_internal_R1_of_mod_ne_zero {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length) (hmod : I.length % 3 ≠ 0)
    (S : Finset V) {u : V} (huI : u ∈ I) (hu : u ∉ S ∪ pathResidueFinset I 1) :
    ∃ w ∈ S ∪ pathResidueFinset I 1, G.Adj u w := by
  obtain ⟨_, _, hadj_step⟩ := path_internal_adj hchain hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huI
  have hnot1 : (j + 1) % 3 ≠ 1 := fun h1 ↦
    hu (Finset.mem_union_right _ (mem_pathResidueFinset.mpr ⟨⟨j, hj⟩, h1, rfl⟩))
  rcases (by omega : (j + 1) % 3 = 2 ∨ (j + 1) % 3 = 0) with h2 | h0
  · have hjpos : 1 ≤ j := by omega
    refine ⟨I[j - 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j - 1, by omega⟩, by dsimp; omega, rfl⟩), ?_⟩
    simpa [Nat.sub_add_cancel hjpos] using (hadj_step (j - 1) (by omega)).symm
  · have hj1 : j + 1 < I.length := by omega
    exact ⟨I[j + 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j + 1, hj1⟩, by dsimp; omega, rfl⟩), hadj_step j hj1⟩

private lemma dominates_internal_R1_of_mem_right {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length)
    {S : Finset V} (hyS : y ∈ S) {u : V} (huI : u ∈ I)
    (hu : u ∉ S ∪ pathResidueFinset I 1) :
    ∃ w ∈ S ∪ pathResidueFinset I 1, G.Adj u w := by
  obtain ⟨_, hadj_y, hadj_step⟩ := path_internal_adj hchain hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huI
  have hnot1 : (j + 1) % 3 ≠ 1 := fun h1 ↦
    hu (Finset.mem_union_right _ (mem_pathResidueFinset.mpr ⟨⟨j, hj⟩, h1, rfl⟩))
  rcases (by omega : (j + 1) % 3 = 2 ∨ (j + 1) % 3 = 0) with h2 | h0
  · have hjpos : 1 ≤ j := by omega
    refine ⟨I[j - 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j - 1, by omega⟩, by dsimp; omega, rfl⟩), ?_⟩
    simpa [Nat.sub_add_cancel hjpos] using (hadj_step (j - 1) (by omega)).symm
  · by_cases hj1 : j + 1 < I.length
    · exact ⟨I[j + 1], Finset.mem_union_right _
        (mem_pathResidueFinset.mpr ⟨⟨j + 1, hj1⟩, by dsimp; omega, rfl⟩), hadj_step j hj1⟩
    · have hjeq : j = I.length - 1 := by omega
      exact ⟨y, Finset.mem_union_left _ hyS, hjeq ▸ hadj_y⟩

private lemma dominates_internal_R2_of_mod_ne_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length) (hmod : I.length % 3 ≠ 1)
    (S : Finset V) {u : V} (huI : u ∈ I) (hu : u ∉ S ∪ pathResidueFinset I 2) :
    ∃ w ∈ S ∪ pathResidueFinset I 2, G.Adj u w := by
  obtain ⟨_, _, hadj_step⟩ := path_internal_adj hchain hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huI
  have hnot2 : (j + 1) % 3 ≠ 2 := fun h2 ↦
    hu (Finset.mem_union_right _ (mem_pathResidueFinset.mpr ⟨⟨j, hj⟩, h2, rfl⟩))
  rcases (by omega : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1) with h0 | h1
  · have hjpos : 1 ≤ j := by omega
    refine ⟨I[j - 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j - 1, by omega⟩, by dsimp; omega, rfl⟩), ?_⟩
    simpa [Nat.sub_add_cancel hjpos] using (hadj_step (j - 1) (by omega)).symm
  · have hj1 : j + 1 < I.length := by omega
    exact ⟨I[j + 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j + 1, hj1⟩, by dsimp; omega, rfl⟩), hadj_step j hj1⟩

private lemma dominates_internal_R2_of_mem_right {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {I : List V}
    (hchain : (x :: (I ++ [y])).IsChain G.Adj) (hs : 1 ≤ I.length)
    {S : Finset V} (hyS : y ∈ S) {u : V} (huI : u ∈ I)
    (hu : u ∉ S ∪ pathResidueFinset I 2) :
    ∃ w ∈ S ∪ pathResidueFinset I 2, G.Adj u w := by
  obtain ⟨_, hadj_y, hadj_step⟩ := path_internal_adj hchain hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huI
  have hnot2 : (j + 1) % 3 ≠ 2 := fun h2 ↦
    hu (Finset.mem_union_right _ (mem_pathResidueFinset.mpr ⟨⟨j, hj⟩, h2, rfl⟩))
  rcases (by omega : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1) with h0 | h1
  · have hjpos : 1 ≤ j := by omega
    refine ⟨I[j - 1], Finset.mem_union_right _
      (mem_pathResidueFinset.mpr ⟨⟨j - 1, by omega⟩, by dsimp; omega, rfl⟩), ?_⟩
    simpa [Nat.sub_add_cancel hjpos] using (hadj_step (j - 1) (by omega)).symm
  · by_cases hj1 : j + 1 < I.length
    · exact ⟨I[j + 1], Finset.mem_union_right _
        (mem_pathResidueFinset.mpr ⟨⟨j + 1, hj1⟩, by dsimp; omega, rfl⟩), hadj_step j hj1⟩
    · have hjeq : j = I.length - 1 := by omega
      exact ⟨y, Finset.mem_union_left _ hyS, hjeq ▸ hadj_y⟩

private lemma isConfig_three_way_extension {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {I : List V} (hnd : I.Nodup) {r : ℕ}
    {D M₀ M₁ M₂ : Multiset (Finset V)} (hpart : M₀ + M₁ + M₂ = D)
    (hcardD : D.card = 2 * r + 1)
    (hdisj : ∀ S ∈ D, ∀ v ∈ I, v ∉ S)
    (hcov_ext : ∀ v ∉ I, vertexCoverCount D v ≤ r)
    (hc₀ : M₀.card ≤ r) (hc₁ : M₁.card ≤ r) (hc₂ : M₂.card ≤ r)
    (hdom₀ : ∀ S ∈ M₀, G.IsDominatingSet ((S ∪ pathResidueFinset I 0 : Finset V) : Set V))
    (hdom₁ : ∀ S ∈ M₁, G.IsDominatingSet ((S ∪ pathResidueFinset I 1 : Finset V) : Set V))
    (hdom₂ : ∀ S ∈ M₂, G.IsDominatingSet ((S ∪ pathResidueFinset I 2 : Finset V) : Set V)) :
    IsConfig G (2 * r + 1) r
      (M₀.map (· ∪ pathResidueFinset I 0) + M₁.map (· ∪ pathResidueFinset I 1) +
        M₂.map (· ∪ pathResidueFinset I 2)) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hc : M₀.card + M₁.card + M₂.card = D.card := by rw [← hpart]; simp
    simp [hc, hcardD]
  · intro T hT
    rcases Multiset.mem_add.mp hT with hT01 | hT2
    · rcases Multiset.mem_add.mp hT01 with hT0 | hT1
      · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT0
        exact hdom₀ S hS
      · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT1
        exact hdom₁ S hS
    · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT2
      exact hdom₂ S hS
  · intro v
    rw [vertexCoverCount_add, vertexCoverCount_add, vertexCoverCount_map_union,
      vertexCoverCount_map_union, vertexCoverCount_map_union]
    by_cases hvI : v ∈ I
    · have hvD : vertexCoverCount D v = 0 := by
        rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
        exact fun S hS ↦ hdisj S hS v hvI
      have hv012 : vertexCoverCount M₀ v + vertexCoverCount M₁ v + vertexCoverCount M₂ v = 0 := by
        rw [← vertexCoverCount_add, ← vertexCoverCount_add, hpart, hvD]
      have hv0 : vertexCoverCount M₀ v = 0 := by omega
      have hv1 : vertexCoverCount M₁ v = 0 := by omega
      have hv2 : vertexCoverCount M₂ v = 0 := by omega
      rw [hv0, hv1, hv2]
      by_cases hr0 : v ∈ pathResidueFinset I 0
      · have hr1 : v ∉ pathResidueFinset I 1 := fun h ↦
          absurd (eq_of_mem_pathResidueFinset hnd hr0 h) (by omega)
        have hr2 : v ∉ pathResidueFinset I 2 := fun h ↦
          absurd (eq_of_mem_pathResidueFinset hnd hr0 h) (by omega)
        simp [hr0, hr1, hr2, hc₀]
      · by_cases hr1 : v ∈ pathResidueFinset I 1
        · have hr2 : v ∉ pathResidueFinset I 2 := fun h ↦
            absurd (eq_of_mem_pathResidueFinset hnd hr1 h) (by omega)
          simp [hr0, hr1, hr2, hc₁]
        · by_cases hr2 : v ∈ pathResidueFinset I 2 <;> simp [hr0, hr1, hr2, hc₂]
    · have hr0 : v ∉ pathResidueFinset I 0 := fun h ↦ hvI (mem_list_of_mem_pathResidueFinset h)
      have hr1 : v ∉ pathResidueFinset I 1 := fun h ↦ hvI (mem_list_of_mem_pathResidueFinset h)
      have hr2 : v ∉ pathResidueFinset I 2 := fun h ↦ hvI (mem_list_of_mem_pathResidueFinset h)
      simp only [hr0, hr1, hr2, ↓reduceIte, ← vertexCoverCount_add, hpart]
      exact hcov_ext v hvI

/-- Ear-extension lemma along a simple path: if `p : G.Walk x y` is a path with distinct endpoints
`x ≠ y` and the induced subgraph `H` obtained by deleting all internal vertices of `p` admits an
`(x, y)`-nice `(2r + 1, r)`-configuration, then `G` admits a `(2r + 1, r)`-configuration. -/
theorem admitsConfig_of_admitsXYNice_of_isPath {V : Type*} {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) {r : ℕ}
    (hH : AdmitsXYNice (G.induce (internalSupport p)ᶜ)
      ⟨x, left_notMem_internalSupport p⟩ ⟨y, right_notMem_internalSupport p⟩ r) :
    AdmitsConfig G (2 * r + 1) r := by
  classical
  obtain ⟨I, hsupp, hnd, hne_xy, -⟩ := hp.exists_support_eq_cons_append hxy
  have hmem_int : ∀ w : V, w ∈ internalSupport p ↔ w ∈ I := fun w ↦ by
    rw [mem_internalSupport, hsupp]
    simp only [List.mem_cons, List.mem_append]
    refine ⟨fun ⟨hm, hwx, hwy⟩ ↦ ?_, fun hwI ↦ ⟨Or.inr (Or.inl hwI), hne_xy w hwI⟩⟩
    rcases hm with rfl | hwI | hw_end
    · exact absurd rfl hwx
    · exact hwI
    · simp only [List.not_mem_nil, or_false] at hw_end
      exact absurd hw_end hwy
  rcases Nat.eq_zero_or_pos I.length with hs0 | hs
  · have hno_int : ∀ w : V, w ∉ internalSupport p := fun w hw ↦ by
      have hwI := (hmem_int w).mp hw
      rw [List.length_eq_zero_iff.mp hs0] at hwI
      simp at hwI
    let e : G.induce (internalSupport p)ᶜ ≃g G :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, hno_int v⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    obtain ⟨D₀, hD₀⟩ := hH
    exact ⟨_, isConfig_map_of_iso e hD₀.2.1⟩
  · have hchain : (x :: (I ++ [y])).IsChain G.Adj := hsupp ▸ p.isChain_adj_support
    obtain ⟨D₀, hD₀⟩ := hH
    let U : Set V := (internalSupport p)ᶜ
    let x' : U := ⟨x, left_notMem_internalSupport p⟩
    let y' : U := ⟨y, right_notMem_internalSupport p⟩
    let emb : U ↪ V := Function.Embedding.subtype _
    let D : Multiset (Finset V) := D₀.map fun S₀ ↦ S₀.map emb
    have hD_card : D.card = 2 * r + 1 := by simp [D, hD₀.2.1.card_eq]
    have hdisj : ∀ S ∈ D, ∀ v ∈ I, v ∉ S := by
      intro S hS v hvI hvS
      obtain ⟨S₀, _, rfl⟩ := Multiset.mem_map.mp hS
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_map.mp hvS
      exact hw ((hmem_int w).mpr hvI)
    have hdom_ext : ∀ S ∈ D, ∀ u ∉ I, u ∉ S → ∃ w ∈ S, G.Adj u w := by
      intro S hS u huI huS
      obtain ⟨S₀, hS₀, rfl⟩ := Multiset.mem_map.mp hS
      let u' : U := ⟨u, fun hu ↦ huI ((hmem_int u).mp hu)⟩
      have hu'S₀ : u' ∉ S₀ := fun hm ↦ huS (Finset.mem_map_of_mem emb hm)
      obtain ⟨w', hw'S₀, hadj⟩ :=
        ((G.induce U).isDominatingSet_iff _).mp
          (hD₀.2.1.isDominatingSet hS₀) u' hu'S₀
      exact ⟨emb w', Finset.mem_map_of_mem emb hw'S₀, hadj⟩
    have hlift_dom : ∀ {S : Finset V} {R : Finset V}, S ∈ D →
        (∀ u ∈ I, u ∉ S ∪ R → ∃ w ∈ S ∪ R, G.Adj u w) →
        G.IsDominatingSet ((S ∪ R : Finset V) : Set V) := by
      intro S R hS hint
      rw [G.isDominatingSet_iff]
      intro u hu
      have hu' : u ∉ S ∪ R := by simpa using hu
      by_cases huI : u ∈ I
      · obtain ⟨w, hw, hadj⟩ := hint u huI hu'
        exact ⟨w, by simpa using hw, hadj⟩
      · obtain ⟨w, hwS, hadj⟩ := hdom_ext S hS u huI (fun hm ↦ hu' (Finset.mem_union_left _ hm))
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ hwS), hadj⟩
    have hcov_ext : ∀ v ∉ I, vertexCoverCount D v ≤ r := by
      intro v hvI
      let v' : U := ⟨v, fun hv ↦ hvI ((hmem_int v).mp hv)⟩
      have heq : vertexCoverCount D v = vertexCoverCount D₀ v' :=
        vertexCoverCount_map_embedding emb D₀ v'
      exact heq ▸ hD₀.2.1.vertexCoverCount_le v'
    have hcov_x : vertexCoverCount D x = r :=
      (vertexCoverCount_map_embedding emb D₀ x').trans hD₀.2.2.1
    have hcov_y : vertexCoverCount D y = r :=
      (vertexCoverCount_map_embedding emb D₀ y').trans hD₀.2.2.2.1
    have hx_ne : configOnlyLeft D x y ≠ 0 := by
      have hmap := configOnlyLeft_map_embedding emb D₀ x' y'
      change configOnlyLeft D (emb x') (emb y') ≠ 0
      rw [hmap]; simp only [ne_eq, Multiset.map_eq_zero]; exact hD₀.2.2.2.2.1
    have hy_ne : configOnlyRight D x y ≠ 0 := by
      have hmap := configOnlyRight_map_embedding emb D₀ x' y'
      change configOnlyRight D (emb x') (emb y') ≠ 0
      rw [hmap]; simp only [ne_eq, Multiset.map_eq_zero]; exact hD₀.2.2.2.2.2.1
    have hxy_ne : configBoth D x y ≠ 0 := by
      have hmap := configBoth_map_embedding emb D₀ x' y'
      change configBoth D (emb x') (emb y') ≠ 0
      rw [hmap]; simp only [ne_eq, Multiset.map_eq_zero]; exact hD₀.2.2.2.2.2.2
    have hcard_x_pos : 1 ≤ (configOnlyLeft D x y).card :=
      Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr hx_ne)
    have hcard_y_pos : 1 ≤ (configOnlyRight D x y).card :=
      Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr hy_ne)
    have hcard_xy_pos : 1 ≤ (configBoth D x y).card :=
      Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr hxy_ne)
    have hsum_x : (configOnlyLeft D x y).card + (configBoth D x y).card = r :=
      (vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth D x y).symm.trans hcov_x
    have hsum_y : (configOnlyRight D x y).card + (configBoth D x y).card = r :=
      (vertexCoverCount_right_eq_card_configOnlyRight_add_configBoth D x y).symm.trans hcov_y
    have hsum_all := (card_eq_sum_configParts D x y).symm.trans hD_card
    have hpart_base := eq_configOnlyLeft_add_configOnlyRight_add_configBoth_add_configNeither D x y
    rcases (by omega : I.length % 3 = 0 ∨ I.length % 3 = 1 ∨ I.length % 3 = 2) with
      hm0 | hm1 | hm2
    · refine ⟨_, isConfig_three_way_extension hnd
        (M₀ := configOnlyLeft D x y + configBoth D x y)
        (M₁ := configOnlyRight D x y)
        (M₂ := configNeither D x y)
        (by
          conv_rhs => rw [hpart_base]
          ac_rfl)
        hD_card hdisj hcov_ext
        (by simp [hsum_x]) (by omega) (by omega) ?_ ?_ ?_⟩
      · intro S hS
        rcases Multiset.mem_add.mp hS with hSx | hSxy
        · obtain ⟨hSD, hxS, -⟩ := mem_configOnlyLeft.mp hSx
          exact hlift_dom hSD fun u huI hu ↦
            dominates_internal_R0_of_mem_left hchain hs (by omega) hxS huI hu
        · obtain ⟨hSD, hxS, -⟩ := mem_configBoth.mp hSxy
          exact hlift_dom hSD fun u huI hu ↦
            dominates_internal_R0_of_mem_left hchain hs (by omega) hxS huI hu
      · intro S hSy
        obtain ⟨hSD, -, hyS⟩ := mem_configOnlyRight.mp hSy
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R1_of_mem_right hchain hs hyS huI hu
      · intro S hSn
        obtain ⟨hSD, -, -⟩ := mem_configNeither.mp hSn
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R2_of_mod_ne_one hchain hs (by omega) S huI hu
    · refine ⟨_, isConfig_three_way_extension hnd
        (M₀ := configOnlyLeft D x y + configBoth D x y)
        (M₁ := configNeither D x y)
        (M₂ := configOnlyRight D x y)
        (by
          conv_rhs => rw [hpart_base]
          ac_rfl)
        hD_card hdisj hcov_ext
        (by simp [hsum_x]) (by omega) (by omega) ?_ ?_ ?_⟩
      · intro S hS
        rcases Multiset.mem_add.mp hS with hSx | hSxy
        · obtain ⟨hSD, hxS, -⟩ := mem_configOnlyLeft.mp hSx
          exact hlift_dom hSD fun u huI hu ↦
            dominates_internal_R0_of_mem_left hchain hs (by omega) hxS huI hu
        · obtain ⟨hSD, hxS, -⟩ := mem_configBoth.mp hSxy
          exact hlift_dom hSD fun u huI hu ↦
            dominates_internal_R0_of_mem_left hchain hs (by omega) hxS huI hu
      · intro S hSn
        obtain ⟨hSD, -, -⟩ := mem_configNeither.mp hSn
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R1_of_mod_ne_zero hchain hs (by omega) S huI hu
      · intro S hSy
        obtain ⟨hSD, -, hyS⟩ := mem_configOnlyRight.mp hSy
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R2_of_mem_right hchain hs hyS huI hu
    · obtain ⟨L, hL⟩ : ∃ L : List (Finset V), (L : Multiset (Finset V)) = configNeither D x y :=
        Quot.exists_rep (configNeither D x y)
      let t : ℕ := min (r - (configOnlyLeft D x y).card) (configNeither D x y).card
      have ht_le : t ≤ L.length := by
        have hlen : L.length = (configNeither D x y).card := by rw [← hL]; simp
        exact hlen ▸ Nat.min_le_right _ _
      let N₁ : Multiset (Finset V) := (L.take t : Multiset (Finset V))
      let N₂ : Multiset (Finset V) := (L.drop t : Multiset (Finset V))
      have hN_sum : N₁ + N₂ = configNeither D x y := by
        dsimp only [N₁, N₂]
        rw [← hL, Multiset.coe_add, List.take_append_drop]
      have hN₁_card : N₁.card = t := by simp [N₁, List.length_take_of_le ht_le]
      have hN₂_card : N₂.card = (configNeither D x y).card - t := by
        have hlen : L.length = (configNeither D x y).card := by rw [← hL]; simp
        simp [N₂, hlen]
      refine ⟨_, isConfig_three_way_extension hnd
        (M₀ := configBoth D x y)
        (M₁ := configOnlyLeft D x y + N₁)
        (M₂ := configOnlyRight D x y + N₂)
        (by
          conv_rhs => rw [hpart_base, ← hN_sum]
          ac_rfl)
        hD_card hdisj hcov_ext
        (by omega)
        (by simp [hN₁_card]; omega)
        (by simp [hN₂_card]; omega) ?_ ?_ ?_⟩
      · intro S hSxy
        obtain ⟨hSD, hxS, hyS⟩ := mem_configBoth.mp hSxy
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R0_of_mem_both hchain hs hxS hyS huI hu
      · intro S hS
        have hSD : S ∈ D := by
          rcases Multiset.mem_add.mp hS with hSx | hSN₁
          · exact (mem_configOnlyLeft.mp hSx).1
          · have hSn : S ∈ configNeither D x y := hN_sum ▸ Multiset.mem_add.mpr (Or.inl hSN₁)
            exact (mem_configNeither.mp hSn).1
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R1_of_mod_ne_zero hchain hs (by omega) S huI hu
      · intro S hS
        have hSD : S ∈ D := by
          rcases Multiset.mem_add.mp hS with hSy | hSN₂
          · exact (mem_configOnlyRight.mp hSy).1
          · have hSn : S ∈ configNeither D x y := hN_sum ▸ Multiset.mem_add.mpr (Or.inr hSN₂)
            exact (mem_configNeither.mp hSn).1
        exact hlift_dom hSD fun u huI hu ↦
          dominates_internal_R2_of_mod_ne_one hchain hs (by omega) S huI hu

/-- Ear-extension lemma along a binary path: if `p : G.Walk x y` is a binary path with distinct
endpoints `x ≠ y` and `G.induce (internalSupport p)ᶜ` admits an `(x, y)`-nice
`(2r + 1, r)`-configuration, then `G` admits a `(2r + 1, r)`-configuration. -/
theorem admitsConfig_of_admitsXYNice_of_isBinaryPath {V : Type*} {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : IsBinaryPath G p) (hxy : x ≠ y) {r : ℕ}
    (hH : AdmitsXYNice (G.induce (internalSupport p)ᶜ)
      ⟨x, left_notMem_internalSupport p⟩ ⟨y, right_notMem_internalSupport p⟩ r) :
    AdmitsConfig G (2 * r + 1) r :=
  admitsConfig_of_admitsXYNice_of_isPath hp.isPath hxy hH

/-- Subgraph form of the ear-extension lemma: if `K : G.Subgraph` has vertex set
`(internalSupport p)ᶜ` for a path `p : G.Walk x y` and `K.coe` admits an `(x, y)`-nice
`(2r + 1, r)`-configuration, then `G` admits a `(2r + 1, r)`-configuration. -/
theorem admitsConfig_of_admitsXYNice_subgraph {V : Type*} {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) {K : G.Subgraph}
    (hverts : K.verts = (internalSupport p)ᶜ) {hx : x ∈ K.verts} {hy : y ∈ K.verts} {r : ℕ}
    (hK : AdmitsXYNice K.coe ⟨x, hx⟩ ⟨y, hy⟩ r) :
    AdmitsConfig G (2 * r + 1) r := by
  obtain ⟨D₀, hD₀⟩ := hK
  have hxy : x ≠ y := fun h ↦ hD₀.1 (Subtype.ext h)
  let U : Set V := (internalSupport p)ᶜ
  let ev : K.verts ≃ U :=
    { toFun := fun v ↦ ⟨v.1, by dsimp only [U]; rw [← hverts]; exact v.2⟩
      invFun := fun v ↦ ⟨v.1, by rw [hverts]; exact v.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let K' : SimpleGraph U := SimpleGraph.comap ev.symm K.coe
  let e : K.coe ≃g K' :=
    { toEquiv := ev
      map_rel_iff' := by
        intro u v
        change K.coe.Adj (ev.symm (ev u)) (ev.symm (ev v)) ↔ K.coe.Adj u v
        simp }
  have hle : K' ≤ G.induce U := fun a b hadj ↦ K.adj_sub hadj
  have hnice := isXYNice_map_of_iso e hD₀
  have hx_eq : e ⟨x, hx⟩ = ⟨x, left_notMem_internalSupport p⟩ := Subtype.ext rfl
  have hy_eq : e ⟨y, hy⟩ = ⟨y, right_notMem_internalSupport p⟩ := Subtype.ext rfl
  rw [hx_eq, hy_eq] at hnice
  exact admitsConfig_of_admitsXYNice_of_isPath hp hxy (AdmitsXYNice.of_spanning_le hle ⟨_, hnice⟩)

/-! ### 3. Upgrading `(2k + 1, k)`-Configurations to `(x, y)`-Nice Configurations -/

private lemma vertexCoverCount_map_insert_of_notMem {V : Type*} [DecidableEq V]
    {M : Multiset (Finset V)} {z : V} (hz : ∀ S ∈ M, z ∉ S) (v : V) :
    vertexCoverCount (M.map (insert z)) v =
      vertexCoverCount M v + if v = z then M.card else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M ih =>
    have hzS : z ∉ S := hz S (Multiset.mem_cons_self S M)
    have hzM : ∀ T ∈ M, z ∉ T := fun T hT ↦ hz T (Multiset.mem_cons_of_mem hT)
    rw [Multiset.map_cons, vertexCoverCount_cons, vertexCoverCount_cons, ih hzM]
    by_cases hvz : v = z
    · subst hvz; simp [hzS]; omega
    · by_cases hvS : v ∈ S <;> simp [hvz, hvS]

private lemma configBoth_add {V : Type*} (D₁ D₂ : Multiset (Finset V)) (x y : V) :
    configBoth (D₁ + D₂) x y = configBoth D₁ x y + configBoth D₂ x y := by
  classical simp [configBoth_def]

private lemma configBoth_nsmul {V : Type*} (n : ℕ) (D : Multiset (Finset V)) (x y : V) :
    configBoth (n • D) x y = n • configBoth D x y := by
  induction n with
  | zero => classical simp [configBoth_def]
  | succ n ih => rw [succ_nsmul, configBoth_add, ih, succ_nsmul]

private lemma exists_isXYNice_of_card_configBoth_lt {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) {r : ℕ} {D : Multiset (Finset V)}
    (hD : IsConfig G (2 * r + 1) r D)
    (hge : 1 ≤ (configBoth D x y).card) (hlt : (configBoth D x y).card < r) :
    ∃ D' : Multiset (Finset V), IsXYNice G x y r D' := by
  classical
  have hcov_x : (configOnlyLeft D x y).card + (configBoth D x y).card ≤ r :=
    (vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth D x y) ▸ hD.vertexCoverCount_le x
  have hcov_y : (configOnlyRight D x y).card + (configBoth D x y).card ≤ r :=
    (vertexCoverCount_right_eq_card_configOnlyRight_add_configBoth D x y) ▸ hD.vertexCoverCount_le y
  have hsum_all := (card_eq_sum_configParts D x y).symm.trans hD.card_eq
  let a : ℕ := r - (configOnlyLeft D x y).card - (configBoth D x y).card
  let b : ℕ := r - (configOnlyRight D x y).card - (configBoth D x y).card
  have hab_le : a + b ≤ (configNeither D x y).card := by omega
  obtain ⟨L, hL⟩ : ∃ L : List (Finset V), (L : Multiset (Finset V)) = configNeither D x y :=
    Quot.exists_rep (configNeither D x y)
  have hlen : L.length = (configNeither D x y).card := by rw [← hL]; simp
  let N₁ : Multiset (Finset V) := (L.take a : Multiset (Finset V))
  let N₂ : Multiset (Finset V) := ((L.drop a).take b : Multiset (Finset V))
  let N₃ : Multiset (Finset V) := ((L.drop a).drop b : Multiset (Finset V))
  have hN_sum : N₁ + N₂ + N₃ = configNeither D x y := by
    dsimp only [N₁, N₂, N₃]
    rw [← hL, Multiset.add_assoc, Multiset.coe_add, List.take_append_drop,
      Multiset.coe_add, List.take_append_drop]
  have hN₁_card : N₁.card = a := by simp [N₁, List.length_take_of_le (by omega : a ≤ L.length)]
  have hN₂_card : N₂.card = b := by
    simp [N₂, List.length_take_of_le (by simp; omega : b ≤ (L.drop a).length)]
  have hmem_N₁ : ∀ S ∈ N₁, S ∈ configNeither D x y := fun S hS ↦
    hN_sum ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hS)))
  have hmem_N₂ : ∀ S ∈ N₂, S ∈ configNeither D x y := fun S hS ↦
    hN_sum ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hS)))
  have hmem_N₃ : ∀ S ∈ N₃, S ∈ configNeither D x y := fun S hS ↦
    hN_sum ▸ Multiset.mem_add.mpr (Or.inr hS)
  let D' : Multiset (Finset V) :=
    configOnlyLeft D x y + N₁.map (insert x) + configOnlyRight D x y + N₂.map (insert y) +
      configBoth D x y + N₃
  have hpart_D : configOnlyLeft D x y + N₁ + configOnlyRight D x y + N₂ +
      configBoth D x y + N₃ = D := by
    conv_rhs =>
      rw [eq_configOnlyLeft_add_configOnlyRight_add_configBoth_add_configNeither D x y, ← hN_sum]
    ac_rfl
  have hvc_D' : ∀ v : V, vertexCoverCount D' v =
      vertexCoverCount D v + (if v = x then a else 0) + (if v = y then b else 0) := by
    intro v
    have h₁ := vertexCoverCount_map_insert_of_notMem
      (fun S hS ↦ (mem_configNeither.mp (hmem_N₁ S hS)).2.1) v
    have h₂ := vertexCoverCount_map_insert_of_notMem
      (fun S hS ↦ (mem_configNeither.mp (hmem_N₂ S hS)).2.2) v
    have hbase : vertexCoverCount (configOnlyLeft D x y) v + vertexCoverCount N₁ v +
        vertexCoverCount (configOnlyRight D x y) v + vertexCoverCount N₂ v +
        vertexCoverCount (configBoth D x y) v + vertexCoverCount N₃ v = vertexCoverCount D v := by
      simp only [← vertexCoverCount_add, hpart_D]
    dsimp [D']
    simp only [vertexCoverCount_add, h₁, h₂, hN₁_card, hN₂_card]
    omega
  have hvc_x : vertexCoverCount D' x = r := by
    rw [hvc_D' x, vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth D x y]
    simp only [↓reduceIte, hxy, add_zero]
    omega
  have hvc_y : vertexCoverCount D' y = r := by
    rw [hvc_D' y, vertexCoverCount_right_eq_card_configOnlyRight_add_configBoth D x y]
    simp only [hxy.symm, ↓reduceIte, add_zero]
    omega
  have hboth_eq : configBoth D' x y = configBoth D x y := by
    have hf_left : configBoth (configOnlyLeft D x y) x y = 0 := by
      rw [configBoth_def, Multiset.filter_eq_nil]
      exact fun S hS hboth ↦ (mem_configOnlyLeft.mp hS).2.2 hboth.2
    have hf_N₁ : configBoth (N₁.map (insert x)) x y = 0 := by
      rw [configBoth_def, Multiset.filter_eq_nil]
      rintro T hT ⟨-, hyT⟩
      obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT
      rcases Finset.mem_insert.mp hyT with rfl | hyS
      · exact hxy rfl
      · exact (mem_configNeither.mp (hmem_N₁ S hS)).2.2 hyS
    have hf_right : configBoth (configOnlyRight D x y) x y = 0 := by
      rw [configBoth_def, Multiset.filter_eq_nil]
      exact fun S hS hboth ↦ (mem_configOnlyRight.mp hS).2.1 hboth.1
    have hf_N₂ : configBoth (N₂.map (insert y)) x y = 0 := by
      rw [configBoth_def, Multiset.filter_eq_nil]
      rintro T hT ⟨hxT, -⟩
      obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT
      rcases Finset.mem_insert.mp hxT with rfl | hxS
      · exact hxy rfl
      · exact (mem_configNeither.mp (hmem_N₂ S hS)).2.1 hxS
    have hf_both : configBoth (configBoth D x y) x y = configBoth D x y := by
      rw [configBoth_def, Multiset.filter_eq_self]
      exact fun S hS ↦ (mem_configBoth.mp hS).2
    have hf_N₃ : configBoth N₃ x y = 0 := by
      rw [configBoth_def, Multiset.filter_eq_nil]
      exact fun S hS hboth ↦ (mem_configNeither.mp (hmem_N₃ S hS)).2.1 hboth.1
    dsimp [D']
    simp [configBoth_add, hf_left, hf_N₁, hf_right, hf_N₂, hf_both, hf_N₃]
  refine ⟨D', hxy, ⟨by omega, ?_, ?_, ?_⟩, hvc_x, hvc_y, ?_, ?_, ?_⟩
  · have hc : D'.card = (configOnlyLeft D x y + N₁ + configOnlyRight D x y + N₂ +
        configBoth D x y + N₃).card := by simp [D']
    rw [hc, hpart_D, hD.card_eq]
  · intro T hT
    dsimp [D'] at hT
    rcases Multiset.mem_add.mp hT with hT | hN₃
    · rcases Multiset.mem_add.mp hT with hT | hboth
      · rcases Multiset.mem_add.mp hT with hT | hN₂
        · rcases Multiset.mem_add.mp hT with hT | hright
          · rcases Multiset.mem_add.mp hT with hleft | hN₁
            · exact hD.isDominatingSet (mem_configOnlyLeft.mp hleft).1
            · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hN₁
              exact (hD.isDominatingSet (mem_configNeither.mp (hmem_N₁ S hS)).1).mono
                (by simp)
          · exact hD.isDominatingSet (mem_configOnlyRight.mp hright).1
        · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hN₂
          exact (hD.isDominatingSet (mem_configNeither.mp (hmem_N₂ S hS)).1).mono (by simp)
      · exact hD.isDominatingSet (mem_configBoth.mp hboth).1
    · exact hD.isDominatingSet (mem_configNeither.mp (hmem_N₃ T hN₃)).1
  · intro v
    by_cases hvx : v = x
    · exact hvx ▸ hvc_x.le
    · by_cases hvy : v = y
      · exact hvy ▸ hvc_y.le
      · rw [hvc_D' v]
        simp [hvx, hvy, hD.vertexCoverCount_le v]
  · intro h0
    have hsum := vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth D' x y
    rw [hvc_x, h0, Multiset.card_zero, zero_add, hboth_eq] at hsum
    omega
  · intro h0
    have hsum := vertexCoverCount_right_eq_card_configOnlyRight_add_configBoth D' x y
    rw [hvc_y, h0, Multiset.card_zero, zero_add, hboth_eq] at hsum
    omega
  · rw [hboth_eq]
    exact fun h0 ↦ by rw [h0, Multiset.card_zero] at hge; omega

/-- Upgrading a `(2k + 1, k)`-configuration to an `(x, y)`-nice `(2r + 1, r)`-configuration:
for any two distinct vertices `x ≠ y` in a finite graph `G` with a `(2k + 1, k)`-configuration,
there exists `r` with `1 ≤ r ≤ 2k + 1` such that `G` has an `(x, y)`-nice
`(2r + 1, r)`-configuration. -/
theorem exists_isXYNice_of_isConfig {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) {k : ℕ} {D : Multiset (Finset V)}
    (hD : IsConfig G (2 * k + 1) k D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * k + 1 ∧ ∃ D' : Multiset (Finset V), IsXYNice G x y r D' := by
  classical
  have : Nonempty V := ⟨x⟩
  have hk1 : 1 ≤ k := hD.one_le_of_nonempty
  have hboth_le : (configBoth D x y).card ≤ k := by
    have hle := hD.vertexCoverCount_le x
    rw [vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth D x y] at hle
    omega
  rcases Nat.eq_zero_or_pos (configBoth D x y).card with h0 | hpos
  · cases nonempty_fintype V
    let D₁ : Multiset (Finset V) := 2 • D + {Finset.univ}
    have hD₁ : IsConfig G (2 * (2 * k + 1) + 1) (2 * k + 1) D₁ :=
      hD.nsmul_two_add_singleton (by simp)
    have hboth₁ : (configBoth D₁ x y).card = 1 := by
      have huniv : configBoth ({Finset.univ} : Multiset (Finset V)) x y = {Finset.univ} := by
        rw [configBoth_def, Multiset.filter_singleton]
        simp
      simp [D₁, configBoth_add, configBoth_nsmul, h0, huniv]
    exact ⟨2 * k + 1, by omega, le_rfl,
      exists_isXYNice_of_card_configBoth_lt hxy hD₁ (by omega) (by omega)⟩
  · rcases lt_or_eq_of_le hboth_le with hlt | heq
    · exact ⟨k, hk1, by omega, exists_isXYNice_of_card_configBoth_lt hxy hD hpos hlt⟩
    · cases nonempty_fintype V
      have hdeg2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard := fun v ↦ by
        have hmul := hD.card_le_ncard_neighborSet_add_one_mul v
        by_contra! hlt2
        have hle1 : (G.neighborSet v).ncard + 1 ≤ 2 := by omega
        have hprod := Nat.mul_le_mul_right k hle1
        omega
      let S₀ : Finset V := (Finset.univ.erase x).erase y
      have hS₀_dom : G.IsDominatingSet (S₀ : Set V) := by
        rw [G.isDominatingSet_iff]
        intro u hu
        have hu' : u ∉ S₀ := by simpa using hu
        have huxy : u = y ∨ u = x := by
          simp only [S₀, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hu'
          exact hu'
        by_contra! hno
        rcases huxy with huy | hux
        · subst u
          have hsub : G.neighborSet y ⊆ {x} := fun w hw ↦ by
            have hwy : w ≠ y := (G.ne_of_adj hw).symm
            by_contra hwx
            have hwS₀ : w ∈ S₀ := Finset.mem_erase.mpr
              ⟨hwy, Finset.mem_erase.mpr ⟨Set.mem_singleton_iff.not.mp hwx, Finset.mem_univ w⟩⟩
            exact hno w (Finset.mem_coe.mpr hwS₀) hw
          have hnc : (G.neighborSet y).ncard ≤ ({x} : Set V).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton x)
          rw [Set.ncard_singleton] at hnc
          have h2 := hdeg2 y
          omega
        · subst u
          have hsub : G.neighborSet x ⊆ {y} := fun w hw ↦ by
            have hwx : w ≠ x := (G.ne_of_adj hw).symm
            by_contra hwy
            have hwS₀ : w ∈ S₀ := Finset.mem_erase.mpr
              ⟨Set.mem_singleton_iff.not.mp hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
            exact hno w (Finset.mem_coe.mpr hwS₀) hw
          have hnc : (G.neighborSet x).ncard ≤ ({y} : Set V).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton y)
          rw [Set.ncard_singleton] at hnc
          have h2 := hdeg2 x
          omega
      let D₁ : Multiset (Finset V) := 2 • D + {S₀}
      have hD₁ : IsConfig G (2 * (2 * k + 1) + 1) (2 * k + 1) D₁ :=
        hD.nsmul_two_add_singleton hS₀_dom
      have hboth₁ : (configBoth D₁ x y).card = 2 * k := by
        have hS₀_both : configBoth ({S₀} : Multiset (Finset V)) x y = 0 := by
          rw [configBoth_def, Multiset.filter_singleton]
          simp [S₀]
        simp [D₁, configBoth_add, configBoth_nsmul, heq, hS₀_both]
      exact ⟨2 * k + 1, by omega, le_rfl,
        exists_isXYNice_of_card_configBoth_lt hxy hD₁ (by omega) (by omega)⟩

/-- Existential form of `exists_isXYNice_of_isConfig`: if a finite graph `G` admits a
`(2k + 1, k)`-configuration and `x ≠ y`, then `G` admits an `(x, y)`-nice
`(2r + 1, r)`-configuration for some `1 ≤ r ≤ 2k + 1`. -/
theorem exists_admitsXYNice_of_admitsConfig {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) {k : ℕ} (hD : AdmitsConfig G (2 * k + 1) k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * k + 1 ∧ AdmitsXYNice G x y r :=
  let ⟨_, hD⟩ := hD; exists_isXYNice_of_isConfig hxy hD

end Papers.arxiv_2302_11668
