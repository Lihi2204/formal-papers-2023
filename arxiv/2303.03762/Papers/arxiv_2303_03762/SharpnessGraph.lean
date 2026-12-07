module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.Defs
public import Papers.arxiv_2303_03762.Thresholds

/-!
# Sharpness Graphs `G'_{k,n}` for the Blocking-Set Degree-Sum Theorem

Construction and structural analysis of the odd-order sharpness graphs `G'_{k,n}` demonstrating
that the degree-sum bound `σ₂(G) ≥ (n + 2k - 2) / 2` in the `k`-blocking-set characterization of
`[2, k]`-spanning trees cannot be weakened to `(n + 2k - 3) / 2`:

1. **Structural sharpness partitions (`IsSharpnessPartition`, `IsSharpnessGraph`)**: any finite
   graph partitioned into vertex-disjoint cliques `A₀ = {u, v₁, v₂}`, `A₁`, `A₂` with
   `|A₁| = |A₂| = (|V| - 3) / 2` together with subsets `W₁ ⊆ A₁`, `W₂ ⊆ A₂` of size `k - 1`
   joined by `{u, w}` (`w ∈ W₁`) and `{v₁, w}, {v₂, w}` (`w ∈ W₂`).
2. **Connectedness, `σ₂`, blocking-set freedom, and `[2, k]`-ST non-existence**: for `2 ≤ k`,
   `Odd (Fintype.card V)`, and `degSumOrderThreshold1 k ≤ Fintype.card V`, every such graph is
   connected, satisfies `σ₂(G) = (|V| + 2k - 3) / 2`, has no `k`-blocking set, and admits no
   `[2, k]`-spanning tree because cutsets `{u}` and `{v₁, v₂}` force the triangle `u v₁ v₂ u`.
3. **Canonical labeled witness (`sharpnessGraph`)**: explicit realization on `Fin n`, its four
   sharpness theorems, and concrete specialization at `k = 2, n = 1091` (`σ₂ = 546`, no HIST).

## Main declarations

- `Papers.arxiv_2303_03762.IsSharpnessPartition`,
  `Papers.arxiv_2303_03762.IsSharpnessGraph`,
  `Papers.arxiv_2303_03762.isSharpnessGraph_iff_of_iso`
- `Papers.arxiv_2303_03762.connected_of_isSharpnessGraph`,
  `Papers.arxiv_2303_03762.sigmaTwo_eq_of_isSharpnessGraph`,
  `Papers.arxiv_2303_03762.not_exists_isBlockingSet_of_isSharpnessGraph`,
  `Papers.arxiv_2303_03762.not_exists_isSpanningStemFreeTree_of_isSharpnessGraph`
- `Papers.arxiv_2303_03762.sharpnessGraph`,
  `Papers.arxiv_2303_03762.isSharpnessGraph_sharpnessGraph`,
  `Papers.arxiv_2303_03762.sharpnessGraph_connected`,
  `Papers.arxiv_2303_03762.sharpnessGraph_sigmaTwo`,
  `Papers.arxiv_2303_03762.not_exists_isBlockingSet_sharpnessGraph`,
  `Papers.arxiv_2303_03762.not_exists_isSpanningStemFreeTree_sharpnessGraph`,
  `Papers.arxiv_2303_03762.sharpnessGraph_two_1091`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202412.tex` and
`fig-Gkn.tex`):
- `\label{sec-pf-thm3}` and `\label{f-Gkn}` (lines 1050–1078): construction of `G'_{k,n}`
  (`IsSharpnessPartition`, `IsSharpnessGraph`, `sharpnessGraph`), connectedness and
  `σ₂(G'_{k,n}) = (n + 2k - 3) / 2` (`sharpnessGraph_connected`, `sharpnessGraph_sigmaTwo`),
  absence of `k`-blocking sets (`not_exists_isBlockingSet_sharpnessGraph`), and the sharpness
  proposition proving no `[2, k]`-ST exists (`not_exists_isSpanningStemFreeTree_sharpnessGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Structural Sharpness Partitions and General Properties -/

section StructuralSharpness

variable {V W : Type*}

private lemma exists_mem_of_walk_of_neighborSet_subset {G : SimpleGraph V} {S B : Set V}
    (hSB : ∀ x ∈ S, G.neighborSet x ⊆ S ∪ B) :
    ∀ {x y : V} (p : G.Walk x y), x ∈ S → y ∉ S → ∃ z ∈ p.support, z ∈ B
  | _, _, .nil, hx, hy => absurd hx hy
  | x, _, .cons (v := w) hadj q, hx, hy => by
    rcases hSB x hx hadj with hwS | hwB
    · obtain ⟨z, hz, hzB⟩ := exists_mem_of_walk_of_neighborSet_subset hSB q hwS hy
      exact ⟨z, List.mem_cons_of_mem x hz, hzB⟩
    · exact ⟨w, List.mem_cons_of_mem x q.start_mem_support, hwB⟩

/-- A finite graph `G` admits a `k`-sharpness partition `(u, v₁, v₂, A₁, A₂, W₁, W₂)` if `V` is
partitioned into a `3`-vertex set `{u, v₁, v₂}` and two disjoint sets `A₁, A₂` each of size
`(|V| - 3) / 2`, with subsets `W₁ ⊆ A₁` and `W₂ ⊆ A₂` of size `k - 1`, such that the edges of `G`
consist of the cliques `{u, v₁, v₂}`, `A₁`, `A₂`, the edges `{u, w}` for `w ∈ W₁`, and the edges
`{v₁, w}, {v₂, w}` for `w ∈ W₂`. -/
def IsSharpnessPartition [Fintype V] (k : ℕ) (G : SimpleGraph V) (u v₁ v₂ : V)
    (A₁ A₂ W₁ W₂ : Set V) : Prop :=
  (u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧
      Disjoint ({u, v₁, v₂} : Set V) A₁ ∧ Disjoint ({u, v₁, v₂} : Set V) A₂ ∧ Disjoint A₁ A₂ ∧
      ({u, v₁, v₂} : Set V) ∪ A₁ ∪ A₂ = Set.univ) ∧
    (A₁.ncard = (Fintype.card V - 3) / 2 ∧ A₂.ncard = (Fintype.card V - 3) / 2 ∧
      W₁ ⊆ A₁ ∧ W₂ ⊆ A₂ ∧ W₁.ncard = k - 1 ∧ W₂.ncard = k - 1) ∧
    ∀ x y : V, G.Adj x y ↔ x ≠ y ∧
      ((x ∈ ({u, v₁, v₂} : Set V) ∧ y ∈ ({u, v₁, v₂} : Set V)) ∨
        (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) ∨
        (x = u ∧ y ∈ W₁) ∨ (y = u ∧ x ∈ W₁) ∨
        ((x = v₁ ∨ x = v₂) ∧ y ∈ W₂) ∨ ((y = v₁ ∨ y = v₂) ∧ x ∈ W₂))

theorem isSharpnessPartition_def [Fintype V] (k : ℕ) (G : SimpleGraph V) (u v₁ v₂ : V)
    (A₁ A₂ W₁ W₂ : Set V) :
    IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂ =
      ((u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧
          Disjoint ({u, v₁, v₂} : Set V) A₁ ∧ Disjoint ({u, v₁, v₂} : Set V) A₂ ∧ Disjoint A₁ A₂ ∧
          ({u, v₁, v₂} : Set V) ∪ A₁ ∪ A₂ = Set.univ) ∧
        (A₁.ncard = (Fintype.card V - 3) / 2 ∧ A₂.ncard = (Fintype.card V - 3) / 2 ∧
          W₁ ⊆ A₁ ∧ W₂ ⊆ A₂ ∧ W₁.ncard = k - 1 ∧ W₂.ncard = k - 1) ∧
        ∀ x y : V, G.Adj x y ↔ x ≠ y ∧
          ((x ∈ ({u, v₁, v₂} : Set V) ∧ y ∈ ({u, v₁, v₂} : Set V)) ∨
            (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) ∨
            (x = u ∧ y ∈ W₁) ∨ (y = u ∧ x ∈ W₁) ∨
            ((x = v₁ ∨ x = v₂) ∧ y ∈ W₂) ∨ ((y = v₁ ∨ y = v₂) ∧ x ∈ W₂))) := by rfl

@[simp, grind =]
theorem isSharpnessPartition_iff [Fintype V] {k : ℕ} {G : SimpleGraph V} {u v₁ v₂ : V}
    {A₁ A₂ W₁ W₂ : Set V} :
    IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂ ↔
      (u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧
          Disjoint ({u, v₁, v₂} : Set V) A₁ ∧ Disjoint ({u, v₁, v₂} : Set V) A₂ ∧ Disjoint A₁ A₂ ∧
          ({u, v₁, v₂} : Set V) ∪ A₁ ∪ A₂ = Set.univ) ∧
        (A₁.ncard = (Fintype.card V - 3) / 2 ∧ A₂.ncard = (Fintype.card V - 3) / 2 ∧
          W₁ ⊆ A₁ ∧ W₂ ⊆ A₂ ∧ W₁.ncard = k - 1 ∧ W₂.ncard = k - 1) ∧
        ∀ x y : V, G.Adj x y ↔ x ≠ y ∧
          ((x ∈ ({u, v₁, v₂} : Set V) ∧ y ∈ ({u, v₁, v₂} : Set V)) ∨
            (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) ∨
            (x = u ∧ y ∈ W₁) ∨ (y = u ∧ x ∈ W₁) ∨
            ((x = v₁ ∨ x = v₂) ∧ y ∈ W₂) ∨ ((y = v₁ ∨ y = v₂) ∧ x ∈ W₂)) := Iff.rfl

/-- A finite graph `G` is a `k`-sharpness graph (representing any realization of `G'_{k,n}`) if it
admits a `k`-sharpness partition. -/
def IsSharpnessGraph [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (u v₁ v₂ : V) (A₁ A₂ W₁ W₂ : Set V), IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂

theorem isSharpnessGraph_def [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    IsSharpnessGraph k G =
      ∃ (u v₁ v₂ : V) (A₁ A₂ W₁ W₂ : Set V), IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂ := by
  rfl

@[simp, grind =]
theorem isSharpnessGraph_iff [Fintype V] {k : ℕ} {G : SimpleGraph V} :
    IsSharpnessGraph k G ↔
      ∃ (u v₁ v₂ : V) (A₁ A₂ W₁ W₂ : Set V), IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂ :=
  Iff.rfl

private lemma isSharpnessGraph_of_iso [Fintype V] [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsSharpnessGraph k G) :
    IsSharpnessGraph k H := by
  obtain ⟨u, v₁, v₂, A₁, A₂, W₁, W₂, hp⟩ := isSharpnessGraph_iff.mp hG
  obtain ⟨⟨hu1, hu2, hv12, hd01, hd02, hd12, huniv⟩,
    ⟨hcA1, hcA2, hW1, hW2, hcW1, hcW2⟩, hadj⟩ := isSharpnessPartition_iff.mp hp
  have hinj := e.injective
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.symm.toEquiv
  have himg0 : e '' ({u, v₁, v₂} : Set V) = {e u, e v₁, e v₂} := by simp [Set.image_insert_eq]
  refine isSharpnessGraph_iff.mpr ⟨e u, e v₁, e v₂, e '' A₁, e '' A₂, e '' W₁, e '' W₂,
    isSharpnessPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine ⟨hinj.ne hu1, hinj.ne hu2, hinj.ne hv12,
      himg0 ▸ (Set.disjoint_image_iff hinj).mpr hd01,
      himg0 ▸ (Set.disjoint_image_iff hinj).mpr hd02,
      (Set.disjoint_image_iff hinj).mpr hd12, ?_⟩
    rw [← himg0, ← Set.image_union, ← Set.image_union, huniv,
      Set.image_univ_of_surjective e.surjective]
  · rw [hcard]
    exact ⟨by rw [Set.ncard_image_of_injective _ hinj, hcA1],
      by rw [Set.ncard_image_of_injective _ hinj, hcA2],
      Set.image_mono hW1, Set.image_mono hW2,
      by rw [Set.ncard_image_of_injective _ hinj, hcW1],
      by rw [Set.ncard_image_of_injective _ hinj, hcW2]⟩
  · intro x y
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [e.map_adj_iff, hadj x' y', ← himg0]
    simp only [hinj.ne_iff, hinj.mem_set_image, hinj.eq_iff]

/-- Graph isomorphisms preserve and reflect `IsSharpnessGraph`. -/
theorem isSharpnessGraph_iff_of_iso [Fintype V] [Fintype W] {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSharpnessGraph k G ↔ IsSharpnessGraph k H :=
  ⟨isSharpnessGraph_of_iso e, isSharpnessGraph_of_iso e.symm⟩

section PartitionLemmas

variable [Fintype V] {k : ℕ} {G : SimpleGraph V} {u v₁ v₂ : V} {A₁ A₂ W₁ W₂ : Set V}

private lemma isSharpnessPartition_swap
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    IsSharpnessPartition k G u v₂ v₁ A₁ A₂ W₁ W₂ := by
  obtain ⟨⟨hu1, hu2, hv12, hd01, hd02, hd12, huniv⟩, hcards, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  have hset : ({u, v₂, v₁} : Set V) = {u, v₁, v₂} := by ext; simp [or_comm]
  refine isSharpnessPartition_iff.mpr ⟨⟨hu2, hu1, hv12.symm, hset ▸ hd01, hset ▸ hd02, hd12,
    hset ▸ huniv⟩, hcards, fun x y ↦ ?_⟩
  rw [hadj x y, hset]
  simp only [or_comm (a := x = v₂) (b := x = v₁), or_comm (a := y = v₂) (b := y = v₁)]

private lemma neighborSet_u_of_isSharpnessPartition
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    G.neighborSet u = {v₁, v₂} ∪ W₁ := by
  obtain ⟨⟨hu1, hu2, _, hd01, hd02, _, _⟩, ⟨_, _, hW1, hW2, _, _⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  have huA1 : u ∉ A₁ := fun h ↦ hd01.le_bot ⟨by simp, h⟩
  have huA2 : u ∉ A₂ := fun h ↦ hd02.le_bot ⟨by simp, h⟩
  ext y
  simp only [mem_neighborSet, hadj u y, Set.mem_union]
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, hy0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hyW1⟩ | ⟨hyu, _⟩ | ⟨huv, _⟩ | ⟨_, huW2⟩
    · rcases hy0 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
    · exact absurd h1 huA1
    · exact absurd h2 huA2
    · exact Or.inr hyW1
    · exact absurd hyu.symm hne
    · exact absurd huv (by rintro (rfl | rfl); exacts [hu1 rfl, hu2 rfl])
    · exact absurd (hW2 huW2) huA2
  · rcases h with (rfl | rfl) | hyW1
    · exact ⟨hu1, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨hu2, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨fun h ↦ huA1 (h ▸ hW1 hyW1), Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, hyW1⟩)))⟩

private lemma ncard_neighborSet_u_of_isSharpnessPartition (hk : 1 ≤ k)
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    (G.neighborSet u).ncard = k + 1 := by
  obtain ⟨⟨_, _, hv12, hd01, _, _, _⟩, ⟨_, _, hW1, _, hcW1, _⟩, _⟩ :=
    isSharpnessPartition_iff.mp hp
  have hdisj : Disjoint ({v₁, v₂} : Set V) W₁ :=
    Set.disjoint_left.mpr fun x hx hxW1 ↦ hd01.le_bot ⟨Or.inr hx, hW1 hxW1⟩
  rw [neighborSet_u_of_isSharpnessPartition hp, Set.ncard_union_eq hdisj, Set.ncard_pair hv12,
    hcW1]
  omega

private lemma neighborSet_v₁_of_isSharpnessPartition
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    G.neighborSet v₁ = {u, v₂} ∪ W₂ := by
  obtain ⟨⟨hu1, _, hv12, hd01, hd02, _, _⟩, ⟨_, _, hW1, hW2, _, _⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  have hvA1 : v₁ ∉ A₁ := fun h ↦ hd01.le_bot ⟨by simp, h⟩
  have hvA2 : v₁ ∉ A₂ := fun h ↦ hd02.le_bot ⟨by simp, h⟩
  ext y
  simp only [mem_neighborSet, hadj v₁ y, Set.mem_union]
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, hy0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨hvu, _⟩ | ⟨_, hvW1⟩ | ⟨_, hyW2⟩ | ⟨_, hvW2⟩
    · rcases hy0 with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact absurd rfl hne
      · exact Or.inl (by simp)
    · exact absurd h1 hvA1
    · exact absurd h2 hvA2
    · exact absurd hvu.symm hu1
    · exact absurd (hW1 hvW1) hvA1
    · exact Or.inr hyW2
    · exact absurd (hW2 hvW2) hvA2
  · rcases h with (rfl | rfl) | hyW2
    · exact ⟨hu1.symm, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨hv12, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨fun h ↦ hvA2 (h ▸ hW2 hyW2),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl trivial, hyW2⟩)))))⟩

private lemma ncard_neighborSet_v₁_of_isSharpnessPartition (hk : 1 ≤ k)
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    (G.neighborSet v₁).ncard = k + 1 := by
  obtain ⟨⟨_, hu2, _, _, hd02, _, _⟩, ⟨_, _, _, hW2, _, hcW2⟩, _⟩ :=
    isSharpnessPartition_iff.mp hp
  have hdisj : Disjoint ({u, v₂} : Set V) W₂ :=
    Set.disjoint_left.mpr fun x hx hxW2 ↦ hd02.le_bot
      ⟨by rcases hx with rfl | rfl <;> simp, hW2 hxW2⟩
  rw [neighborSet_v₁_of_isSharpnessPartition hp, Set.ncard_union_eq hdisj, Set.ncard_pair hu2,
    hcW2]
  omega

private lemma neighborSet_v₂_of_isSharpnessPartition
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    G.neighborSet v₂ = {u, v₁} ∪ W₂ :=
  neighborSet_v₁_of_isSharpnessPartition (isSharpnessPartition_swap hp)

private lemma ncard_neighborSet_v₂_of_isSharpnessPartition (hk : 1 ≤ k)
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) :
    (G.neighborSet v₂).ncard = k + 1 :=
  ncard_neighborSet_v₁_of_isSharpnessPartition hk (isSharpnessPartition_swap hp)

private lemma neighborSet_subset_of_mem_A₁
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) {x : V} (hx : x ∈ A₁) :
    G.neighborSet x ⊆ A₁ ∪ {u} := by
  obtain ⟨⟨_, _, _, hd01, _, hd12, _⟩, ⟨_, _, _, hW2, _, _⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  have hx0 : x ∉ ({u, v₁, v₂} : Set V) := fun h ↦ hd01.le_bot ⟨h, hx⟩
  have hx2 : x ∉ A₂ := fun h ↦ hd12.le_bot ⟨hx, h⟩
  intro y hy
  rw [mem_neighborSet, hadj x y] at hy
  rcases hy.2 with ⟨h0, _⟩ | ⟨_, hy1⟩ | ⟨h2, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hv, _⟩ | ⟨_, hxW2⟩
  · exact absurd h0 hx0
  · exact Or.inl hy1
  · exact absurd h2 hx2
  · exact absurd (by simp) hx0
  · exact Or.inr rfl
  · exact absurd (Or.inr hv) hx0
  · exact absurd (hW2 hxW2) hx2

private lemma sdiff_subset_neighborSet_of_mem_A₁
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) {x : V} (hx : x ∈ A₁) :
    A₁ \ {x} ⊆ G.neighborSet x := by
  obtain ⟨_, _, hadj⟩ := isSharpnessPartition_iff.mp hp
  rintro y ⟨hy, hne⟩
  rw [mem_neighborSet, hadj x y]
  exact ⟨Ne.symm hne, Or.inr (Or.inl ⟨hx, hy⟩)⟩

private lemma neighborSet_subset_of_mem_A₂
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) {x : V} (hx : x ∈ A₂) :
    G.neighborSet x ⊆ A₂ ∪ {v₁, v₂} := by
  obtain ⟨⟨_, _, _, _, hd02, hd12, _⟩, ⟨_, _, hW1, _, _, _⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  have hx0 : x ∉ ({u, v₁, v₂} : Set V) := fun h ↦ hd02.le_bot ⟨h, hx⟩
  have hx1 : x ∉ A₁ := fun h ↦ hd12.le_bot ⟨h, hx⟩
  intro y hy
  rw [mem_neighborSet, hadj x y] at hy
  rcases hy.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hy2⟩ | ⟨rfl, _⟩ | ⟨_, hxW1⟩ | ⟨hv, _⟩ | ⟨hyv, _⟩
  · exact absurd h0 hx0
  · exact absurd h1 hx1
  · exact Or.inl hy2
  · exact absurd (by simp) hx0
  · exact absurd (hW1 hxW1) hx1
  · exact absurd (Or.inr hv) hx0
  · exact Or.inr hyv

private lemma neighborSet_of_mem_A₂_sdiff_W₂
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) {x : V} (hx : x ∈ A₂ \ W₂) :
    G.neighborSet x = A₂ \ {x} := by
  obtain ⟨⟨_, _, _, _, hd02, hd12, _⟩, ⟨_, _, hW1, _, _, _⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  have hx0 : x ∉ ({u, v₁, v₂} : Set V) := fun h ↦ hd02.le_bot ⟨h, hx.1⟩
  have hx1 : x ∉ A₁ := fun h ↦ hd12.le_bot ⟨h, hx.1⟩
  ext y
  simp only [mem_neighborSet, hadj x y, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨?_, hne.symm⟩,
    fun ⟨hy2, hne⟩ ↦ ⟨Ne.symm hne, Or.inr (Or.inr (Or.inl ⟨hx.1, hy2⟩))⟩⟩
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hy2⟩ | ⟨rfl, _⟩ | ⟨_, hxW1⟩ | ⟨hv, _⟩ | ⟨_, hxW2⟩
  · exact absurd h0 hx0
  · exact absurd h1 hx1
  · exact hy2
  · exact absurd (by simp) hx0
  · exact absurd (hW1 hxW1) hx1
  · exact absurd (Or.inr hv) hx0
  · exact absurd hxW2 hx.2

private lemma sdiff_subset_neighborSet_of_mem_A₂
    (hp : IsSharpnessPartition k G u v₁ v₂ A₁ A₂ W₁ W₂) {x : V} (hx : x ∈ A₂) :
    A₂ \ {x} ⊆ G.neighborSet x := by
  obtain ⟨_, _, hadj⟩ := isSharpnessPartition_iff.mp hp
  rintro y ⟨hy, hne⟩
  rw [mem_neighborSet, hadj x y]
  exact ⟨Ne.symm hne, Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))⟩

end PartitionLemmas

/-- Every `k`-sharpness graph with `2 ≤ k` is connected. -/
theorem connected_of_isSharpnessGraph [Fintype V] {k : ℕ} {G : SimpleGraph V} (hk : 2 ≤ k)
    (hG : IsSharpnessGraph k G) : G.Connected := by
  classical
  obtain ⟨u, v₁, v₂, A₁, A₂, W₁, W₂, hp⟩ := isSharpnessGraph_iff.mp hG
  obtain ⟨⟨hu1, hu2, _, hd01, hd02, _, huniv⟩, ⟨_, _, hW1, hW2, hcW1, hcW2⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  obtain ⟨w₁, hw₁⟩ : W₁.Nonempty := (Set.ncard_pos).mp (by omega)
  obtain ⟨w₂, hw₂⟩ : W₂.Nonempty := (Set.ncard_pos).mp (by omega)
  have : Nonempty V := ⟨u⟩
  have huv₁ : G.Adj u v₁ :=
    (hadj u v₁).mpr ⟨hu1, Or.inl ⟨by simp, by simp⟩⟩
  have huv₂ : G.Adj u v₂ :=
    (hadj u v₂).mpr ⟨hu2, Or.inl ⟨by simp, by simp⟩⟩
  have huw₁ : G.Adj u w₁ := (hadj u w₁).mpr ⟨fun h ↦ hd01.le_bot ⟨by simp, h ▸ hW1 hw₁⟩,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw₁⟩)))⟩
  have hv₁w₂ : G.Adj v₁ w₂ := (hadj v₁ w₂).mpr ⟨fun h ↦ hd02.le_bot ⟨by simp, h ▸ hW2 hw₂⟩,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hw₂⟩)))))⟩
  have hreach : ∀ x : V, G.Reachable u x := fun x ↦ by
    rcases (huniv ▸ Set.mem_univ x : x ∈ ({u, v₁, v₂} : Set V) ∪ A₁ ∪ A₂) with
      ((hx0 | hx1) | hx2)
    · rcases hx0 with rfl | rfl | rfl
      · exact Reachable.rfl
      · exact huv₁.reachable
      · exact huv₂.reachable
    · by_cases hxw : x = w₁
      · exact hxw ▸ huw₁.reachable
      · exact huw₁.reachable.trans
          ((hadj w₁ x).mpr ⟨Ne.symm hxw, Or.inr (Or.inl ⟨hW1 hw₁, hx1⟩)⟩).reachable
    · by_cases hxw : x = w₂
      · exact hxw ▸ huv₁.reachable.trans hv₁w₂.reachable
      · exact (huv₁.reachable.trans hv₁w₂.reachable).trans
          ((hadj w₂ x).mpr ⟨Ne.symm hxw, Or.inr (Or.inr (Or.inl ⟨hW2 hw₂, hx2⟩))⟩).reachable
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma add_two_le_half_sub_three_of_degSumOrderThreshold1_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ n) : k + 2 ≤ (n - 3) / 2 := by
  have h := five_mul_sq_add_lt_div_four_of_degSumOrderThreshold1_le hk hn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hcast : (2 * (k : ℝ) + 7) ≤ (n : ℝ) := by linarith [sq_nonneg (k : ℝ)]
  have hn7 : 2 * k + 7 ≤ n := by exact_mod_cast hcast
  omega

/-- For `2 ≤ k`, `Odd (Fintype.card V)`, and `degSumOrderThreshold1 k ≤ Fintype.card V`, every
`k`-sharpness graph `G` satisfies `σ₂(G) = (Fintype.card V + 2k - 3) / 2`. -/
theorem sigmaTwo_eq_of_isSharpnessGraph [Fintype V] {k : ℕ} {G : SimpleGraph V} (hk : 2 ≤ k)
    (hodd : Odd (Fintype.card V)) (hn : degSumOrderThreshold1 k ≤ Fintype.card V)
    (hG : IsSharpnessGraph k G) :
    G.sigmaTwo = ((((Fintype.card V : ℝ) + 2 * (k : ℝ) - 3) / 2 : ℝ) : WithTop ℝ) := by
  obtain ⟨u, v₁, v₂, A₁, A₂, W₁, W₂, hp⟩ := isSharpnessGraph_iff.mp hG
  obtain ⟨⟨_, _, _, _, hd02, hd12, huniv⟩, ⟨hcA1, hcA2, hW1, hW2, _, hcW2⟩, hadj⟩ :=
    isSharpnessPartition_iff.mp hp
  let n := Fintype.card V
  let m := (n - 3) / 2
  have hm_ge : k + 2 ≤ m := add_two_le_half_sub_three_of_degSumOrderThreshold1_le hk hn
  have hn_eq : 3 + 2 * m = n := by obtain ⟨r, hr⟩ := hodd; omega
  have hdeg0 : ∀ z ∈ ({u, v₁, v₂} : Set V), (G.neighborSet z).ncard = k + 1 := by
    rintro z (rfl | rfl | rfl)
    · exact ncard_neighborSet_u_of_isSharpnessPartition (by omega) hp
    · exact ncard_neighborSet_v₁_of_isSharpnessPartition (by omega) hp
    · exact ncard_neighborSet_v₂_of_isSharpnessPartition (by omega) hp
  have hdeg12 : ∀ z ∈ A₁ ∪ A₂, m - 1 ≤ (G.neighborSet z).ncard := by
    rintro z (hz1 | hz2)
    · have hsub := sdiff_subset_neighborSet_of_mem_A₁ hp hz1
      have hc : (A₁ \ {z}).ncard = m - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem hz1, hcA1]
      exact hc ▸ Set.ncard_le_ncard hsub
    · have hsub := sdiff_subset_neighborSet_of_mem_A₂ hp hz2
      have hc : (A₂ \ {z}).ncard = m - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem hz2, hcA2]
      exact hc ▸ Set.ncard_le_ncard hsub
  have hcast : ((k + m : ℕ) : ℝ) = ((n : ℝ) + 2 * (k : ℝ) - 3) / 2 := by
    have hn_cast : (3 : ℝ) + 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
    push_cast; linarith
  rw [sigmaTwo_eq_coe_iff_ncard]
  refine ⟨?_, fun x y hne hnadj ↦ ?_⟩
  · have hdiff_pos : 0 < (A₂ \ W₂).ncard := by
      rw [Set.ncard_sdiff hW2, hcA2, hcW2]; omega
    obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos).mp hdiff_pos
    have huy₀ : u ≠ y₀ := fun h ↦ hd02.le_bot ⟨by simp, h ▸ hy₀.1⟩
    have hnadj₀ : ¬ G.Adj u y₀ := fun ha ↦ by
      have hmem : y₀ ∈ G.neighborSet u := ha
      rw [neighborSet_u_of_isSharpnessPartition hp] at hmem
      rcases hmem with (rfl | rfl) | hyW1
      · exact hd02.le_bot ⟨by simp, hy₀.1⟩
      · exact hd02.le_bot ⟨by simp, hy₀.1⟩
      · exact hd12.le_bot ⟨hW1 hyW1, hy₀.1⟩
    refine ⟨u, y₀, huy₀, hnadj₀, ?_⟩
    have hcy₀ : (G.neighborSet y₀).ncard = m - 1 := by
      rw [neighborSet_of_mem_A₂_sdiff_W₂ hp hy₀, Set.ncard_sdiff_singleton_of_mem hy₀.1, hcA2]
    have hsum : (G.neighborSet u).ncard + (G.neighborSet y₀).ncard = k + m := by
      rw [ncard_neighborSet_u_of_isSharpnessPartition (by omega) hp, hcy₀]; omega
    rw [← Nat.cast_add, hsum, hcast]
  · have hmem12 : ∀ z : V, z ∉ ({u, v₁, v₂} : Set V) → z ∈ A₁ ∪ A₂ := fun z hz0 ↦ by
      rcases (huniv ▸ Set.mem_univ z : z ∈ ({u, v₁, v₂} : Set V) ∪ A₁ ∪ A₂) with (h0 | h1) | h2
      · exact absurd h0 hz0
      · exact Or.inl h1
      · exact Or.inr h2
    have hsum : k + m ≤ (G.neighborSet x).ncard + (G.neighborSet y).ncard := by
      by_cases hx0 : x ∈ ({u, v₁, v₂} : Set V)
      · have hy0 : y ∉ ({u, v₁, v₂} : Set V) := fun hy ↦
          hnadj ((hadj x y).mpr ⟨hne, Or.inl ⟨hx0, hy⟩⟩)
        have := hdeg0 x hx0; have := hdeg12 y (hmem12 y hy0); omega
      · by_cases hy0 : y ∈ ({u, v₁, v₂} : Set V)
        · have := hdeg12 x (hmem12 x hx0); have := hdeg0 y hy0; omega
        · have := hdeg12 x (hmem12 x hx0); have := hdeg12 y (hmem12 y hy0); omega
    rw [← hcast, ← Nat.cast_add]
    exact Nat.cast_le.mpr hsum

/-- For `2 ≤ k` and `degSumOrderThreshold1 k ≤ Fintype.card V`, no `k`-sharpness graph has a
`k`-blocking set. -/
theorem not_exists_isBlockingSet_of_isSharpnessGraph [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (hk : 2 ≤ k) (hn : degSumOrderThreshold1 k ≤ Fintype.card V)
    (hG : IsSharpnessGraph k G) : ¬ ∃ U, IsBlockingSet k G U := by
  rintro ⟨U, hU⟩
  rw [isBlockingSet_iff] at hU
  obtain ⟨z, hzU⟩ := hU.1.nonempty_of_connected (connected_of_isSharpnessGraph hk hG)
  obtain ⟨u, v₁, v₂, A₁, A₂, W₁, W₂, hp⟩ := isSharpnessGraph_iff.mp hG
  obtain ⟨⟨_, _, _, _, _, _, huniv⟩, ⟨hcA1, hcA2, _, _, _, _⟩, _⟩ :=
    isSharpnessPartition_iff.mp hp
  have hm_ge : k + 2 ≤ (Fintype.card V - 3) / 2 :=
    add_two_le_half_sub_three_of_degSumOrderThreshold1_le hk hn
  have hge : k + 1 ≤ (G.neighborSet z).ncard := by
    rcases (huniv ▸ Set.mem_univ z : z ∈ ({u, v₁, v₂} : Set V) ∪ A₁ ∪ A₂) with
      ((hz0 | hz1) | hz2)
    · rcases hz0 with rfl | rfl | rfl
      · rw [ncard_neighborSet_u_of_isSharpnessPartition (by omega) hp]
      · rw [ncard_neighborSet_v₁_of_isSharpnessPartition (by omega) hp]
      · rw [ncard_neighborSet_v₂_of_isSharpnessPartition (by omega) hp]
    · have hle := Set.ncard_le_ncard (sdiff_subset_neighborSet_of_mem_A₁ hp hz1)
      rw [Set.ncard_sdiff_singleton_of_mem hz1, hcA1] at hle; omega
    · have hle := Set.ncard_le_ncard (sdiff_subset_neighborSet_of_mem_A₂ hp hz2)
      rw [Set.ncard_sdiff_singleton_of_mem hz2, hcA2] at hle; omega
  have hle_k := (hU.2 z hzU).2
  omega

/-- No `k`-sharpness graph with `2 ≤ k` admits a `[2, k]`-spanning tree: `{u}` is a cutset forcing
`d_T(u) = k + 1` (hence edges `u v₁` and `u v₂` in `T`), while `{v₁, v₂}` is a cutset forcing
`d_T(v_i) = k + 1` for some `i ∈ {1, 2}` (hence edge `v₁ v₂` in `T`), creating the 3-cycle
`u v₁ v₂ u` in `T`. -/
theorem not_exists_isSpanningStemFreeTree_of_isSharpnessGraph [Fintype V] {k : ℕ}
    {G : SimpleGraph V} (hk : 2 ≤ k) (hG : IsSharpnessGraph k G) :
    ¬ ∃ T, G.IsSpanningStemFreeTree k T := by
  rintro ⟨T, hT⟩
  obtain ⟨hle, htree, _⟩ := (isSpanningStemFreeTree_iff.mp hT).imp_right isStemFreeTree_iff.mp
  obtain ⟨u, v₁, v₂, A₁, A₂, W₁, W₂, hp⟩ := isSharpnessGraph_iff.mp hG
  obtain ⟨⟨hu1, hu2, hv12, hd01, hd02, _, _⟩, ⟨_, _, hW1, hW2, hcW1, hcW2⟩, _⟩ :=
    isSharpnessPartition_iff.mp hp
  obtain ⟨w₁, hw₁⟩ : W₁.Nonempty := (Set.ncard_pos).mp (by omega)
  obtain ⟨w₂, hw₂⟩ : W₂.Nonempty := (Set.ncard_pos).mp (by omega)
  have hcut_u : IsCutset G {u} := by
    refine isCutset_iff.mpr ⟨w₁, v₁, isVertexSep_iff.mpr ⟨?_, ?_, fun p ↦ ?_⟩⟩
    · intro h; exact hd01.le_bot ⟨by simp [Set.mem_singleton_iff.mp h], hW1 hw₁⟩
    · simpa [Set.mem_singleton_iff] using hu1.symm
    · exact exists_mem_of_walk_of_neighborSet_subset
        (fun x hx ↦ neighborSet_subset_of_mem_A₁ hp hx) p (hW1 hw₁)
        (fun hv1A1 ↦ hd01.le_bot ⟨by simp, hv1A1⟩)
  obtain ⟨z₁, hz₁, hge_u⟩ := exists_mem_cutset_ncard_ge_of_isSpanningStemFreeTree hT hcut_u
  rw [Set.mem_singleton_iff.mp hz₁] at hge_u
  have heq_u : T.neighborSet u = G.neighborSet u :=
    Set.eq_of_subset_of_ncard_le (neighborSet_mono hle u)
      (by rw [ncard_neighborSet_u_of_isSharpnessPartition (by omega) hp]; exact hge_u)
  have hadj_uv₁ : T.Adj u v₁ := by
    have : v₁ ∈ G.neighborSet u := by rw [neighborSet_u_of_isSharpnessPartition hp]; simp
    rwa [← heq_u, mem_neighborSet] at this
  have hadj_uv₂ : T.Adj u v₂ := by
    have : v₂ ∈ G.neighborSet u := by rw [neighborSet_u_of_isSharpnessPartition hp]; simp
    rwa [← heq_u, mem_neighborSet] at this
  have hcut_v : IsCutset G {v₁, v₂} := by
    refine isCutset_iff.mpr ⟨w₂, u, isVertexSep_iff.mpr ⟨?_, ?_, fun p ↦ ?_⟩⟩
    · rintro (rfl | rfl) <;> exact hd02.le_bot ⟨by simp, hW2 hw₂⟩
    · rintro (rfl | rfl); exacts [hu1 rfl, hu2 rfl]
    · exact exists_mem_of_walk_of_neighborSet_subset
        (fun x hx ↦ neighborSet_subset_of_mem_A₂ hp hx) p (hW2 hw₂)
        (fun huA2 ↦ hd02.le_bot ⟨by simp, huA2⟩)
  obtain ⟨z₂, hz₂, hge_v⟩ := exists_mem_cutset_ncard_ge_of_isSpanningStemFreeTree hT hcut_v
  have hadj_v₁v₂ : T.Adj v₁ v₂ := by
    rcases Set.mem_insert_iff.mp hz₂ with hzv₁ | hzv₂
    · rw [hzv₁] at hge_v
      have heq_v₁ : T.neighborSet v₁ = G.neighborSet v₁ :=
        Set.eq_of_subset_of_ncard_le (neighborSet_mono hle v₁)
          (by rw [ncard_neighborSet_v₁_of_isSharpnessPartition (by omega) hp]; exact hge_v)
      have : v₂ ∈ G.neighborSet v₁ := by rw [neighborSet_v₁_of_isSharpnessPartition hp]; simp
      rwa [← heq_v₁, mem_neighborSet] at this
    · rw [Set.mem_singleton_iff.mp hzv₂] at hge_v
      have heq_v₂ : T.neighborSet v₂ = G.neighborSet v₂ :=
        Set.eq_of_subset_of_ncard_le (neighborSet_mono hle v₂)
          (by rw [ncard_neighborSet_v₂_of_isSharpnessPartition (by omega) hp]; exact hge_v)
      have : v₁ ∈ G.neighborSet v₂ := by rw [neighborSet_v₂_of_isSharpnessPartition hp]; simp
      rw [← heq_v₂, mem_neighborSet] at this
      exact this.symm
  let q : T.Walk v₁ u := .cons hadj_v₁v₂ (.cons hadj_uv₂.symm .nil)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hv12, hu1.symm⟩, hu2.symm, not_false⟩
  have hnot_mem : s(u, v₁) ∉ q.edges := by
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hu1 rfl
      · exact hu2 rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu2 rfl
      · exact hv12 rfl
  exact htree.isAcyclic (.cons hadj_uv₁ q)
    ((Walk.cons_isCycle_iff q hadj_uv₁).mpr ⟨hq_path, hnot_mem⟩)

end StructuralSharpness

/-! ### 2. Canonical Labeled Sharpness Graph `G'_{k,n}` on `Fin n` -/

section CanonicalSharpnessGraph

/-- The canonical sharpness graph `G'_{k,n}` on `Fin n`: vertices `{0, 1, 2}` form `A₀`
(`u = 0, v₁ = 1, v₂ = 2`), `{3..3+m-1}` forms clique `A₁` with `W₁ = {3..3+(k-1)-1}`, and
`{3+m..n-1}` forms clique `A₂` with `W₂ = {3+m..3+m+(k-1)-1}`, where `m = (n - 3) / 2`. -/
def sharpnessGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      ((i.val < 3 ∧ j.val < 3) ∨
        (3 ≤ i.val ∧ i.val < 3 + (n - 3) / 2 ∧ 3 ≤ j.val ∧ j.val < 3 + (n - 3) / 2) ∨
        (3 + (n - 3) / 2 ≤ i.val ∧ 3 + (n - 3) / 2 ≤ j.val) ∨
        (i.val = 0 ∧ 3 ≤ j.val ∧ j.val < 3 + (k - 1)) ∨
        (j.val = 0 ∧ 3 ≤ i.val ∧ i.val < 3 + (k - 1)) ∨
        ((i.val = 1 ∨ i.val = 2) ∧
          3 + (n - 3) / 2 ≤ j.val ∧ j.val < 3 + (n - 3) / 2 + (k - 1)) ∨
        ((j.val = 1 ∨ j.val = 2) ∧
          3 + (n - 3) / 2 ≤ i.val ∧ i.val < 3 + (n - 3) / 2 + (k - 1)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | h4 | h5 | h6 | h7
    exacts [Or.inl ⟨h2, h1⟩, Or.inr (Or.inl ⟨h3, h4, h1, h2⟩), Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))), Or.inr (Or.inr (Or.inr (Or.inl h5))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem sharpnessGraph_def (k n : ℕ) :
    sharpnessGraph k n =
      { Adj := fun i j ↦ i ≠ j ∧
          ((i.val < 3 ∧ j.val < 3) ∨
            (3 ≤ i.val ∧ i.val < 3 + (n - 3) / 2 ∧ 3 ≤ j.val ∧ j.val < 3 + (n - 3) / 2) ∨
            (3 + (n - 3) / 2 ≤ i.val ∧ 3 + (n - 3) / 2 ≤ j.val) ∨
            (i.val = 0 ∧ 3 ≤ j.val ∧ j.val < 3 + (k - 1)) ∨
            (j.val = 0 ∧ 3 ≤ i.val ∧ i.val < 3 + (k - 1)) ∨
            ((i.val = 1 ∨ i.val = 2) ∧
              3 + (n - 3) / 2 ≤ j.val ∧ j.val < 3 + (n - 3) / 2 + (k - 1)) ∨
            ((j.val = 1 ∨ j.val = 2) ∧
              3 + (n - 3) / 2 ≤ i.val ∧ i.val < 3 + (n - 3) / 2 + (k - 1)))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | h4 | h5 | h6 | h7
          exacts [Or.inl ⟨h2, h1⟩, Or.inr (Or.inl ⟨h3, h4, h1, h2⟩),
            Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))),
            Or.inr (Or.inr (Or.inr (Or.inl h5))),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem sharpnessGraph_adj {k n : ℕ} {i j : Fin n} :
    (sharpnessGraph k n).Adj i j ↔
      i ≠ j ∧
        ((i.val < 3 ∧ j.val < 3) ∨
          (3 ≤ i.val ∧ i.val < 3 + (n - 3) / 2 ∧ 3 ≤ j.val ∧ j.val < 3 + (n - 3) / 2) ∨
          (3 + (n - 3) / 2 ≤ i.val ∧ 3 + (n - 3) / 2 ≤ j.val) ∨
          (i.val = 0 ∧ 3 ≤ j.val ∧ j.val < 3 + (k - 1)) ∨
          (j.val = 0 ∧ 3 ≤ i.val ∧ i.val < 3 + (k - 1)) ∨
          ((i.val = 1 ∨ i.val = 2) ∧
            3 + (n - 3) / 2 ≤ j.val ∧ j.val < 3 + (n - 3) / 2 + (k - 1)) ∨
          ((j.val = 1 ∨ j.val = 2) ∧
            3 + (n - 3) / 2 ≤ i.val ∧ i.val < 3 + (n - 3) / 2 + (k - 1))) := Iff.rfl

private lemma ncard_fin_Ico {a d n : ℕ} (had : a + d ≤ n) :
    ({i : Fin n | a ≤ i.val ∧ i.val < a + d} : Set (Fin n)).ncard = d := by
  let f : Fin d → Fin n := fun j ↦ ⟨a + j.val, by omega⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    apply Fin.ext
    have hval := congr_arg Fin.val h
    dsimp [f] at hval; omega
  have hrange : Set.range f = {i : Fin n | a ≤ i.val ∧ i.val < a + d} := by
    ext i; simp only [Set.mem_range, Set.mem_ofPred, f]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; dsimp; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Whenever `2 ≤ k`, `Odd n`, and `2k + 5 ≤ n`, `sharpnessGraph k n` satisfies
`IsSharpnessGraph k`. -/
theorem isSharpnessGraph_sharpnessGraph {k n : ℕ} (hk : 2 ≤ k) (hodd : Odd n)
    (hn : 2 * k + 5 ≤ n) : IsSharpnessGraph k (sharpnessGraph k n) := by
  let m := (n - 3) / 2
  have hn_eq : 3 + 2 * m = n := by obtain ⟨r, hr⟩ := hodd; omega
  have hm_ge : k + 1 ≤ m := by omega
  let u : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let A₁ : Set (Fin n) := {i | 3 ≤ i.val ∧ i.val < 3 + m}
  let A₂ : Set (Fin n) := {i | 3 + m ≤ i.val}
  let W₁ : Set (Fin n) := {i | 3 ≤ i.val ∧ i.val < 3 + (k - 1)}
  let W₂ : Set (Fin n) := {i | 3 + m ≤ i.val ∧ i.val < 3 + m + (k - 1)}
  have hmem0 : ∀ i : Fin n, i ∈ ({u, v₁, v₂} : Set (Fin n)) ↔ i.val < 3 := fun i ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, u, v₁, v₂]; omega
  refine isSharpnessGraph_iff.mpr ⟨u, v₁, v₂, A₁, A₂, W₁, W₂,
    isSharpnessPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine ⟨Fin.ne_of_val_ne (by dsimp [u, v₁]; decide),
      Fin.ne_of_val_ne (by dsimp [u, v₂]; decide),
      Fin.ne_of_val_ne (by dsimp [v₁, v₂]; decide),
      Set.disjoint_left.mpr fun i h0 h1 ↦ by
        rw [hmem0] at h0; simp only [A₁, Set.mem_ofPred] at h1; omega,
      Set.disjoint_left.mpr fun i h0 h2 ↦ by
        rw [hmem0] at h0; simp only [A₂, Set.mem_ofPred] at h2; omega,
      Set.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [A₁, A₂, Set.mem_ofPred] at h1 h2; omega, ?_⟩
    ext i
    simp only [Set.mem_union, hmem0, A₁, A₂, Set.mem_ofPred, Set.mem_univ, iff_true]
    omega
  · rw [Fintype.card_fin]
    have hA2_eq : A₂ = {i : Fin n | 3 + m ≤ i.val ∧ i.val < (3 + m) + m} := by
      ext i; simp only [A₂, Set.mem_ofPred]; omega
    exact ⟨ncard_fin_Ico (by omega), hA2_eq ▸ ncard_fin_Ico (by omega),
      fun i hi ↦ by simp only [W₁, A₁, Set.mem_ofPred] at hi ⊢; omega,
      fun i hi ↦ hi.1,
      ncard_fin_Ico (by omega), ncard_fin_Ico (by omega)⟩
  · intro i j
    rw [sharpnessGraph_adj]
    refine and_congr_right fun _ ↦ ?_
    simp only [hmem0, A₁, A₂, W₁, W₂, Set.mem_ofPred, Fin.ext_iff, u, v₁, v₂, m, and_assoc]

/-- For `2 ≤ k`, `Odd n`, and `degSumOrderThreshold1 k ≤ n`, `sharpnessGraph k n` is connected. -/
theorem sharpnessGraph_connected {k n : ℕ} (hk : 2 ≤ k) (hodd : Odd n)
    (hn : degSumOrderThreshold1 k ≤ n) : (sharpnessGraph k n).Connected :=
  connected_of_isSharpnessGraph hk
    (isSharpnessGraph_sharpnessGraph hk hodd
      (two_mul_add_five_le_of_degSumOrderThreshold1_le hk hn))

/-- For `2 ≤ k`, `Odd n`, and `degSumOrderThreshold1 k ≤ n`,
`σ₂(sharpnessGraph k n) = (n + 2k - 3) / 2`. -/
theorem sharpnessGraph_sigmaTwo {k n : ℕ} (hk : 2 ≤ k) (hodd : Odd n)
    (hn : degSumOrderThreshold1 k ≤ n) :
    (sharpnessGraph k n).sigmaTwo = ((((n : ℝ) + 2 * (k : ℝ) - 3) / 2 : ℝ) : WithTop ℝ) := by
  have hsig := sigmaTwo_eq_of_isSharpnessGraph hk (by simpa [Fintype.card_fin] using hodd)
    (by simpa [Fintype.card_fin] using hn)
    (isSharpnessGraph_sharpnessGraph hk hodd
      (two_mul_add_five_le_of_degSumOrderThreshold1_le hk hn))
  rwa [Fintype.card_fin] at hsig

/-- For `2 ≤ k`, `Odd n`, and `degSumOrderThreshold1 k ≤ n`, `sharpnessGraph k n` has no
`k`-blocking set. -/
theorem not_exists_isBlockingSet_sharpnessGraph {k n : ℕ} (hk : 2 ≤ k) (hodd : Odd n)
    (hn : degSumOrderThreshold1 k ≤ n) : ¬ ∃ U, IsBlockingSet k (sharpnessGraph k n) U :=
  not_exists_isBlockingSet_of_isSharpnessGraph hk (by simpa [Fintype.card_fin] using hn)
    (isSharpnessGraph_sharpnessGraph hk hodd
      (two_mul_add_five_le_of_degSumOrderThreshold1_le hk hn))

/-- For `2 ≤ k`, `Odd n`, and `degSumOrderThreshold1 k ≤ n`, `sharpnessGraph k n` admits no
`[2, k]`-spanning tree. -/
theorem not_exists_isSpanningStemFreeTree_sharpnessGraph {k n : ℕ} (hk : 2 ≤ k) (hodd : Odd n)
    (hn : degSumOrderThreshold1 k ≤ n) :
    ¬ ∃ T, (sharpnessGraph k n).IsSpanningStemFreeTree k T :=
  not_exists_isSpanningStemFreeTree_of_isSharpnessGraph hk
    (isSharpnessGraph_sharpnessGraph hk hodd
      (two_mul_add_five_le_of_degSumOrderThreshold1_le hk hn))

/-- Concrete sharpness witness at `k = 2, n = 1091 = n₁(2)`: `sharpnessGraph 2 1091` is connected,
has `σ₂ = 546 = (1091 + 4 - 3) / 2`, possesses no `2`-blocking set, and admits no HIST. -/
theorem sharpnessGraph_two_1091 :
    (sharpnessGraph 2 1091).Connected ∧
      (sharpnessGraph 2 1091).sigmaTwo = (546 : WithTop ℝ) ∧
      (¬ ∃ U, IsBlockingSet 2 (sharpnessGraph 2 1091) U) ∧
      (¬ ∃ T, (sharpnessGraph 2 1091).IsHIST T) := by
  have hk : 2 ≤ 2 := le_rfl
  have hodd : Odd 1091 := ⟨545, rfl⟩
  have hn : degSumOrderThreshold1 2 ≤ 1091 := degSumOrderThreshold1_two.le
  refine ⟨sharpnessGraph_connected hk hodd hn, ?_,
    not_exists_isBlockingSet_sharpnessGraph hk hodd hn, ?_⟩
  · rw [sharpnessGraph_sigmaTwo hk hodd hn]; norm_num
  · simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
    exact not_exists_isSpanningStemFreeTree_sharpnessGraph hk hodd hn

end CanonicalSharpnessGraph

end Papers.arxiv_2303_03762
