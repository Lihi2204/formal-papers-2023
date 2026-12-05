module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.Subdivision
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.Hofmeister

/-!
# Subgraph Containment, Smith's Non-Tree Bound, and Mutually Disjoint Cycles

This module provides the foundational spectral and cycle-structure results needed for the
bicyclic classification and Section 4 proofs of Jinwon Choi and Jooyeon Park, *The minimal spectral
radius with given independence number* (`arXiv:2304.06290`):

1. **Subgraph containment & sequence walks**: `ContainsSubgraph`, spectral monotonicity
   (`adjSpectralRadius_le_of_containsSubgraph`,
   `adjSpectralRadius_lt_of_containsSubgraph_of_not_iso`), sequence-based walk/cycle builders
   (`walkOfSeq`, `walkOfSeq_isPath`, `walkOfSeq_isCycle`), and `chainGraphEmbeddingOfWalks`.
2. **Lemma 4.1 (`\label{se2}`, Smith's theorem on non-tree graphs)**:
   `two_le_adjSpectralRadius_of_not_isTree` and
   `two_lt_adjSpectralRadius_of_not_isTree_of_exists_three_le_degree`.
3. **Mutually disjoint cycles (`main.tex:556`)**: `CyclesMutuallyDisjoint`,
   `exists_cycle_rotate_offset`, `exists_cycle_rotate_at`,
   `containsSubgraph_coalescedCycles_of_walks`, `containsSubgraph_thetaBicyclic_of_walks`,
   `not_exists_ear_of_cyclesMutuallyDisjoint`, and
   `cyclesMutuallyDisjoint_of_not_contains_C_and_P`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 4 lines
450–453 and 556).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Subgraph Containment and Sequence Walk Builders -/

section SubgraphAndWalks

/-- Characterization of `H.map f ≤ G` for an embedding `f : W ↪ V`. -/
theorem map_embedding_le_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : W ↪ V} :
    H.map f ≤ G ↔ ∀ a b : W, H.Adj a b → G.Adj (f a) (f b) := by
  constructor
  · intro hle a b hab
    exact hle ⟨fun heq ↦ hab.ne (f.injective heq), a, b, hab, rfl, rfl⟩
  · rintro h u v ⟨_, a, b, hab, rfl, rfl⟩
    exact h a b hab

/-- `G` contains `H` as a (not necessarily induced) subgraph if some injective map `f : W ↪ V`
satisfies `H.map f ≤ G`. -/
def ContainsSubgraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, H.map f ≤ G

theorem containsSubgraph_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    ContainsSubgraph G H ↔ ∃ f : W ↪ V, H.map f ≤ G := Iff.rfl

@[simp, grind =]
theorem containsSubgraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ContainsSubgraph G H ↔ ∃ f : W ↪ V, H.map f ≤ G := Iff.rfl

theorem ContainsSubgraph.refl {V : Type*} (G : SimpleGraph V) : ContainsSubgraph G G :=
  ⟨Function.Embedding.refl V, map_embedding_le_iff.mpr fun _ _ h ↦ h⟩

theorem ContainsSubgraph.of_le {V : Type*} {H G : SimpleGraph V} (h : H ≤ G) :
    ContainsSubgraph G H :=
  ⟨Function.Embedding.refl V, map_embedding_le_iff.mpr fun _ _ hab ↦ h hab⟩

theorem ContainsSubgraph.trans {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (hGH : ContainsSubgraph G H) (hHK : ContainsSubgraph H K) :
    ContainsSubgraph G K := by
  obtain ⟨f, hf⟩ := hGH
  obtain ⟨g, hg⟩ := hHK
  exact ⟨g.trans f, map_embedding_le_iff.mpr fun a b hab ↦
    map_embedding_le_iff.mp hf (g a) (g b) (map_embedding_le_iff.mp hg a b hab)⟩

theorem ContainsSubgraph.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) : ContainsSubgraph G H :=
  ⟨e.toEquiv.toEmbedding, map_embedding_le_iff.mpr fun _ _ hab ↦ e.map_rel_iff.mpr hab⟩

theorem iso_containsSubgraph_iff_left {U V W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {H : SimpleGraph W} (e : G₁ ≃g G₂) :
    ContainsSubgraph G₁ H ↔ ContainsSubgraph G₂ H :=
  ⟨fun h ↦ (ContainsSubgraph.of_iso e).trans h,
    fun h ↦ (ContainsSubgraph.of_iso e.symm).trans h⟩

theorem iso_containsSubgraph_iff_right {U V W : Type*} {G : SimpleGraph U} {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    ContainsSubgraph G H₁ ↔ ContainsSubgraph G H₂ :=
  ⟨fun h ↦ h.trans (ContainsSubgraph.of_iso e.symm),
    fun h ↦ h.trans (ContainsSubgraph.of_iso e)⟩

theorem ContainsSubgraph.card_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : ContainsSubgraph G H) :
    Fintype.card W ≤ Fintype.card V := by
  obtain ⟨f, _⟩ := h
  exact Fintype.card_le_of_injective f f.injective

/-- Subgraph monotonicity for the adjacency spectral radius. -/
theorem adjSpectralRadius_le_of_containsSubgraph {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ContainsSubgraph G H) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  obtain ⟨f, hle⟩ := h
  let S : Set V := Set.range f
  let e : W ≃ S := Equiv.ofInjective f f.injective
  let K : SimpleGraph S := H.comap e.symm
  have hK_le : K ≤ G.induce S := by
    intro x y hxy
    have hadj := map_embedding_le_iff.mp hle (e.symm x) (e.symm y) hxy
    have hx : f (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    have hy : f (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rwa [hx, hy] at hadj
  have hIso : K ≃g H := Iso.comap e.symm H
  calc H.adjSpectralRadius
      = K.adjSpectralRadius := hIso.adjSpectralRadius_eq.symm
    _ ≤ (G.induce S).adjSpectralRadius := adjSpectralRadius_mono hK_le
    _ ≤ G.adjSpectralRadius := adjSpectralRadius_induce_le G S

/-- Strict subgraph monotonicity for connected graphs: if `G` is connected, `W` is nonempty,
`G` contains `H` as a subgraph, and `G ≄g H`, then `H.adjSpectralRadius < G.adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_of_containsSubgraph_of_not_iso {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hConn : G.Connected) (h : ContainsSubgraph G H) (hnot : ¬ Nonempty (G ≃g H)) :
    H.adjSpectralRadius < G.adjSpectralRadius := by
  classical
  obtain ⟨f, hle⟩ := h
  let S : Set V := Set.range f
  let e : W ≃ S := Equiv.ofInjective f f.injective
  let K : SimpleGraph S := H.comap e.symm
  have hK_le : K ≤ G.induce S := by
    intro x y hxy
    have hadj := map_embedding_le_iff.mp hle (e.symm x) (e.symm y) hxy
    have hx : f (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    have hy : f (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rwa [hx, hy] at hadj
  have hIso : K ≃g H := Iso.comap e.symm H
  by_cases hSuniv : S = Set.univ
  · have hbij : Function.Bijective f :=
      ⟨f.injective, fun v ↦ Set.mem_range.mp (show v ∈ S by rw [hSuniv]; exact Set.mem_univ v)⟩
    let eV : W ≃ V := Equiv.ofBijective f hbij
    let H' : SimpleGraph V := H.comap eV.symm
    have hH'_le : H' ≤ G := by
      intro x y hxy
      have hadj := map_embedding_le_iff.mp hle (eV.symm x) (eV.symm y) hxy
      have hx : f (eV.symm x) = x := eV.apply_symm_apply x
      have hy : f (eV.symm y) = y := eV.apply_symm_apply y
      rwa [hx, hy] at hadj
    have hIso' : H' ≃g H := Iso.comap eV.symm H
    have hne : H' ≠ G := fun heq ↦ hnot ⟨heq ▸ hIso'⟩
    have hlt : H' < G := lt_of_le_of_ne hH'_le hne
    calc H.adjSpectralRadius
        = H'.adjSpectralRadius := hIso'.adjSpectralRadius_eq.symm
      _ < G.adjSpectralRadius := hConn.adjSpectralRadius_lt_of_lt_right hlt
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
    have hSne : S.Nonempty := ⟨f w₀, w₀, rfl⟩
    calc H.adjSpectralRadius
        = K.adjSpectralRadius := hIso.adjSpectralRadius_eq.symm
      _ ≤ (G.induce S).adjSpectralRadius := adjSpectralRadius_mono hK_le
      _ < G.adjSpectralRadius := hConn.adjSpectralRadius_induce_lt_of_ssubset hSne hSuniv

/-- Equality characterization for subgraph spectral radius in a connected graph. -/
theorem adjSpectralRadius_eq_iff_iso_of_containsSubgraph {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hConn : G.Connected) (h : ContainsSubgraph G H) :
    G.adjSpectralRadius = H.adjSpectralRadius ↔ Nonempty (G ≃g H) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩
  by_contra hnot
  exact (ne_of_lt (adjSpectralRadius_lt_of_containsSubgraph_of_not_iso hConn h hnot)) heq.symm

/-- Build a walk `G.Walk (f 0) (f n)` from a vertex sequence `f : ℕ → V` with consecutive
adjacencies `∀ i < n, G.Adj (f i) (f (i + 1))`. -/
def walkOfSeq {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ n : ℕ, (∀ i, i < n → G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f n)
  | 0, _ => .nil
  | n + 1, h =>
      (walkOfSeq f n (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))).concat (h n (Nat.lt_succ_self n))

@[simp]
theorem walkOfSeq_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (h : ∀ i, i < n → G.Adj (f i) (f (i + 1))) :
    (walkOfSeq f n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walkOfSeq, ih]

theorem walkOfSeq_getVert {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (h : ∀ i, i < n → G.Adj (f i) (f (i + 1))) {i : ℕ} (hi : i ≤ n) :
    (walkOfSeq f n h).getVert i = f i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simpa [walkOfSeq_length] using Walk.getVert_length (walkOfSeq f (n + 1) h)
    · have hi' : i ≤ n := Nat.lt_succ_iff.mp hlt
      simp only [walkOfSeq]
      rw [Walk.concat_eq_append, Walk.getVert_append]
      split_ifs with hlt
      · exact ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) hi'
      · rw [walkOfSeq_length] at hlt
        obtain rfl : i = n := by omega
        simp [walkOfSeq_length]

theorem walkOfSeq_mem_support_iff {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (h : ∀ i, i < n → G.Adj (f i) (f (i + 1))) (x : V) :
    x ∈ (walkOfSeq f n h).support ↔ ∃ i ≤ n, f i = x := by
  constructor
  · intro hx
    rw [Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨i, rfl, hi⟩ := hx
    rw [walkOfSeq_length] at hi
    exact ⟨i, hi, (walkOfSeq_getVert f n h hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    rw [← walkOfSeq_getVert f n h hi]
    exact Walk.getVert_mem_support _ i

theorem walkOfSeq_mem_edges_iff {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (h : ∀ i, i < n → G.Adj (f i) (f (i + 1))) (e : Sym2 V) :
    e ∈ (walkOfSeq f n h).edges ↔ ∃ i < n, s(f i, f (i + 1)) = e := by
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    rw [Walk.length_edges, walkOfSeq_length] at hi
    rw [Walk.getElem_edges]
    exact ⟨i, hi, by rw [walkOfSeq_getVert f n h (by omega), walkOfSeq_getVert f n h (by omega)]⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (walkOfSeq f n h).edges.length := by
      rw [Walk.length_edges, walkOfSeq_length]; exact hi
    have hmem : (walkOfSeq f n h).edges[i]'hi' ∈ (walkOfSeq f n h).edges := List.getElem_mem hi'
    rw [Walk.getElem_edges, walkOfSeq_getVert f n h (by omega),
      walkOfSeq_getVert f n h (by omega)] at hmem
    exact hmem

/-- `walkOfSeq f n h` is a path whenever `f` is injective on `{0, ..., n}`. -/
theorem walkOfSeq_isPath {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (h : ∀ i, i < n → G.Adj (f i) (f (i + 1)))
    (hinj : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) :
    (walkOfSeq f n h).IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Walk.length_support, walkOfSeq_length] at hi hj
  have h1 : (walkOfSeq f n h).support[i]'(by simp; omega) = f i := by
    rw [← Walk.getVert_eq_support_getElem (walkOfSeq f n h) (by simp; omega),
      walkOfSeq_getVert f n h (by omega)]
  have h2 : (walkOfSeq f n h).support[j]'(by simp; omega) = f j := by
    rw [← Walk.getVert_eq_support_getElem (walkOfSeq f n h) (by simp; omega),
      walkOfSeq_getVert f n h (by omega)]
  dsimp only at heq
  rw [h1, h2] at heq
  exact Fin.ext (hinj i j (by omega) (by omega) heq)

/-- `walkOfSeq f n h` closed up via `hfn : f n = f 0` is a cycle whenever `3 ≤ n` and `f` is
injective on `{0, ..., n - 1}`. -/
theorem walkOfSeq_isCycle {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (hn : 3 ≤ n) (h : ∀ i, i < n → G.Adj (f i) (f (i + 1))) (hfn : f n = f 0)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ((walkOfSeq f n h).copy rfl hfn).IsCycle := by
  set c := (walkOfSeq f n h).copy rfl hfn
  have hlen : c.length = n := by simp [c]
  have hget : ∀ i ≤ n, c.getVert i = f i := fun i hi ↦ by
    simp only [c, Walk.getVert_copy]
    exact walkOfSeq_getVert f n h hi
  have hne : c ≠ .nil := fun hnil ↦ by
    have : c.length = 0 := by rw [hnil]; rfl
    omega
  have htrail : c.IsTrail := by
    rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [Walk.length_edges, hlen] at hi hj
    dsimp only at heq
    simp only [Walk.getElem_edges] at heq
    rw [hget i (by omega), hget (i + 1) (by omega),
      hget j (by omega), hget (j + 1) (by omega)] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hinj i j hi hj h1)
    · exfalso
      by_cases hj1 : j + 1 < n
      · have hij : i = j + 1 := hinj i (j + 1) hi hj1 h1
        by_cases hi1 : i + 1 < n
        · have hji : i + 1 = j := hinj (i + 1) j hi1 hj h2
          omega
        · have hi_eq : i + 1 = n := by omega
          rw [hi_eq, hfn] at h2
          have hj0 : 0 = j := hinj 0 j (by omega) hj h2
          omega
      · have hj_eq : j + 1 = n := by omega
        rw [hj_eq, hfn] at h1
        have hi0 : i = 0 := hinj i 0 hi (by omega) h1
        rw [hi0] at h2
        have h1j : 1 = j := hinj 1 j (by omega) hj h2
        omega
  have hnodup : c.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_tail, Walk.length_support, hlen, add_tsub_cancel_right] at hi hj
    dsimp only at heq
    simp only [List.getElem_tail] at heq
    have h1 : c.support[i + 1]'(by simp [hlen]; omega) = f (i + 1) := by
      rw [← Walk.getVert_eq_support_getElem c (by simp [hlen]; omega), hget (i + 1) (by omega)]
    have h2 : c.support[j + 1]'(by simp [hlen]; omega) = f (j + 1) := by
      rw [← Walk.getVert_eq_support_getElem c (by simp [hlen]; omega), hget (j + 1) (by omega)]
    rw [h1, h2] at heq
    rcases eq_or_lt_of_le (show i + 1 ≤ n by omega) with hi_eq | hi_lt
    · rcases eq_or_lt_of_le (show j + 1 ≤ n by omega) with hj_eq | hj_lt
      · exact Fin.ext (by dsimp only; omega)
      · rw [hi_eq, hfn] at heq
        have := hinj 0 (j + 1) (by omega) hj_lt heq
        omega
    · rcases eq_or_lt_of_le (show j + 1 ≤ n by omega) with hj_eq | hj_lt
      · rw [hj_eq, hfn] at heq
        have := hinj (i + 1) 0 hi_lt (by omega) heq
        omega
      · exact Fin.ext (by have := hinj (i + 1) (j + 1) hi_lt hj_lt heq; dsimp only; omega)
  exact ⟨⟨htrail, hne⟩, hnodup⟩

/-- `Walk.copy` preserves `Walk.IsPath`. -/
theorem walk_isPath_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsPath := by
  subst hu; subst hv; simpa using hp

/-- `Walk.copy` preserves `Walk.IsCycle`. -/
theorem walk_isCycle_copy {V : Type*} {G : SimpleGraph V} {u u' : V} {p : G.Walk u u}
    (hp : p.IsCycle) (hu : u = u') : (p.copy hu hu).IsCycle := by
  subst hu; simpa using hp

/-- Build a vertex embedding of `chainGraph src dst len` into `G` from a branch-vertex embedding
`bMap` and internally vertex-disjoint walks realizing each chain `e : E`. -/
def chainGraphEmbeddingOfWalks {V B E : Type*} {G : SimpleGraph V}
    {src dst : E → B} (len : E → ℕ)
    (bMap : B ↪ V)
    (walks : ∀ e : E, G.Walk (bMap (src e)) (bMap (dst e)))
    (hint_nodup : ∀ (e : E) (i j : ℕ), 0 < i → i < len e → 0 < j → j < len e →
      (walks e).getVert i = (walks e).getVert j → i = j)
    (hint_disj_branch : ∀ (e : E) (i : ℕ) (b : B), 0 < i → i < len e →
      (walks e).getVert i ≠ bMap b)
    (hint_disj_other : ∀ (e₁ e₂ : E) (i j : ℕ), e₁ ≠ e₂ → 0 < i → i < len e₁ →
      0 < j → j < len e₂ → (walks e₁).getVert i ≠ (walks e₂).getVert j) :
    (B ⊕ Σ e : E, Fin (len e - 1)) ↪ V where
  toFun := fun x ↦ match x with
    | Sum.inl b => bMap b
    | Sum.inr ⟨e, i⟩ => (walks e).getVert (i.1 + 1)
  inj' := by
    rintro (b₁ | ⟨e₁, i₁⟩) (b₂ | ⟨e₂, i₂⟩) heq
    · exact congrArg Sum.inl (bMap.injective heq)
    · exfalso
      have hi := i₂.2
      exact hint_disj_branch e₂ (i₂.1 + 1) b₁ (by omega) (by omega) heq.symm
    · exfalso
      have hi := i₁.2
      exact hint_disj_branch e₁ (i₁.1 + 1) b₂ (by omega) (by omega) heq
    · by_cases he : e₁ = e₂
      · subst he
        have h1 := i₁.2; have h2 := i₂.2
        have hval := hint_nodup e₁ (i₁.1 + 1) (i₂.1 + 1) (by omega) (by omega)
          (by omega) (by omega) heq
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      · exfalso
        have h1 := i₁.2; have h2 := i₂.2
        exact hint_disj_other e₁ e₂ (i₁.1 + 1) (i₂.1 + 1) he (by omega) (by omega)
          (by omega) (by omega) heq

@[simp]
theorem chainGraphEmbeddingOfWalks_inl {V B E : Type*} {G : SimpleGraph V}
    {src dst : E → B} (len : E → ℕ)
    (bMap : B ↪ V) (walks : ∀ e : E, G.Walk (bMap (src e)) (bMap (dst e)))
    (hint_nodup : ∀ (e : E) (i j : ℕ), 0 < i → i < len e → 0 < j → j < len e →
      (walks e).getVert i = (walks e).getVert j → i = j)
    (hint_disj_branch : ∀ (e : E) (i : ℕ) (b : B), 0 < i → i < len e →
      (walks e).getVert i ≠ bMap b)
    (hint_disj_other : ∀ (e₁ e₂ : E) (i j : ℕ), e₁ ≠ e₂ → 0 < i → i < len e₁ →
      0 < j → j < len e₂ → (walks e₁).getVert i ≠ (walks e₂).getVert j) (b : B) :
    chainGraphEmbeddingOfWalks len bMap walks hint_nodup hint_disj_branch hint_disj_other
      (Sum.inl b) = bMap b := by
  dsimp only [chainGraphEmbeddingOfWalks]
  rfl

@[simp]
theorem chainGraphEmbeddingOfWalks_inr {V B E : Type*} {G : SimpleGraph V}
    {src dst : E → B} (len : E → ℕ)
    (bMap : B ↪ V) (walks : ∀ e : E, G.Walk (bMap (src e)) (bMap (dst e)))
    (hint_nodup : ∀ (e : E) (i j : ℕ), 0 < i → i < len e → 0 < j → j < len e →
      (walks e).getVert i = (walks e).getVert j → i = j)
    (hint_disj_branch : ∀ (e : E) (i : ℕ) (b : B), 0 < i → i < len e →
      (walks e).getVert i ≠ bMap b)
    (hint_disj_other : ∀ (e₁ e₂ : E) (i j : ℕ), e₁ ≠ e₂ → 0 < i → i < len e₁ →
      0 < j → j < len e₂ → (walks e₁).getVert i ≠ (walks e₂).getVert j)
    (e : E) (i : Fin (len e - 1)) :
    chainGraphEmbeddingOfWalks len bMap walks hint_nodup hint_disj_branch hint_disj_other
      (Sum.inr ⟨e, i⟩) = (walks e).getVert (i.1 + 1) := by
  dsimp only [chainGraphEmbeddingOfWalks]
  rfl

/-- `chainGraphEmbeddingOfWalks` maps every edge of `chainGraph src dst len` to an edge of `G`. -/
theorem chainGraph_map_embeddingOfWalks_le {V B E : Type*} {G : SimpleGraph V}
    {src dst : E → B} (len : E → ℕ)
    (bMap : B ↪ V)
    (walks : ∀ e : E, G.Walk (bMap (src e)) (bMap (dst e)))
    (hlen : ∀ e : E, (walks e).length = len e)
    (hint_nodup : ∀ (e : E) (i j : ℕ), 0 < i → i < len e → 0 < j → j < len e →
      (walks e).getVert i = (walks e).getVert j → i = j)
    (hint_disj_branch : ∀ (e : E) (i : ℕ) (b : B), 0 < i → i < len e →
      (walks e).getVert i ≠ bMap b)
    (hint_disj_other : ∀ (e₁ e₂ : E) (i j : ℕ), e₁ ≠ e₂ → 0 < i → i < len e₁ →
      0 < j → j < len e₂ → (walks e₁).getVert i ≠ (walks e₂).getVert j) :
    (chainGraph src dst len).map
      (chainGraphEmbeddingOfWalks len bMap walks hint_nodup hint_disj_branch hint_disj_other) ≤
        G := by
  rw [map_embedding_le_iff]
  intro x y hxy
  have h_inl_inr : ∀ (b : B) (p : Σ e : E, Fin (len e - 1)),
      (chainGraph src dst len).Adj (Sum.inl b) (Sum.inr p) →
      G.Adj (bMap b) ((walks p.1).getVert (p.2.1 + 1)) := by
    intro b ⟨e, i⟩ hadj
    rw [chainGraph_adj_inl_inr] at hadj
    have hi := i.2
    rcases hadj with ⟨rfl, hi0⟩ | ⟨rfl, hiend⟩
    · dsimp only at hi0
      have hstep := (walks e).adj_getVert_succ (i := 0) (by rw [hlen e]; omega)
      rw [Walk.getVert_zero] at hstep
      simpa [hi0] using hstep
    · dsimp only at hiend
      have hstep := (walks e).adj_getVert_succ (i := i.1 + 1) (by rw [hlen e]; omega)
      have hidx : i.1 + 1 + 1 = (walks e).length := by rw [hlen e]; omega
      rw [hidx, Walk.getVert_length] at hstep
      exact hstep.symm
  rcases x with b₁ | ⟨e₁, i₁⟩ <;> rcases y with b₂ | ⟨e₂, i₂⟩
  · simp only [chainGraphEmbeddingOfWalks_inl]
    rw [chainGraph_adj_inl_inl] at hxy
    obtain ⟨_, e, he1, hsym⟩ := hxy
    have hstep := (walks e).adj_getVert_succ (i := 0) (by rw [hlen e]; omega)
    have hlen1 : (walks e).length = 1 := by rw [hlen e, he1]
    rw [Walk.getVert_zero, zero_add, ← hlen1, Walk.getVert_length] at hstep
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using hstep
    · simpa [h1, h2] using hstep.symm
  · simpa using h_inl_inr b₁ ⟨e₂, i₂⟩ hxy
  · simpa using (h_inl_inr b₂ ⟨e₁, i₁⟩ hxy.symm).symm
  · simp only [chainGraphEmbeddingOfWalks_inr]
    rw [chainGraph_adj_inr_inr] at hxy
    obtain ⟨rfl, h1 | h2⟩ := hxy
    · dsimp only at h1
      have hstep := (walks e₁).adj_getVert_succ (i := i₁.1 + 1)
        (by rw [hlen e₁]; have := i₂.2; omega)
      simpa [h1] using hstep
    · dsimp only at h2
      have hstep := (walks e₁).adj_getVert_succ (i := i₂.1 + 1)
        (by rw [hlen e₁]; have := i₁.2; omega)
      simpa [h2] using hstep.symm

/-- Subgraph containment witness for `chainGraph src dst len` from internally vertex-disjoint
walks between distinct branch vertices. -/
theorem containsSubgraph_chainGraph_of_walks {V B E : Type*} {G : SimpleGraph V}
    {src dst : E → B} (len : E → ℕ)
    (bMap : B ↪ V)
    (walks : ∀ e : E, G.Walk (bMap (src e)) (bMap (dst e)))
    (hlen : ∀ e : E, (walks e).length = len e)
    (hint_nodup : ∀ (e : E) (i j : ℕ), 0 < i → i < len e → 0 < j → j < len e →
      (walks e).getVert i = (walks e).getVert j → i = j)
    (hint_disj_branch : ∀ (e : E) (i : ℕ) (b : B), 0 < i → i < len e →
      (walks e).getVert i ≠ bMap b)
    (hint_disj_other : ∀ (e₁ e₂ : E) (i j : ℕ), e₁ ≠ e₂ → 0 < i → i < len e₁ →
      0 < j → j < len e₂ → (walks e₁).getVert i ≠ (walks e₂).getVert j) :
    ContainsSubgraph G (chainGraph src dst len) :=
  ⟨chainGraphEmbeddingOfWalks len bMap walks hint_nodup hint_disj_branch hint_disj_other,
    chainGraph_map_embeddingOfWalks_le len bMap walks hlen hint_nodup hint_disj_branch
      hint_disj_other⟩

end SubgraphAndWalks

/-! ### 2. Lemma 4.1 (`\label{se2}`, Smith's Non-Tree Spectral Radius Bound) -/

section SmithsNonTreeBound

/-- Injectivity of `p.getVert` on `{0, ..., p.length - 1}` for any cycle `p`. -/
theorem isCycle_getVert_inj {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlast : p.getVert p.length = p.getVert 0 := by rw [Walk.getVert_length, Walk.getVert_zero]
  let norm : ℕ → ℕ := fun t ↦ if t = 0 then p.length else t
  have hmem : ∀ t, t < p.length → norm t ∈ {k | 1 ≤ k ∧ k ≤ p.length} := fun t ht ↦ by
    dsimp only [norm]; split_ifs <;> simp <;> omega
  have hget : ∀ t, p.getVert (norm t) = p.getVert t := fun t ↦ by
    dsimp only [norm]; split_ifs with ht
    · rw [ht, hlast]
    · rfl
  have hn : norm i = norm j :=
    hp.getVert_injOn (hmem i hi) (hmem j hj) (by rw [hget, hget, heq])
  dsimp only [norm] at hn
  split_ifs at hn <;> omega

/-- Every cycle `p : G.Walk u u` embeds `cycleGraph p.length` as a subgraph of `G`. -/
theorem containsSubgraph_cycleGraph_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) :
    ContainsSubgraph G (cycleGraph p.length) := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  refine ⟨⟨fun i : Fin p.length ↦ p.getVert i.1, fun i j h ↦
    Fin.ext (isCycle_getVert_inj hp i.2 j.2 h)⟩, map_embedding_le_iff.mpr fun i j hij ↦ ?_⟩
  rw [cycleGraph_adj'] at hij
  have hstep : ∀ a b : Fin p.length, (a - b).1 = 1 → G.Adj (p.getVert b.1) (p.getVert a.1) := by
    intro a b hab
    rw [Fin.val_sub] at hab
    by_cases hba : b.1 < a.1
    · have hval : a.1 = b.1 + 1 := by
        have hlt : a.1 - b.1 < p.length := by omega
        have hmod : (p.length - b.1 + a.1) % p.length = a.1 - b.1 := by
          rw [show p.length - b.1 + a.1 = (a.1 - b.1) + p.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hmod] at hab; omega
      rw [hval]; exact p.adj_getVert_succ (by omega)
    · have ha0 : a.1 = 0 ∧ b.1 = p.length - 1 := by
        have hle : a.1 ≤ b.1 := Nat.le_of_not_lt hba
        have hmod : (p.length - b.1 + a.1) % p.length =
            if a.1 = b.1 then 0 else p.length - b.1 + a.1 := by
          split_ifs with heq
          · rw [heq, Nat.sub_add_cancel (by omega), Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hab
        split_ifs at hab; omega
      rw [ha0.1, ha0.2]
      have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hadj
      rw [Walk.getVert_zero]
      exact hadj
  rcases hij with h1 | h2
  · exact (hstep i j h1).symm
  · exact hstep j i h2

/-- For any finite connected non-tree simple graph `G`, `2 ≤ G.adjSpectralRadius`, with equality
if and only if `G` is isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem two_le_adjSpectralRadius_of_not_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hNotTree : ¬ G.IsTree) :
    2 ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = 2 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  have hNotAcyc : ¬ G.IsAcyclic := fun hA ↦ hNotTree ⟨hConn, hA⟩
  have hCyc := hNotAcyc
  rw [isAcyclic_iff_forall_not_isCycle] at hCyc; push Not at hCyc
  obtain ⟨u, p, hp⟩ := hCyc
  have hm3 : 3 ≤ p.length := hp.three_le_length
  have : Nonempty (Fin p.length) := ⟨⟨0, by omega⟩⟩
  have hCont : ContainsSubgraph G (cycleGraph p.length) :=
    containsSubgraph_cycleGraph_of_isCycle hp
  have hρC : (cycleGraph p.length).adjSpectralRadius = 2 := by
    simpa using (isRegularOfDegree_cycleGraph hm3).adjSpectralRadius_eq
  refine ⟨hρC ▸ adjSpectralRadius_le_of_containsSubgraph hCont, ?_⟩
  constructor
  · intro heq
    have hIso : Nonempty (G ≃g cycleGraph p.length) :=
      (adjSpectralRadius_eq_iff_iso_of_containsSubgraph hConn hCont).mp (heq.trans hρC.symm)
    obtain ⟨e⟩ := hIso
    have hcard : Fintype.card V = p.length := by
      simpa using Fintype.card_congr e.toEquiv
    exact ⟨hcard.symm ▸ e⟩
  · rintro ⟨e⟩
    have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hNotAcyc
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    rw [e.adjSpectralRadius_eq]
    simpa using (isRegularOfDegree_cycleGraph hcard3).adjSpectralRadius_eq

/-- Any connected non-tree graph having a vertex of degree at least `3` has spectral radius
strictly greater than `2`. -/
theorem two_lt_adjSpectralRadius_of_not_isTree_of_exists_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hNotTree : ¬ G.IsTree)
    (hDeg : ∃ v : V, 3 ≤ G.degree v) :
    2 < G.adjSpectralRadius := by
  have hNotAcyc : ¬ G.IsAcyclic := fun hA ↦ hNotTree ⟨hConn, hA⟩
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hNotAcyc
  obtain ⟨hle, hiff⟩ := two_le_adjSpectralRadius_of_not_isTree hConn hNotTree
  refine lt_of_le_of_ne hle (fun heq ↦ ?_)
  obtain ⟨e⟩ := hiff.mp heq.symm
  obtain ⟨v, hv⟩ := hDeg
  have hdeg2 : (cycleGraph (Fintype.card V)).degree (e v) = 2 :=
    isRegularOfDegree_cycleGraph hcard3 (e v)
  rw [e.degree_eq v] at hdeg2
  omega

end SmithsNonTreeBound

/-! ### 3. Mutually Disjoint Cycles (`main.tex:556`) -/

section DisjointCycles

/-- All cycles in `G` are mutually vertex-disjoint: any two cycles sharing a vertex must have
identical edge sets. -/
def CyclesMutuallyDisjoint {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
    (∃ w : V, w ∈ p.support ∧ w ∈ q.support) →
      ∀ e : Sym2 V, e ∈ p.edges ↔ e ∈ q.edges

theorem cyclesMutuallyDisjoint_def {V : Type*} (G : SimpleGraph V) :
    CyclesMutuallyDisjoint G ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
        (∃ w : V, w ∈ p.support ∧ w ∈ q.support) →
          ∀ e : Sym2 V, e ∈ p.edges ↔ e ∈ q.edges := Iff.rfl

@[simp, grind =]
theorem cyclesMutuallyDisjoint_iff {V : Type*} {G : SimpleGraph V} :
    CyclesMutuallyDisjoint G ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
        (∃ w : V, w ∈ p.support ∧ w ∈ q.support) →
          ∀ e : Sym2 V, e ∈ p.edges ↔ e ∈ q.edges := Iff.rfl

/-- `Finset`-based characterization of `CyclesMutuallyDisjoint` when `[DecidableEq V]`. -/
theorem cyclesMutuallyDisjoint_iff_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    CyclesMutuallyDisjoint G ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
        (p.support.toFinset ∩ q.support.toFinset).Nonempty →
          p.edges.toFinset = q.edges.toFinset := by
  constructor
  · intro h u v p q hp hq ⟨w, hw⟩
    simp only [Finset.mem_inter, List.mem_toFinset] at hw
    ext e; simp only [List.mem_toFinset]
    exact h p q hp hq ⟨w, hw⟩ e
  · intro h u v p q hp hq ⟨w, hwp, hwq⟩ e
    have heq := h p q hp hq ⟨w, Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hwp, List.mem_toFinset.mpr hwq⟩⟩
    simpa [Finset.ext_iff] using congrFun (congrArg Membership.mem heq) e

/-- Rotate a cycle `c : G.Walk u u` by offset `i₀ < c.length` to start at `c.getVert i₀`,
preserving length, cycle property, support set, and edge set. -/
theorem exists_cycle_rotate_offset {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) {i₀ : ℕ} (hi₀ : i₀ < c.length) :
    ∃ c' : G.Walk (c.getVert i₀) (c.getVert i₀),
      c'.IsCycle ∧ c'.length = c.length ∧
      (∀ t ≤ c.length, c'.getVert t = c.getVert ((i₀ + t) % c.length)) ∧
      (∀ x, x ∈ c'.support ↔ x ∈ c.support) ∧
      (∀ e, e ∈ c'.edges ↔ e ∈ c.edges) := by
  set L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  have hlast : c.getVert L = c.getVert 0 := by rw [Walk.getVert_length, Walk.getVert_zero]
  have hmod_step : ∀ t : ℕ, (i₀ + (t + 1)) % L =
      if (i₀ + t) % L + 1 = L then 0 else (i₀ + t) % L + 1 := by
    intro t
    have h1 : (i₀ + (t + 1)) % L = ((i₀ + t) % L + 1) % L := by
      rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega, Nat.mod_add_mod]
    have hr : (i₀ + t) % L < L := Nat.mod_lt _ (by omega)
    rw [h1]
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  let f : ℕ → V := fun t ↦ c.getVert ((i₀ + t) % L)
  have hf_adj : ∀ t, t < L → G.Adj (f t) (f (t + 1)) := by
    intro t _
    dsimp only [f]
    have hr : (i₀ + t) % L < L := Nat.mod_lt _ (by omega)
    have hstep := c.adj_getVert_succ hr
    rw [hmod_step t]
    split_ifs with heq
    · rwa [heq, hlast] at hstep
    · exact hstep
  have hf0 : f 0 = c.getVert i₀ := by simp [f, Nat.mod_eq_of_lt hi₀]
  have hfL : f L = f 0 := by simp [f]
  have hf_inj : ∀ a b, a < L → b < L → f a = f b → a = b := by
    intro a b ha hb heq
    have hmod := isCycle_getVert_inj hc (Nat.mod_lt (i₀ + a) (by omega))
      (Nat.mod_lt (i₀ + b) (by omega)) heq
    have hsub : ∀ x < L, (i₀ + x) % L = if i₀ + x < L then i₀ + x else i₀ + x - L := fun x hx ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · calc (i₀ + x) % L
            = ((i₀ + x - L) + L) % L := by congr 1; omega
          _ = (i₀ + x - L) % L := Nat.add_mod_right _ _
          _ = i₀ + x - L := Nat.mod_eq_of_lt (by omega)
    rw [hsub a ha, hsub b hb] at hmod
    split_ifs at hmod <;> omega
  let c0 := (walkOfSeq f L hf_adj).copy rfl hfL
  have hc0 : c0.IsCycle := walkOfSeq_isCycle f L hL3 hf_adj hfL hf_inj
  let c' : G.Walk (c.getVert i₀) (c.getVert i₀) := c0.copy hf0 hf0
  refine ⟨c', walk_isCycle_copy hc0 hf0, by simp [c', c0], fun t ht ↦ ?_, fun x ↦ ?_, fun e ↦ ?_⟩
  · simp only [c', c0, Walk.getVert_copy]
    exact walkOfSeq_getVert f L hf_adj ht
  · simp only [c', c0, Walk.support_copy, walkOfSeq_mem_support_iff]
    constructor
    · rintro ⟨t, _, rfl⟩
      exact Walk.getVert_mem_support c _
    · intro hx
      rw [Walk.mem_support_iff_exists_getVert] at hx
      obtain ⟨j, rfl, hj⟩ := hx
      change j ≤ L at hj
      set j' := j % L
      have hj' : j' < L := Nat.mod_lt j (by omega)
      have hgetj : c.getVert j' = c.getVert j := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · simp only [j', Nat.mod_self]; exact hlast.symm
        · simp only [j', Nat.mod_eq_of_lt hlt]
      refine ⟨(j' + L - i₀) % L, Nat.le_of_lt (Nat.mod_lt _ (by omega)), ?_⟩
      dsimp only [f]
      rw [← hgetj]; congr 1
      rw [Nat.add_mod_mod, show i₀ + (j' + L - i₀) = j' + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj']
  · simp only [c', c0, Walk.edges_copy, walkOfSeq_mem_edges_iff]
    constructor
    · rintro ⟨t, _, rfl⟩
      dsimp only [f]
      have hr : (i₀ + t) % L < L := Nat.mod_lt _ (by omega)
      have hmem : c.edges[(i₀ + t) % L]'(by rw [Walk.length_edges]; exact hr) ∈ c.edges :=
        List.getElem_mem _
      rw [Walk.getElem_edges] at hmem
      rw [hmod_step t]
      split_ifs with heq
      · rwa [heq, hlast] at hmem
      · exact hmem
    · intro he
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
      rw [Walk.length_edges] at hr
      rw [Walk.getElem_edges]
      let t := (r + L - i₀) % L
      have ht : t < L := Nat.mod_lt _ (by omega)
      refine ⟨t, ht, ?_⟩
      have hrt : (i₀ + t) % L = r := by
        dsimp only [t]
        rw [Nat.add_mod_mod, show i₀ + (r + L - i₀) = r + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hr]
      dsimp only [f]
      rw [hmod_step t, hrt]
      split_ifs with heq
      · rw [heq, hlast]
      · rfl

/-- Rotate a cycle `c : G.Walk u u` to start at any vertex `a ∈ c.support`. -/
theorem exists_cycle_rotate_at {V : Type*} {G : SimpleGraph V} {u a : V}
    (c : G.Walk u u) (hc : c.IsCycle) (ha : a ∈ c.support) :
    ∃ c' : G.Walk a a, c'.IsCycle ∧ c'.length = c.length ∧
      (∀ x, x ∈ c'.support ↔ x ∈ c.support) ∧
      (∀ e, e ∈ c'.edges ↔ e ∈ c.edges) := by
  have hL3 : 3 ≤ c.length := hc.three_le_length
  rw [Walk.mem_support_iff_exists_getVert] at ha
  obtain ⟨ia, ha_eq, hia⟩ := ha
  have hia' : ia % c.length < c.length := Nat.mod_lt ia (by omega)
  have ha_eq' : c.getVert (ia % c.length) = a := by
    rcases eq_or_lt_of_le hia with rfl | hlt
    · rw [Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length c]; exact ha_eq
    · rwa [Nat.mod_eq_of_lt hlt]
  obtain ⟨c0, hc0, hc0len, _, hc0supp, hc0edges⟩ := exists_cycle_rotate_offset c hc hia'
  exact ⟨c0.copy ha_eq' ha_eq', walk_isCycle_copy hc0 ha_eq', by simp [hc0len],
    fun x ↦ by simp [hc0supp], fun e ↦ by simp [hc0edges]⟩

/-- Two cycles based at the same vertex `a` with disjoint interiors embed `coalescedCycles`. -/
theorem containsSubgraph_coalescedCycles_of_walks {V : Type*} {G : SimpleGraph V} {a : V}
    {c₀ c₁ : G.Walk a a} (hc₀ : c₀.IsCycle) (hc₁ : c₁.IsCycle)
    (hdisj : ∀ i j, 0 < i → i < c₀.length → 0 < j → j < c₁.length →
      c₀.getVert i ≠ c₁.getVert j) :
    ContainsSubgraph G (coalescedCycles c₀.length c₁.length) := by
  have h03 : 3 ≤ c₀.length := hc₀.three_le_length
  have h13 : 3 ≤ c₁.length := hc₁.three_le_length
  let bMap : Fin 1 ↪ V := ⟨fun _ ↦ a, fun x y _ ↦ Subsingleton.elim x y⟩
  let walks : ∀ e : Fin 2, G.Walk (bMap 0) (bMap 0) := fun e ↦
    match e with
    | ⟨0, _⟩ => c₀
    | ⟨1, _⟩ => c₁
  rw [coalescedCycles_def]
  refine containsSubgraph_chainGraph_of_walks ![c₀.length, c₁.length] bMap walks
    (fun e ↦ by rcases e with ⟨_ | _ | _, he⟩ <;> [rfl; rfl; omega])
    (fun e i j hi0 hil hj0 hjl heq ↦ by
      rcases e with ⟨_ | _ | _, he⟩
      · exact isCycle_getVert_inj hc₀ hil hjl heq
      · exact isCycle_getVert_inj hc₁ hil hjl heq
      · omega)
    (fun e i x hi0 hil heq ↦ by
      rcases e with ⟨_ | _ | _, he⟩
      · have := isCycle_getVert_inj hc₀ hil (by omega) (heq.trans (Walk.getVert_zero c₀).symm)
        omega
      · have := isCycle_getVert_inj hc₁ hil (by omega) (heq.trans (Walk.getVert_zero c₁).symm)
        omega
      · omega)
    (fun e₁ e₂ i j hne hi0 hil hj0 hjl heq ↦ by
      rcases e₁ with ⟨_ | _ | _, h1⟩ <;> rcases e₂ with ⟨_ | _ | _, h2⟩
      · exact hne rfl
      · exact hdisj i j hi0 hil hj0 hjl heq
      · omega
      · exact hdisj j i hj0 hjl hi0 hil heq.symm
      · exact hne rfl
      · omega
      · omega
      · omega
      · omega)

/-- Three internally vertex-disjoint walks between distinct vertices `a ≠ b` embed
`thetaBicyclic`. -/
theorem containsSubgraph_thetaBicyclic_of_walks {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) {w₀ w₁ w₂ : G.Walk a b}
    (hw₀ : w₀.IsPath) (hw₁ : w₁.IsPath) (hw₂ : w₂.IsPath)
    (h01 : ∀ i j, 0 < i → i < w₀.length → 0 < j → j < w₁.length → w₀.getVert i ≠ w₁.getVert j)
    (h02 : ∀ i j, 0 < i → i < w₀.length → 0 < j → j < w₂.length → w₀.getVert i ≠ w₂.getVert j)
    (h12 : ∀ i j, 0 < i → i < w₁.length → 0 < j → j < w₂.length → w₁.getVert i ≠ w₂.getVert j) :
    ContainsSubgraph G (thetaBicyclic w₀.length w₁.length w₂.length) := by
  have path_inj : ∀ {w : G.Walk a b}, w.IsPath →
      ∀ i j, i ≤ w.length → j ≤ w.length → w.getVert i = w.getVert j → i = j :=
    fun hw i j hi hj h ↦ hw.getVert_injOn (by simp; omega) (by simp; omega) h
  have path_ne_end : ∀ (w : G.Walk a b), w.IsPath → ∀ i, 0 < i → i < w.length →
      w.getVert i ≠ a ∧ w.getVert i ≠ b := fun w hw i hi0 hil ↦
    ⟨fun h ↦ by
      have := path_inj hw i 0 (by omega) (by omega) (h.trans (Walk.getVert_zero w).symm); omega,
     fun h ↦ by
      have := path_inj hw i w.length (by omega) le_rfl (h.trans (Walk.getVert_length w).symm)
      omega⟩
  let bMap : Fin 2 ↪ V := ⟨fun i ↦ if i = 0 then a else b, fun x y hxy ↦ by
    rcases x with ⟨_ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _, hy⟩
    · rfl
    · exact absurd hxy hab
    · omega
    · exact absurd hxy.symm hab
    · rfl
    · omega
    · omega
    · omega
    · omega⟩
  let walks : ∀ e : Fin 3, G.Walk (bMap 0) (bMap 1) := fun e ↦
    match e with
    | ⟨0, _⟩ => w₀
    | ⟨1, _⟩ => w₁
    | ⟨2, _⟩ => w₂
  rw [thetaBicyclic_def]
  refine containsSubgraph_chainGraph_of_walks ![w₀.length, w₁.length, w₂.length] bMap walks
    (fun e ↦ by rcases e with ⟨_ | _ | _ | _, he⟩ <;> [rfl; rfl; rfl; omega])
    (fun e i j hi0 hil hj0 hjl heq ↦ by
      rcases e with ⟨_ | _ | _ | _, he⟩
      · change i < w₀.length at hil; change j < w₀.length at hjl
        exact path_inj hw₀ i j (by omega) (by omega) heq
      · change i < w₁.length at hil; change j < w₁.length at hjl
        exact path_inj hw₁ i j (by omega) (by omega) heq
      · change i < w₂.length at hil; change j < w₂.length at hjl
        exact path_inj hw₂ i j (by omega) (by omega) heq
      · omega)
    (fun e i x hi0 hil heq ↦ by
      rcases e with ⟨_ | _ | _ | _, he⟩ <;> rcases x with ⟨_ | _ | _, hx⟩
      · exact (path_ne_end w₀ hw₀ i hi0 hil).1 heq
      · exact (path_ne_end w₀ hw₀ i hi0 hil).2 heq
      · omega
      · exact (path_ne_end w₁ hw₁ i hi0 hil).1 heq
      · exact (path_ne_end w₁ hw₁ i hi0 hil).2 heq
      · omega
      · exact (path_ne_end w₂ hw₂ i hi0 hil).1 heq
      · exact (path_ne_end w₂ hw₂ i hi0 hil).2 heq
      · omega
      · omega
      · omega
      · omega)
    (fun e₁ e₂ i j hne hi0 hil hj0 hjl heq ↦ by
      rcases e₁ with ⟨_ | _ | _ | _, h1⟩ <;> rcases e₂ with ⟨_ | _ | _ | _, h2⟩
      · exact hne rfl
      · exact h01 i j hi0 hil hj0 hjl heq
      · exact h02 i j hi0 hil hj0 hjl heq
      · omega
      · exact h01 j i hj0 hjl hi0 hil heq.symm
      · exact hne rfl
      · exact h12 i j hi0 hil hj0 hjl heq
      · omega
      · exact h02 j i hj0 hjl hi0 hil heq.symm
      · exact h12 j i hj0 hjl hi0 hil heq.symm
      · exact hne rfl
      · omega
      · omega
      · omega
      · omega
      · omega)

/-- In a graph with mutually disjoint cycles, no cycle `c` admits an ear (a path `r` between two
distinct vertices of `c`, internally disjoint from `c`, using at least one edge not in `c`). -/
theorem not_exists_ear_of_cyclesMutuallyDisjoint {V : Type*} {G : SimpleGraph V}
    (hDisj : CyclesMutuallyDisjoint G) {u a b : V} {c : G.Walk u u} (hc : c.IsCycle)
    (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b)
    {r : G.Walk a b} (hr : r.IsPath)
    (hint : ∀ i, 0 < i → i < r.length → r.getVert i ∉ c.support)
    (hedge : ∃ e ∈ r.edges, e ∉ c.edges) : False := by
  have hL3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨c1, hc1, hc1len, hc1supp, _⟩ := exists_cycle_rotate_at c hc ha
  have hb1 : b ∈ c1.support := (hc1supp b).mpr hb
  rw [Walk.mem_support_iff_exists_getVert] at hb1
  obtain ⟨jb, hjb_eq, hjb⟩ := hb1
  have hjb_pos : 0 < jb := by
    by_contra h0; have h0' : jb = 0 := by omega
    rw [h0', Walk.getVert_zero] at hjb_eq; exact hab hjb_eq
  have hjb_lt : jb < c1.length := by
    rcases eq_or_lt_of_le hjb with rfl | hlt
    · rw [Walk.getVert_length] at hjb_eq; exact absurd hjb_eq hab
    · exact hlt
  have hr_pos : 1 ≤ r.length := by
    by_contra h0; have hr0 : r.length = 0 := by omega
    exact hab (Walk.eq_of_length_eq_zero hr0)
  have hr_inj : ∀ i j, i ≤ r.length → j ≤ r.length → r.getVert i = r.getVert j → i = j :=
    fun i j hi hj h ↦ hr.getVert_injOn (by simp; omega) (by simp; omega) h
  have harc : ∃ (L_arc : ℕ) (g : ℕ → V), 2 ≤ L_arc ∧ g 0 = b ∧ g L_arc = a ∧
      (∀ t < L_arc, G.Adj (g t) (g (t + 1))) ∧
      (∀ t, t < L_arc → g t ∈ c.support) ∧
      (∀ t, 0 < t → t < L_arc → g t ≠ a ∧ g t ≠ b) ∧
      (∀ s t, s < L_arc → t < L_arc → g s = g t → s = t) := by
    by_cases hbig : 2 ≤ c1.length - jb
    · refine ⟨c1.length - jb, fun t ↦ c1.getVert (jb + t), hbig, by simpa using hjb_eq, ?_,
        fun t ht ↦ ?_, fun t _ ↦ (hc1supp _).mp (Walk.getVert_mem_support c1 _),
        fun t ht0 htl ↦ ?_, fun s t hs ht hst ↦ ?_⟩
      · dsimp only; rw [Nat.add_sub_cancel' (le_of_lt hjb_lt), Walk.getVert_length]
      · have hstep := c1.adj_getVert_succ (i := jb + t) (by omega)
        rwa [show jb + t + 1 = jb + (t + 1) by omega] at hstep
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := isCycle_getVert_inj hc1 (by omega) (by omega)
            (h.trans (Walk.getVert_zero c1).symm)
          omega
        · have := isCycle_getVert_inj hc1 (by omega) hjb_lt (h.trans hjb_eq.symm)
          omega
      · have := isCycle_getVert_inj hc1 (by omega) (by omega) hst; omega
    · have hjb2 : 2 ≤ jb := by omega
      refine ⟨jb, fun t ↦ c1.getVert (jb - t), hjb2, by simpa using hjb_eq, by simp,
        fun t ht ↦ ?_, fun t _ ↦ (hc1supp _).mp (Walk.getVert_mem_support c1 _),
        fun t ht0 htl ↦ ?_, fun s t hs ht hst ↦ ?_⟩
      · have hstep := c1.adj_getVert_succ (i := jb - (t + 1)) (by omega)
        rw [show jb - (t + 1) + 1 = jb - t by omega] at hstep
        exact hstep.symm
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := isCycle_getVert_inj hc1 (by omega) (by omega)
            (h.trans (Walk.getVert_zero c1).symm)
          omega
        · have := isCycle_getVert_inj hc1 (by omega) hjb_lt (h.trans hjb_eq.symm)
          omega
      · have := isCycle_getVert_inj hc1 (by omega) (by omega) hst; omega
  obtain ⟨L_arc, g, hL_arc, hg0, hgL, hg_adj, hg_supp, hg_ne, hg_inj⟩ := harc
  let hSeq : ℕ → V := fun t ↦ if t ≤ r.length then r.getVert t else g (t - r.length)
  have hh_adj : ∀ t < r.length + L_arc, G.Adj (hSeq t) (hSeq (t + 1)) := by
    intro t ht
    dsimp only [hSeq]
    by_cases ht1 : t < r.length
    · simp only [show t ≤ r.length by omega, show t + 1 ≤ r.length by omega, ↓reduceIte]
      exact r.adj_getVert_succ ht1
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt ht1) with rfl | ht2
      · simp only [le_rfl, ↓reduceIte, show ¬ (r.length + 1 ≤ r.length) by omega,
          Walk.getVert_length, show r.length + 1 - r.length = 1 by omega]
        rw [← hg0]; exact hg_adj 0 (by omega)
      · simp only [show ¬ (t ≤ r.length) by omega, show ¬ (t + 1 ≤ r.length) by omega, ↓reduceIte,
          show t + 1 - r.length = (t - r.length) + 1 by omega]
        exact hg_adj (t - r.length) (by omega)
  have hh_end : hSeq (r.length + L_arc) = hSeq 0 := by
    simp only [hSeq, show ¬ (r.length + L_arc ≤ r.length) by omega, Nat.zero_le, ↓reduceIte,
      Nat.add_sub_cancel_left, hgL, Walk.getVert_zero]
  have hh_inj : ∀ s t, s < r.length + L_arc → t < r.length + L_arc → hSeq s = hSeq t → s = t := by
    intro s t hs ht hst
    dsimp only [hSeq] at hst
    by_cases hs1 : s ≤ r.length <;> by_cases ht1 : t ≤ r.length
    · simp only [hs1, ht1, ↓reduceIte] at hst
      exact hr_inj s t hs1 ht1 hst
    · simp only [hs1, ht1, ↓reduceIte] at hst
      exfalso
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [Walk.getVert_zero] at hst
        exact (hg_ne (t - r.length) (by omega) (by omega)).1 hst.symm
      · rcases eq_or_lt_of_le hs1 with rfl | hslt
        · rw [Walk.getVert_length] at hst
          have := hg_inj 0 (t - r.length) (by omega) (by omega) (hg0.trans hst)
          omega
        · exact hint s (by omega) hslt (hst.symm ▸ hg_supp (t - r.length) (by omega))
    · simp only [hs1, ht1, ↓reduceIte] at hst
      exfalso
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [Walk.getVert_zero] at hst
        exact (hg_ne (s - r.length) (by omega) (by omega)).1 hst
      · rcases eq_or_lt_of_le ht1 with rfl | htlt
        · rw [Walk.getVert_length] at hst
          have := hg_inj (s - r.length) 0 (by omega) (by omega) (hst.trans hg0.symm)
          omega
        · exact hint t (by omega) htlt (hst ▸ hg_supp (s - r.length) (by omega))
    · simp only [hs1, ht1, ↓reduceIte] at hst
      have := hg_inj (s - r.length) (t - r.length) (by omega) (by omega) hst
      omega
  let cNew := (walkOfSeq hSeq (r.length + L_arc) hh_adj).copy rfl hh_end
  have hcNew : cNew.IsCycle :=
    walkOfSeq_isCycle hSeq (r.length + L_arc) (by omega) hh_adj hh_end hh_inj
  have ha_cNew : a ∈ cNew.support := by
    rw [show a = hSeq 0 by simp [hSeq]]
    exact Walk.start_mem_support cNew
  obtain ⟨e, he_r, he_nc⟩ := hedge
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_r
  rw [Walk.length_edges] at hi
  rw [Walk.getElem_edges] at he_nc
  have he_cNew : s(r.getVert i, r.getVert (i + 1)) ∈ cNew.edges := by
    simp only [cNew, Walk.edges_copy, walkOfSeq_mem_edges_iff]
    exact ⟨i, by omega, by simp [hSeq, show i ≤ r.length by omega, show i + 1 ≤ r.length by omega]⟩
  exact he_nc ((hDisj cNew c hcNew hc ⟨a, ha_cNew, ha⟩ _).mp he_cNew)

/-- If `G` contains neither `coalescedCycles m q` (`m, q ≥ 3`) nor `thetaBicyclic m p q`
(`IsValidThetaParams m p q`) as a subgraph, then all cycles in `G` are mutually disjoint. -/
theorem cyclesMutuallyDisjoint_of_not_contains_C_and_P {V : Type*} {G : SimpleGraph V}
    (hC : ∀ m q, 3 ≤ m → 3 ≤ q → ¬ ContainsSubgraph G (coalescedCycles m q))
    (hP : ∀ m p q, IsValidThetaParams m p q → ¬ ContainsSubgraph G (thetaBicyclic m p q)) :
    CyclesMutuallyDisjoint G := by
  classical
  have haux : ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
      (∃ w : V, w ∈ p.support ∧ w ∈ q.support) →
      (∃ e, e ∈ q.edges ∧ e ∉ p.edges) → False := by
    intro u v p q hp hq ⟨w₀, hw₀p, hw₀q⟩ ⟨e₀, he₀q, he₀np⟩
    obtain ⟨q1, hq1, _, _, hq1edges⟩ := exists_cycle_rotate_at q hq hw₀q
    have hex_out : ∃ i, i < q1.length ∧ s(q1.getVert i, q1.getVert (i + 1)) ∉ p.edges := by
      have he₀q1 : e₀ ∈ q1.edges := (hq1edges e₀).mpr he₀q
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₀q1
      rw [Walk.length_edges] at hi
      rw [Walk.getElem_edges] at he₀np
      exact ⟨i, hi, he₀np⟩
    let i₀ := Nat.find hex_out
    have hi₀_spec : i₀ < q1.length ∧ s(q1.getVert i₀, q1.getVert (i₀ + 1)) ∉ p.edges :=
      Nat.find_spec hex_out
    set a := q1.getVert i₀
    have ha_mem_p : a ∈ p.support := by
      rcases eq_or_ne i₀ 0 with hi0 | hi0
      · dsimp only [a]; rw [hi0, Walk.getVert_zero]; exact hw₀p
      · have hprev : s(q1.getVert (i₀ - 1), a) ∈ p.edges := by
          by_contra hnot
          apply Nat.find_min hex_out (show i₀ - 1 < i₀ by omega)
          refine ⟨by omega, ?_⟩
          rwa [Nat.sub_add_cancel (by omega)]
        exact Walk.snd_mem_support_of_mem_edges p hprev
    obtain ⟨q2, hq2, hq2len, hq2get, _, _⟩ := exists_cycle_rotate_offset q1 hq1 hi₀_spec.1
    have hL2 : 3 ≤ q2.length := hq2.three_le_length
    have hq2_first_out : s(q2.getVert 0, q2.getVert 1) ∉ p.edges := by
      rw [hq2get 0 (by omega), hq2get 1 (by omega), Nat.add_zero, Nat.mod_eq_of_lt hi₀_spec.1]
      rcases eq_or_lt_of_le (show i₀ + 1 ≤ q1.length by omega) with hlast | hlt
      · rw [hlast, Nat.mod_self, Walk.getVert_zero]
        have h1 := hi₀_spec.2
        rw [hlast, Walk.getVert_length] at h1
        exact h1
      · rw [Nat.mod_eq_of_lt hlt]; exact hi₀_spec.2
    have hex_ret : ∃ k, 1 ≤ k ∧ k ≤ q2.length ∧ q2.getVert k ∈ p.support :=
      ⟨q2.length, by omega, le_rfl, by rw [Walk.getVert_length]; exact ha_mem_p⟩
    let k := Nat.find hex_ret
    have hk_spec : 1 ≤ k ∧ k ≤ q2.length ∧ q2.getVert k ∈ p.support := Nat.find_spec hex_ret
    have hk_min : ∀ i, 0 < i → i < k → q2.getVert i ∉ p.support := fun i hi0 hik hmem ↦
      Nat.find_min hex_ret hik ⟨hi0, by omega, hmem⟩
    obtain ⟨p', hp', _, hp'supp, hp'edges⟩ := exists_cycle_rotate_at p hp ha_mem_p
    have hp'L3 : 3 ≤ p'.length := hp'.three_le_length
    set b := q2.getVert k
    by_cases hab : a = b
    · have hk_eq : k = q2.length := by
        by_contra hne
        have := isCycle_getVert_inj hq2 (by omega) (by omega)
          ((Walk.getVert_zero q2).trans hab)
        omega
      exact hC p'.length q2.length hp'L3 hL2
        (containsSubgraph_coalescedCycles_of_walks hp' hq2 fun i j _ _ hj0 hjl heq ↦
          hk_min j hj0 (by omega) (heq ▸ (hp'supp _).mp (Walk.getVert_mem_support p' i)))
    · have hk_lt : k < q2.length := by
        rcases eq_or_lt_of_le hk_spec.2.1 with hEq | hLt
        · exfalso; apply hab; dsimp only [b]; rw [hEq, Walk.getVert_length]
        · exact hLt
      have hb_p' : b ∈ p'.support := (hp'supp b).mpr hk_spec.2.2
      rw [Walk.mem_support_iff_exists_getVert] at hb_p'
      obtain ⟨j, hj_eq, hj⟩ := hb_p'
      have hj0 : 0 < j := by
        by_contra h0; have h0' : j = 0 := by omega
        rw [h0', Walk.getVert_zero] at hj_eq; exact hab hj_eq
      have hj_lt : j < p'.length := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [Walk.getVert_length] at hj_eq; exact absurd hj_eq hab
        · exact hlt
      let w0 : G.Walk a b :=
        (walkOfSeq p'.getVert j (fun t ht ↦ p'.adj_getVert_succ (by omega))).copy
          (Walk.getVert_zero p') hj_eq
      let w1 : G.Walk a b :=
        (walkOfSeq q2.getVert k (fun t ht ↦ q2.adj_getVert_succ (by omega))).copy
          (Walk.getVert_zero q2) rfl
      have hrev_adj : ∀ t < p'.length - j,
          G.Adj (p'.getVert (p'.length - t)) (p'.getVert (p'.length - (t + 1))) := by
        intro t ht
        have hstep := p'.adj_getVert_succ (i := p'.length - (t + 1)) (by omega)
        rw [show p'.length - (t + 1) + 1 = p'.length - t by omega] at hstep
        exact hstep.symm
      let w2 : G.Walk a b :=
        (walkOfSeq (fun t ↦ p'.getVert (p'.length - t)) (p'.length - j) hrev_adj).copy
          (by simp) (by rw [Nat.sub_sub_self (le_of_lt hj_lt)]; exact hj_eq)
      have hw0_len : w0.length = j := by simp [w0]
      have hw1_len : w1.length = k := by simp [w1]
      have hw2_len : w2.length = p'.length - j := by simp [w2]
      have hw0_get : ∀ i ≤ j, w0.getVert i = p'.getVert i := fun i hi ↦ by
        simp only [w0, Walk.getVert_copy]; exact walkOfSeq_getVert _ _ _ hi
      have hw1_get : ∀ i ≤ k, w1.getVert i = q2.getVert i := fun i hi ↦ by
        simp only [w1, Walk.getVert_copy]; exact walkOfSeq_getVert _ _ _ hi
      have hw2_get : ∀ i ≤ p'.length - j, w2.getVert i = p'.getVert (p'.length - i) := fun i hi ↦ by
        simp only [w2, Walk.getVert_copy]; exact walkOfSeq_getVert _ _ _ hi
      have hw0_path : w0.IsPath :=
        walk_isPath_copy (walkOfSeq_isPath p'.getVert j _ fun s t hs ht h ↦
          isCycle_getVert_inj hp' (by omega) (by omega) h) _ _
      have hw1_path : w1.IsPath :=
        walk_isPath_copy (walkOfSeq_isPath q2.getVert k _ fun s t hs ht h ↦
          isCycle_getVert_inj hq2 (by omega) (by omega) h) _ _
      have hw2_path : w2.IsPath :=
        walk_isPath_copy (walkOfSeq_isPath (fun t ↦ p'.getVert (p'.length - t))
          (p'.length - j) hrev_adj fun s t hs ht h ↦ by
          rcases eq_or_ne s 0 with rfl | hs0 <;> rcases eq_or_ne t 0 with rfl | ht0
          · rfl
          · simp only [Nat.sub_zero, Walk.getVert_length, ← Walk.getVert_zero p'] at h
            have := isCycle_getVert_inj hp' (by omega) (by omega) h; omega
          · simp only [Nat.sub_zero, Walk.getVert_length, ← Walk.getVert_zero p'] at h
            have := isCycle_getVert_inj hp' (by omega) (by omega) h; omega
          · have := isCycle_getVert_inj hp' (by omega) (by omega) h; omega) _ _
      have hvalid : IsValidThetaParams j k (p'.length - j) := by
        rw [isValidThetaParams_iff]
        refine ⟨by omega, hk_spec.1, by omega,
          ⟨fun hj1 ↦ ⟨fun hk1 ↦ ?_, by omega⟩, fun hk1 h2 ↦ ?_⟩⟩
        · apply hq2_first_out
          rw [← hp'edges]
          have hmem : p'.edges[0]'(by rw [Walk.length_edges]; omega) ∈ p'.edges :=
            List.getElem_mem _
          rw [Walk.getElem_edges, Walk.getVert_zero, show p'.getVert 1 = b by rwa [← hj1]] at hmem
          simpa [Walk.getVert_zero, ← hk1] using hmem
        · apply hq2_first_out
          rw [← hp'edges]
          have hmem : p'.edges[j]'(by rw [Walk.length_edges]; exact hj_lt) ∈ p'.edges :=
            List.getElem_mem _
          rw [Walk.getElem_edges, hj_eq, show j + 1 = p'.length by omega,
            Walk.getVert_length] at hmem
          rw [Sym2.eq_swap] at hmem
          simpa [Walk.getVert_zero, ← hk1] using hmem
      have hCont := containsSubgraph_thetaBicyclic_of_walks hab hw0_path hw1_path hw2_path
        (fun s t hs0 hsl ht0 htl heq ↦ by
          rw [hw0_len] at hsl; rw [hw1_len] at htl
          rw [hw0_get s (by omega), hw1_get t (by omega)] at heq
          exact hk_min t ht0 htl (heq ▸ (hp'supp _).mp (Walk.getVert_mem_support p' s)))
        (fun s t hs0 hsl ht0 htl heq ↦ by
          rw [hw0_len] at hsl; rw [hw2_len] at htl
          rw [hw0_get s (by omega), hw2_get t (by omega)] at heq
          have := isCycle_getVert_inj hp' (by omega) (by omega) heq; omega)
        (fun s t hs0 hsl ht0 htl heq ↦ by
          rw [hw1_len] at hsl; rw [hw2_len] at htl
          rw [hw1_get s (by omega), hw2_get t (by omega)] at heq
          exact hk_min s hs0 hsl
            (heq.symm ▸ (hp'supp _).mp (Walk.getVert_mem_support p' (p'.length - t))))
      rw [hw0_len, hw1_len, hw2_len] at hCont
      exact hP j k (p'.length - j) hvalid hCont
  intro u v p q hp hq hshare e
  refine ⟨fun hep ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hneq
    obtain ⟨w, hwp, hwq⟩ := hshare
    exact haux q p hq hp ⟨w, hwq, hwp⟩ ⟨e, hep, hneq⟩
  · by_contra hnep
    exact haux p q hp hq hshare ⟨e, heq, hnep⟩

end DisjointCycles

end Papers.arxiv_2304_06290
