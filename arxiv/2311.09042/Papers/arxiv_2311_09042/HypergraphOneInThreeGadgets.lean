module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.HypergraphOneInThreeBase

/-!
# $k$-Regularity Booster Gadget for $3$-Uniform Hypergraph $1$-in-$3$-Colouring

Formalizes the generic $k$-regularity booster (`k ≥ 3`) for $3$-uniform hypergraphs of maximum
degree at most $k$, and applies it to `baseSatHypergraph` (`HypergraphOneInThreeBase.lean`) to
obtain a `Fin`-indexed $k$-regular $3$-uniform hypergraph `boostedSatHypergraph` equisatisfiable
with `Φ ∈ threeSATLanguage`, with closed-form polynomial-time vertex count and triple-membership
formulas for Section 3 of Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`).

## Main declarations

- `Papers.arxiv_2311_09042.boosterOff`, `Papers.arxiv_2311_09042.boostedVerts`,
  `Papers.arxiv_2311_09042.boostedOrdEdge`: prefix sum of degree deficits, vertex count, and
  closed-form ordered triple predicate of the $k$-regularly boosted `3`-SAT hypergraph.
- `Papers.arxiv_2311_09042.boostedSatHypergraph`,
  `Papers.arxiv_2311_09042.boostedSatHypergraph_degree`,
  `Papers.arxiv_2311_09042.boostedSatHypergraph_hasOneInThreeColoring_iff`,
  `Papers.arxiv_2311_09042.boostedSatHypergraph_triple_mem_iff`: the $k$-regular `3`-uniform
  hypergraph on `Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ))`, its exact degree `k`,
  `1`-in-`3`-colouring equivalence with `Φ ∈ threeSATLanguage`, and closed-form edge test.

## Source correspondence

- Section 3 (`main.tex:748-756`, citing Kratochvíl 2003): $k$-regular $3$-uniform hypergraph
  $1$-in-$3$-colouring reduction for $k \ge 3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open Finset Computability

/-! ### Section 1: Generic `k`-Regularity Booster (`k ≥ 3`) -/

private abbrev BoostVert (k : ℕ) {V₀ : Type*} [DecidableEq V₀]
    (H₀ : TauCeti.UniformHypergraph 3 V₀) : Type _ :=
  (Fin k × V₀) ⊕ ((Σ u : V₀, Fin (k - H₀.degree u)) × (Fin (k - 1) ⊕ Fin k ⊕ Fin k))

private local instance instDecidableEqBoostVert (k : ℕ) {V₀ : Type*} [DecidableEq V₀]
    (H₀ : TauCeti.UniformHypergraph 3 V₀) : DecidableEq (BoostVert k H₀) :=
  instDecidableEqSum

private def mkAttachE {k : ℕ} {V₀ : Type*} [DecidableEq V₀]
    {H₀ : TauCeti.UniformHypergraph 3 V₀}
    (b : Σ u : V₀, Fin (k - H₀.degree u)) (r : Fin k) : Finset (BoostVert k H₀) :=
  {Sum.inl (r, b.1), Sum.inr (b, Sum.inr (Sum.inl r)), Sum.inr (b, Sum.inr (Sum.inr r))}

private def mkIntE {k : ℕ} (hk : 1 ≤ k) {V₀ : Type*} [DecidableEq V₀]
    {H₀ : TauCeti.UniformHypergraph 3 V₀}
    (b : Σ u : V₀, Fin (k - H₀.degree u)) (i : Fin (k - 1)) (r : Fin k) :
    Finset (BoostVert k H₀) :=
  {Sum.inr (b, Sum.inl i), Sum.inr (b, Sum.inr (Sum.inl r)),
   Sum.inr (b, Sum.inr (Sum.inr ⟨(r.1 + i.1 + 1) % k, Nat.mod_lt _ hk⟩))}

private def boostH {k : ℕ} (hk : 3 ≤ k) {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (H₀ : TauCeti.UniformHypergraph 3 V₀) : TauCeti.UniformHypergraph 3 (BoostVert k H₀) where
  edges :=
    ((Finset.univ : Finset (Fin k)).biUnion fun r ↦
        H₀.edges.image fun e ↦ e.image fun u ↦ (Sum.inl (r, u) : BoostVert k H₀)) ∪
    ((Finset.univ : Finset ((Σ u : V₀, Fin (k - H₀.degree u)) × Fin k)).image
        fun p ↦ mkAttachE p.1 p.2) ∪
    ((Finset.univ : Finset ((Σ u : V₀, Fin (k - H₀.degree u)) × Fin (k - 1) × Fin k)).image
        fun p ↦ mkIntE (by omega) p.1 p.2.1 p.2.2)
  edge_card := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and] at he
    rcases he with (⟨r, e₀, he₀, rfl⟩ | ⟨⟨b, r⟩, rfl⟩) | ⟨⟨b, i, r⟩, rfl⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)]
      exact H₀.edge_card e₀ he₀
    · exact card_triple_of_ne (by simp) (by simp) (by simp)
    · exact card_triple_of_ne (by simp) (by simp) (by simp)

private lemma boostH_degree {k : ℕ} (hk : 3 ≤ k) {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (H₀ : TauCeti.UniformHypergraph 3 V₀) (hdeg : ∀ u, H₀.degree u ≤ k) (v : BoostVert k H₀) :
    (boostH hk H₀).degree v = k := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def, boostH]
  set E1 := (Finset.univ : Finset (Fin k)).biUnion fun r ↦
    H₀.edges.image fun e ↦ e.image fun u ↦ (Sum.inl (r, u) : BoostVert k H₀)
  set E2 := (Finset.univ : Finset ((Σ u : V₀, Fin (k - H₀.degree u)) × Fin k)).image
    fun p ↦ mkAttachE p.1 p.2
  set E3 := (Finset.univ : Finset ((Σ u : V₀, Fin (k - H₀.degree u)) × Fin (k - 1) × Fin k)).image
    fun p ↦ mkIntE (by omega) p.1 p.2.1 p.2.2
  have h12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
    rcases Finset.mem_image.mp h1' with ⟨e₀, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨b, r⟩, _, he⟩
    have := congrArg (Sum.inr (b, Sum.inr (Sum.inl r)) ∈ ·) he; simp [mkAttachE] at this
  have h123 : Disjoint (E1 ∪ E2) E3 := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨⟨b, i, r⟩, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨e₀, _, he⟩
      have := congrArg (Sum.inr (b, Sum.inl i) ∈ ·) he; simp [mkIntE] at this
    · rcases Finset.mem_image.mp h1 with ⟨⟨b', r'⟩, _, he⟩
      have := congrArg (Sum.inl (r', b'.1) ∈ ·) he; simp [mkAttachE, mkIntE] at this
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h123),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h12)]
  have hinj2 : Function.Injective (fun p : (Σ u : V₀, Fin (k - H₀.degree u)) × Fin k ↦
      mkAttachE p.1 p.2) := by
    rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h; dsimp only at h
    have hm : Sum.inr (b₁, Sum.inr (Sum.inl r₁)) ∈ mkAttachE b₂ r₂ := by
      rw [← h]; simp [mkAttachE]
    simp only [mkAttachE, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      Prod.mk.injEq, Sum.inl.injEq] at hm
    rcases hm with hbot | ⟨rfl, rfl⟩ | hbot
    · cases hbot
    · rfl
    · cases hbot.2
  have hinj3 : Function.Injective
      (fun p : (Σ u : V₀, Fin (k - H₀.degree u)) × Fin (k - 1) × Fin k ↦
        mkIntE (by omega) p.1 p.2.1 p.2.2) := by
    rintro ⟨b₁, i₁, r₁⟩ ⟨b₂, i₂, r₂⟩ h; dsimp only at h
    have hm1 : Sum.inr (b₁, Sum.inl i₁) ∈ mkIntE (by omega) b₂ i₂ r₂ := by
      rw [← h]; simp [mkIntE]
    have hm2 : Sum.inr (b₁, Sum.inr (Sum.inl r₁)) ∈ mkIntE (by omega) b₂ i₂ r₂ := by
      rw [← h]; simp [mkIntE]
    simp only [mkIntE, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      Prod.mk.injEq, Sum.inl.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩ | hbot | hbot
    · rcases hm2 with hbot2 | ⟨_, rfl⟩ | hbot2
      · cases hbot2.2
      · rfl
      · cases hbot2.2
    · cases hbot.2
    · cases hbot.2
  have himg2 : #(E2.filter (v ∈ ·)) = #(Finset.univ.filter
      fun p : (Σ u : V₀, Fin (k - H₀.degree u)) × Fin k ↦ v ∈ mkAttachE p.1 p.2) := by
    have heq : E2.filter (v ∈ ·) = (Finset.univ.filter
        fun p : (Σ u : V₀, Fin (k - H₀.degree u)) × Fin k ↦ v ∈ mkAttachE p.1 p.2).image
        (fun p ↦ mkAttachE p.1 p.2) := by
      ext e; simp only [E2, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ ⟨a, ha ▸ hv, ha⟩, fun ⟨a, hv, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ hv⟩⟩
    rw [heq, Finset.card_image_of_injective _ hinj2]
  have himg3 : #(E3.filter (v ∈ ·)) = #(Finset.univ.filter
      fun p : (Σ u : V₀, Fin (k - H₀.degree u)) × Fin (k - 1) × Fin k ↦
        v ∈ mkIntE (by omega) p.1 p.2.1 p.2.2) := by
    have heq : E3.filter (v ∈ ·) = (Finset.univ.filter
        fun p : (Σ u : V₀, Fin (k - H₀.degree u)) × Fin (k - 1) × Fin k ↦
          v ∈ mkIntE (by omega) p.1 p.2.1 p.2.2).image
        (fun p ↦ mkIntE (by omega) p.1 p.2.1 p.2.2) := by
      ext e; simp only [E3, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ ⟨a, ha ▸ hv, ha⟩, fun ⟨a, hv, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ hv⟩⟩
    rw [heq, Finset.card_image_of_injective _ hinj3]
  rw [himg2, himg3]
  rcases v with ⟨r, u⟩ | ⟨b, loc⟩
  · have hpre_inl (r' : Fin k) (f : Finset V₀) :
        (f.image fun x ↦ (Sum.inl (r', x) : BoostVert k H₀)).preimage
          (fun x ↦ (Sum.inl (r', x) : BoostVert k H₀))
          (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2) = f := by
      ext x
      exact ⟨fun hx ↦ let ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_preimage.mp hx)
        (Prod.mk.inj (Sum.inl.inj hyx)).2 ▸ hy,
        fun hx ↦ Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    have h1 : #(E1.filter (Sum.inl (r, u) ∈ ·)) = H₀.degree u := by
      rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
      refine Finset.card_bij (fun e _ ↦ e.preimage (fun x ↦ (Sum.inl (r, x) : BoostVert k H₀))
          (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)) ?_ ?_ ?_
      · intro e he
        obtain ⟨he1, hmem⟩ := Finset.mem_filter.mp he
        rcases Finset.mem_biUnion.mp he1 with ⟨r', _, he'⟩
        rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨u', hu', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        rw [hpre_inl]; exact Finset.mem_filter.mpr ⟨he₀, hu'⟩
      · intro e₁ h₁ e₂ h₂ hpre
        obtain ⟨he₁, hm₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨he₂, hm₂⟩ := Finset.mem_filter.mp h₂
        rcases Finset.mem_biUnion.mp he₁ with ⟨r₁, _, he₁'⟩
        rcases Finset.mem_image.mp he₁' with ⟨f₁, _, rfl⟩
        rcases Finset.mem_biUnion.mp he₂ with ⟨r₂, _, he₂'⟩
        rcases Finset.mem_image.mp he₂' with ⟨f₂, _, rfl⟩
        rcases Finset.mem_image.mp hm₁ with ⟨_, _, eq1⟩
        rcases Finset.mem_image.mp hm₂ with ⟨_, _, eq2⟩
        obtain ⟨hr1, _⟩ := Prod.mk.inj (Sum.inl.inj eq1)
        obtain ⟨hr2, _⟩ := Prod.mk.inj (Sum.inl.inj eq2)
        subst hr1; subst hr2
        rw [hpre_inl, hpre_inl] at hpre
        rw [hpre]
      · intro e₀ he₀
        obtain ⟨he₀E, hu₀⟩ := Finset.mem_filter.mp he₀
        refine ⟨e₀.image fun x ↦ (Sum.inl (r, x) : BoostVert k H₀), Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨e₀, he₀E, rfl⟩⟩,
            Finset.mem_image.mpr ⟨u, hu₀, rfl⟩⟩, ?_⟩
        exact hpre_inl r e₀
    have h2 : #(Finset.univ.filter fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin k ↦
        Sum.inl (r, u) ∈ mkAttachE p.1 p.2) = k - H₀.degree u := by
      refine Finset.card_eq_of_bijective (f := fun t ht ↦ (⟨u, ⟨t, ht⟩⟩, r)) ?_ ?_ ?_
      · rintro ⟨⟨u', t⟩, r'⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkAttachE, Finset.mem_insert,
          Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | hbot | hbot
        · exact ⟨t.1, t.2, rfl⟩
        · cases hbot
        · cases hbot
      · intro t ht; simp [mkAttachE]
      · intro t₁ t₂ _ _ h; exact congrArg (fun p ↦ p.1.2.1) h
    have h3 : #(Finset.univ.filter
        fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin (k - 1) × Fin k ↦
          Sum.inl (r, u) ∈ mkIntE (by omega) p.1 p.2.1 p.2.2) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hp; simp [mkIntE] at hp
    rw [h1, h2, h3]; have := hdeg u; omega
  · have h1 : #(E1.filter (Sum.inr (b, loc) ∈ ·)) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he hm
      rcases Finset.mem_biUnion.mp he with ⟨_, _, he'⟩
      rcases Finset.mem_image.mp he' with ⟨_, _, rfl⟩; simp at hm
    rw [h1, Nat.zero_add]
    rcases loc with i | (r | s)
    · have h2 : #(Finset.univ.filter fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin k ↦
          Sum.inr (b, Sum.inl i) ∈ mkAttachE p.1 p.2) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hp; simp [mkAttachE] at hp
      have h3 : #(Finset.univ.filter
          fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin (k - 1) × Fin k ↦
            Sum.inr (b, Sum.inl i) ∈ mkIntE (by omega) p.1 p.2.1 p.2.2) = k := by
        refine Finset.card_eq_of_bijective (f := fun r hr ↦ (b, i, ⟨r, hr⟩)) ?_ ?_ ?_
        · rintro ⟨b', i', r'⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkIntE, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨_, hbot⟩ | ⟨_, hbot⟩
          · exact ⟨r'.1, r'.2, rfl⟩
          · cases hbot
          · cases hbot
        · intro r hr; simp [mkIntE]
        · intro r₁ r₂ _ _ h; exact congrArg (fun p ↦ p.2.2.1) h
      rw [h2, h3, Nat.zero_add]
    · have h2 : #(Finset.univ.filter fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin k ↦
          Sum.inr (b, Sum.inr (Sum.inl r)) ∈ mkAttachE p.1 p.2) = 1 := by
        rw [Finset.card_eq_one]; refine ⟨(b, r), Finset.ext fun ⟨b', r'⟩ ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkAttachE,
          Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq]
        constructor
        · rintro (hbot | ⟨rfl, rfl⟩ | ⟨_, hbot⟩)
          · cases hbot
          · exact ⟨rfl, rfl⟩
          · cases hbot
        · rintro ⟨rfl, rfl⟩; simp
      have h3 : #(Finset.univ.filter
          fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin (k - 1) × Fin k ↦
            Sum.inr (b, Sum.inr (Sum.inl r)) ∈ mkIntE (by omega) p.1 p.2.1 p.2.2) = k - 1 := by
        refine Finset.card_eq_of_bijective (f := fun i hi ↦ (b, ⟨i, hi⟩, r)) ?_ ?_ ?_
        · rintro ⟨b', i', r'⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkIntE, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq] at hp
          rcases hp with ⟨_, hbot⟩ | ⟨rfl, rfl⟩ | ⟨_, hbot⟩
          · cases hbot
          · exact ⟨i'.1, i'.2, rfl⟩
          · cases hbot
        · intro i hi; simp [mkIntE]
        · intro i₁ i₂ _ _ h; exact congrArg (fun p ↦ p.2.1.1) h
      rw [h2, h3]; omega
    · have h2 : #(Finset.univ.filter fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin k ↦
          Sum.inr (b, Sum.inr (Sum.inr s)) ∈ mkAttachE p.1 p.2) = 1 := by
        rw [Finset.card_eq_one]; refine ⟨(b, s), Finset.ext fun ⟨b', r'⟩ ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkAttachE,
          Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro (hbot | ⟨_, hbot⟩ | ⟨rfl, rfl⟩)
          · cases hbot
          · cases hbot
          · exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; simp
      have h3 : #(Finset.univ.filter
          fun p : (Σ u' : V₀, Fin (k - H₀.degree u')) × Fin (k - 1) × Fin k ↦
            Sum.inr (b, Sum.inr (Sum.inr s)) ∈ mkIntE (by omega) p.1 p.2.1 p.2.2) = k - 1 := by
        refine Finset.card_eq_of_bijective
          (f := fun i hi ↦ (b, ⟨i, hi⟩, ⟨(s.1 + (k - (i + 1))) % k, Nat.mod_lt _ (by omega)⟩))
          ?_ ?_ ?_
        · rintro ⟨b', i', r'⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkIntE, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨_, hbot⟩ | ⟨_, hbot⟩ | ⟨rfl, hs⟩
          · cases hbot
          · cases hbot
          · refine ⟨i'.1, i'.2, Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))⟩
            have hsv : s.1 = (r'.1 + i'.1 + 1) % k := congrArg Fin.val hs
            dsimp only
            have hmod : ((s.1 + (k - (i'.1 + 1))) % k) = r'.1 := by
              rw [hsv, show ((r'.1 + i'.1 + 1) % k + (k - (i'.1 + 1))) % k =
                  (r'.1 + i'.1 + 1 + (k - (i'.1 + 1))) % k by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
                show r'.1 + i'.1 + 1 + (k - (i'.1 + 1)) = r'.1 + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt r'.2]
            exact hmod
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkIntE, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
          right; right; apply Fin.ext
          dsimp only
          have hmod : (((s.1 + (k - (i + 1))) % k + i + 1) % k) = s.1 := by
            rw [show (s.1 + (k - (i + 1))) % k + i + 1 =
                  (s.1 + (k - (i + 1))) % k + (i + 1) by omega,
              show ((s.1 + (k - (i + 1))) % k + (i + 1)) % k =
                (s.1 + (k - (i + 1)) + (i + 1)) % k by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
              show s.1 + (k - (i + 1)) + (i + 1) = s.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
          exact hmod.symm
        · intro i₁ i₂ _ _ h; exact congrArg (fun p ↦ p.2.1.1) h
      rw [h2, h3]; omega

private lemma boostH_hasOneInThreeColoring_iff {k : ℕ} (hk : 3 ≤ k) {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] (H₀ : TauCeti.UniformHypergraph 3 V₀) :
    HasOneInThreeColoring (boostH hk H₀) ↔ HasOneInThreeColoring H₀ := by
  simp only [hasOneInThreeColoring_def, isOneInThreeColoring_def]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun u ↦ φ (Sum.inl (⟨0, by omega⟩, u)), fun e he ↦ ?_⟩
    have hm : e.image (fun u ↦ (Sum.inl (⟨0, by omega⟩, u) : BoostVert k H₀)) ∈
        (boostH hk H₀).edges := by
      simp only [boostH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact Or.inl (Or.inl ⟨⟨0, by omega⟩, e, he, rfl⟩)
    have h1 := hφ _ hm
    rw [Finset.filter_image, Finset.card_image_of_injective _
      (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)] at h1
    exact h1
  · rintro ⟨ψ, hψ⟩
    let φ : BoostVert k H₀ → Bool
      | Sum.inl (_, u) => ψ u
      | Sum.inr (b, Sum.inl _) => ψ b.1
      | Sum.inr (b, Sum.inr (Sum.inl _)) => !(ψ b.1)
      | Sum.inr (_, Sum.inr (Sum.inr _)) => false
    refine ⟨φ, fun e he ↦ ?_⟩
    simp only [boostH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and] at he
    rcases he with (⟨r, e₀, he₀, rfl⟩ | ⟨⟨b, r⟩, rfl⟩) | ⟨⟨b, i, r⟩, rfl⟩
    · rw [Finset.filter_image, Finset.card_image_of_injective _
        (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)]
      exact hψ e₀ he₀
    · dsimp only [mkAttachE]
      rw [card_filter_triple_eq_one_iff (by simp) (by simp) (by simp)]
      dsimp [φ]; cases ψ b.1 <;> simp [exactlyOneTrue_def]
    · dsimp only [mkIntE]
      rw [card_filter_triple_eq_one_iff (by simp) (by simp) (by simp)]
      dsimp [φ]; cases ψ b.1 <;> simp [exactlyOneTrue_def]

/-! ### Section 2: `Fin`-Indexed Boosted `3`-SAT Hypergraph and Polynomial-Time Edge Formula -/

/-- Prefix sum of degree deficits `k - d₀(i)` for `i < u`. -/
def boosterOff (k : ℕ) (d₀ : ℕ → ℕ) (u : ℕ) : ℕ := ∑ i ∈ Finset.range u, (k - d₀ i)

lemma boosterOff_def (k : ℕ) (d₀ : ℕ → ℕ) (u : ℕ) :
    boosterOff k d₀ u = ∑ i ∈ Finset.range u, (k - d₀ i) := by rfl

lemma boosterOff_succ (k : ℕ) (d₀ : ℕ → ℕ) (u : ℕ) :
    boosterOff k d₀ (u + 1) = boosterOff k d₀ u + (k - d₀ u) := by
  simp [boosterOff, Finset.sum_range_succ]

lemma boosterOff_mono (k : ℕ) (d₀ : ℕ → ℕ) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    boosterOff k d₀ u₁ ≤ boosterOff k d₀ u₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma existsUnique_booster_owner (k N₀ : ℕ) (d₀ : ℕ → ℕ) {b : ℕ}
    (hb : b < boosterOff k d₀ N₀) :
    ∃! u : ℕ, u < N₀ ∧ boosterOff k d₀ u ≤ b ∧ b < boosterOff k d₀ (u + 1) := by
  have hex : ∀ m : ℕ, b < boosterOff k d₀ m →
      ∃ u < m, boosterOff k d₀ u ≤ b ∧ b < boosterOff k d₀ (u + 1) := by
    intro m; induction m with
    | zero => simp [boosterOff]
    | succ m ih =>
      intro hm; by_cases hbm : b < boosterOff k d₀ m
      · obtain ⟨u, hu, h1, h2⟩ := ih hbm; exact ⟨u, by omega, h1, h2⟩
      · exact ⟨m, by omega, by omega, hm⟩
  obtain ⟨u, hu, h1, h2⟩ := hex N₀ hb
  refine ⟨u, ⟨hu, h1, h2⟩, fun u' ⟨_, h1', h2'⟩ ↦ ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := boosterOff_mono k d₀ (show u' + 1 ≤ u by omega); omega
  · have := boosterOff_mono k d₀ (show u + 1 ≤ u' by omega); omega

/-- Total number of vertices in the `k`-regularly boosted `3`-SAT hypergraph. -/
def boostedVerts (k N₀ : ℕ) (d₀ : ℕ → ℕ) : ℕ :=
  k * N₀ + boosterOff k d₀ N₀ * (3 * k - 1)

lemma boostedVerts_def (k N₀ : ℕ) (d₀ : ℕ → ℕ) :
    boostedVerts k N₀ d₀ = k * N₀ + boosterOff k d₀ N₀ * (3 * k - 1) := by rfl

/-- Ordered triple predicate for the `k`-regularly boosted `3`-SAT hypergraph. -/
def boostedOrdEdge (k : ℕ) (Φ : ThreeSATInstance) (a b c : ℕ) : Bool :=
  let N₀ := baseNumVerts Φ; let d₀ := baseDegree Φ
  let base := k * N₀; let W := 3 * k - 1; let N := boostedVerts k N₀ d₀
  (decide (a < b ∧ b < c ∧ c < base ∧ a / N₀ = b / N₀ ∧ b / N₀ = c / N₀) &&
    baseOrdEdge Φ (a % N₀) (b % N₀) (c % N₀)) ||
  decide (a < base ∧ base ≤ b ∧ b < c ∧ c < N ∧ (b - base) / W = (c - base) / W ∧
    boosterOff k d₀ (a % N₀) ≤ (b - base) / W ∧ (b - base) / W < boosterOff k d₀ (a % N₀ + 1) ∧
    (b - base) % W = (k - 1) + a / N₀ ∧ (c - base) % W = (2 * k - 1) + a / N₀) ||
  decide (base ≤ a ∧ a < b ∧ b < c ∧ c < N ∧
    (a - base) / W = (b - base) / W ∧ (b - base) / W = (c - base) / W ∧
    (a - base) % W < k - 1 ∧ k - 1 ≤ (b - base) % W ∧ (b - base) % W < 2 * k - 1 ∧
    (c - base) % W = (2 * k - 1) + (((b - base) % W - (k - 1)) + (a - base) % W + 1) % k)

lemma boostedOrdEdge_def (k : ℕ) (Φ : ThreeSATInstance) (a b c : ℕ) :
    boostedOrdEdge k Φ a b c =
      (let N₀ := baseNumVerts Φ; let d₀ := baseDegree Φ
       let base := k * N₀; let W := 3 * k - 1; let N := boostedVerts k N₀ d₀
       (decide (a < b ∧ b < c ∧ c < base ∧ a / N₀ = b / N₀ ∧ b / N₀ = c / N₀) &&
         baseOrdEdge Φ (a % N₀) (b % N₀) (c % N₀)) ||
       decide (a < base ∧ base ≤ b ∧ b < c ∧ c < N ∧ (b - base) / W = (c - base) / W ∧
         boosterOff k d₀ (a % N₀) ≤ (b - base) / W ∧
         (b - base) / W < boosterOff k d₀ (a % N₀ + 1) ∧
         (b - base) % W = (k - 1) + a / N₀ ∧ (c - base) % W = (2 * k - 1) + a / N₀) ||
       decide (base ≤ a ∧ a < b ∧ b < c ∧ c < N ∧
         (a - base) / W = (b - base) / W ∧ (b - base) / W = (c - base) / W ∧
         (a - base) % W < k - 1 ∧ k - 1 ≤ (b - base) % W ∧ (b - base) % W < 2 * k - 1 ∧
         (c - base) % W =
           (2 * k - 1) + (((b - base) % W - (k - 1)) + (a - base) % W + 1) % k)) := by rfl

private def locEquiv {k : ℕ} (hk : 3 ≤ k) : (Fin (k - 1) ⊕ Fin k ⊕ Fin k) ≃ Fin (3 * k - 1) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr (Sum.inl r) => ⟨(k - 1) + r.1, by omega⟩
    | Sum.inr (Sum.inr s) => ⟨(2 * k - 1) + s.1, by omega⟩
  invFun l :=
    if h1 : l.1 < k - 1 then Sum.inl ⟨l.1, h1⟩
    else if h2 : l.1 < 2 * k - 1 then Sum.inr (Sum.inl ⟨l.1 - (k - 1), by omega⟩)
    else Sum.inr (Sum.inr ⟨l.1 - (2 * k - 1), by omega⟩)
  left_inv x := by
    rcases x with i | (r | s) <;> dsimp only
    · rw [dite_eq_left i.2]
    · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
      omega
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv l := by
    dsimp only; split_ifs <;> apply Fin.ext <;> dsimp only <;> omega

private lemma locEquiv_inl_val {k : ℕ} (hk : 3 ≤ k) (i : Fin (k - 1)) :
    (locEquiv hk (Sum.inl i)).1 = i.1 := rfl

private lemma locEquiv_inr_inl_val {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    (locEquiv hk (Sum.inr (Sum.inl r))).1 = (k - 1) + r.1 := rfl

private lemma locEquiv_inr_inr_val {k : ℕ} (hk : 3 ≤ k) (s : Fin k) :
    (locEquiv hk (Sum.inr (Sum.inr s))).1 = (2 * k - 1) + s.1 := rfl

private lemma loc_bound_mul {M b W l : ℕ} (hb : b < M) (hl : l < W) :
    b * W + l < M * W := by
  have h1 : b * W + l < (b + 1) * W := by rw [Nat.add_one_mul]; omega
  exact h1.trans_le (Nat.mul_le_mul_right W hb)

private lemma sigma_boost_ext {V₀ : Type*} {d : V₀ → ℕ} {u₁ u₂ : V₀}
    {t₁ : Fin (d u₁)} {t₂ : Fin (d u₂)} (hu : u₁ = u₂) (ht : t₁.1 = t₂.1) :
    (⟨u₁, t₁⟩ : Σ u, Fin (d u)) = ⟨u₂, t₂⟩ := by
  subst hu; exact congrArg (Sigma.mk u₁) (Fin.ext ht)

private noncomputable def boostEquiv {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) :
    BoostVert k (baseSatHypergraph hm) ≃
      Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ)) :=
  let N₀ := baseNumVerts Φ; let d₀ := baseDegree Φ; let W := 3 * k - 1
  have hN₀ : 0 < N₀ := by dsimp [N₀]; rw [baseNumVerts_def]; omega
  have hW : 0 < W := by omega
  let hd (u : Fin N₀) : (baseSatHypergraph hm).degree u = d₀ u.1 := baseSatHypergraph_degree hm u
  { toFun
      | Sum.inl (r, u) => ⟨r.1 * N₀ + u.1, by
          have h1 : r.1 * N₀ + u.1 < k * N₀ := loc_bound_mul r.2 u.2
          change r.1 * N₀ + u.1 < boostedVerts k N₀ d₀
          rw [boostedVerts_def]; exact h1.trans_le (Nat.le_add_right _ _)⟩
      | Sum.inr (⟨u, t⟩, loc) =>
          ⟨k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (locEquiv hk loc).1, by
            have hb : boosterOff k d₀ u.1 + t.1 < boosterOff k d₀ N₀ :=
              (by rw [boosterOff_succ, ← hd u]; omega :
                boosterOff k d₀ u.1 + t.1 < boosterOff k d₀ (u.1 + 1)).trans_le
                (boosterOff_mono k d₀ u.2)
            have h2 := loc_bound_mul hb (locEquiv hk loc).2
            change k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (locEquiv hk loc).1 <
              boostedVerts k N₀ d₀
            rw [boostedVerts_def]
            change k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (locEquiv hk loc).1 <
              k * N₀ + boosterOff k d₀ N₀ * W
            have h3 : (boosterOff k d₀ u.1 + t.1) * W + (locEquiv hk loc).1 <
                boosterOff k d₀ N₀ * W := h2
            omega⟩
    invFun v :=
      if hv : v.1 < k * N₀ then
        Sum.inl (⟨v.1 / N₀, (Nat.div_lt_iff_lt_mul hN₀).mpr (Nat.mul_comm k N₀ ▸ hv)⟩,
          ⟨v.1 % N₀, Nat.mod_lt _ hN₀⟩)
      else
        let b := (v.1 - k * N₀) / W
        have hv2 : v.1 < k * N₀ + boosterOff k d₀ N₀ * W := by
          simpa only [boostedVerts_def] using v.2
        have hb : b < boosterOff k d₀ N₀ :=
          (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
        let hown := existsUnique_booster_owner k N₀ d₀ hb
        let u : Fin N₀ := ⟨hown.choose, hown.choose_spec.1.1⟩
        have ht : b - boosterOff k d₀ u.1 < k - (baseSatHypergraph hm).degree u := by
          have h1 := hown.choose_spec.1.2.1
          have h2 := hown.choose_spec.1.2.2; rw [boosterOff_succ] at h2
          have hdu : (baseSatHypergraph hm).degree u = d₀ u.1 := hd u
          dsimp only [u] at hdu ⊢; omega
        Sum.inr (⟨u, ⟨b - boosterOff k d₀ u.1, ht⟩⟩,
          (locEquiv hk).symm ⟨(v.1 - k * N₀) % W, Nat.mod_lt _ hW⟩)
    left_inv x := by
      rcases x with ⟨r, u⟩ | ⟨⟨u, t⟩, loc⟩
      · have hlt : r.1 * N₀ + u.1 < k * N₀ := loc_bound_mul r.2 u.2
        dsimp only; rw [dite_eq_left hlt]
        have hdm := div_mod_lin (i := r.1) u.2
        exact congrArg Sum.inl (Prod.ext (Fin.ext hdm.1) (Fin.ext hdm.2))
      · dsimp only; rw [dite_eq_right (by omega)]
        set b := boosterOff k d₀ u.1 + t.1
        have hdm := div_mod_lin (i := b) (locEquiv hk loc).2
        have hsub : k * N₀ + b * W + (locEquiv hk loc).1 - k * N₀ =
            b * W + (locEquiv hk loc).1 := by omega
        have hb : b < boosterOff k d₀ N₀ :=
          (by rw [boosterOff_succ, ← hd u]; omega : b < boosterOff k d₀ (u.1 + 1)).trans_le
            (boosterOff_mono k d₀ u.2)
        have hb' : (k * N₀ + b * W + (locEquiv hk loc).1 - k * N₀) / W < boosterOff k d₀ N₀ := by
          rw [hsub, hdm.1]; exact hb
        have hchoose : (existsUnique_booster_owner k N₀ d₀ hb').choose = u.1 :=
          ((existsUnique_booster_owner k N₀ d₀ hb').choose_spec.2 u.1
            ⟨u.2, by rw [hsub, hdm.1]; omega,
              by rw [hsub, hdm.1, boosterOff_succ, ← hd u]; omega⟩).symm
        apply congrArg Sum.inr; apply Prod.ext
        · refine sigma_boost_ext (d := fun v : Fin N₀ ↦ k - (baseSatHypergraph hm).degree v)
            (u₁ := ⟨(existsUnique_booster_owner k N₀ d₀ hb').choose,
              (existsUnique_booster_owner k N₀ d₀ hb').choose_spec.1.1⟩)
            (u₂ := u) (Fin.ext hchoose) ?_
          have hq : (k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (locEquiv hk loc).1 - k * N₀) / W =
              boosterOff k d₀ u.1 + t.1 := by
            change (k * N₀ + b * W + (locEquiv hk loc).1 - k * N₀) / W = b
            rw [hsub, hdm.1]
          have hc' : boosterOff k d₀
              ((existsUnique_booster_owner k N₀ d₀ hb').choose) = boosterOff k d₀ u.1 :=
            congrArg (boosterOff k d₀) hchoose
          dsimp only; rw [congrArg₂ (· - ·) hq hc']; omega
        · have hmod :
              (k * N₀ + b * W + (locEquiv hk loc).1 - k * N₀) % W = (locEquiv hk loc).1 := by
            rw [hsub, hdm.2]
          have hfin : (⟨(k * N₀ + b * W + (locEquiv hk loc).1 - k * N₀) % W,
              Nat.mod_lt _ hW⟩ : Fin W) = locEquiv hk loc := Fin.ext hmod
          rw [hfin]
          exact (locEquiv hk).symm_apply_apply loc
    right_inv v := by
      dsimp only; split_ifs with hv
      · apply Fin.ext; dsimp only
        have := Nat.div_add_mod v.1 N₀
        rw [Nat.mul_comm N₀] at this; exact this
      · apply Fin.ext; dsimp only
        rw [(locEquiv hk).apply_symm_apply]
        have hv2 : v.1 < k * N₀ + boosterOff k d₀ N₀ * W := by
          simpa only [boostedVerts_def] using v.2
        have hb : (v.1 - k * N₀) / W < boosterOff k d₀ N₀ :=
          (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
        have h1 := (existsUnique_booster_owner k N₀ d₀ hb).choose_spec.1.2.1
        set q := (v.1 - k * N₀) / W
        set u0 := (existsUnique_booster_owner k N₀ d₀ hb).choose
        have hq_eq : boosterOff k d₀ u0 + (q - boosterOff k d₀ u0) = q := by omega
        have h2 := Nat.div_add_mod (v.1 - k * N₀) W
        rw [Nat.mul_comm W] at h2
        calc
          k * N₀ + (boosterOff k d₀ u0 + (q - boosterOff k d₀ u0)) * W + (v.1 - k * N₀) % W
              = k * N₀ + (q * W + (v.1 - k * N₀) % W) := by rw [hq_eq, Nat.add_assoc]
          _ = v.1 := by rw [h2]; omega }

private lemma boostEquiv_inl_val {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) (r : Fin k) (u : Fin (baseNumVerts Φ)) :
    (boostEquiv hk hm (Sum.inl (r, u))).1 = r.1 * baseNumVerts Φ + u.1 := by
  dsimp [boostEquiv]

private lemma boostEquiv_inr_val {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) (u : Fin (baseNumVerts Φ))
    (t : Fin (k - (baseSatHypergraph hm).degree u)) (loc : Fin (k - 1) ⊕ Fin k ⊕ Fin k) :
    (boostEquiv hk hm (Sum.inr (⟨u, t⟩, loc))).1 =
      k * baseNumVerts Φ + (boosterOff k (baseDegree Φ) u.1 + t.1) * (3 * k - 1) +
        (locEquiv hk loc).1 := by
  dsimp [boostEquiv]

/-- The `k`-regularly boosted `3`-SAT hypergraph on
`Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ))` (for `k ≥ 3` and `0 < Φ.clauses.length`). -/
noncomputable def boostedSatHypergraph {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) :
    TauCeti.UniformHypergraph 3 (Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ))) :=
  (boostH hk (baseSatHypergraph hm)).mapEquiv (boostEquiv hk hm)

/-- Every vertex of `boostedSatHypergraph hk hm` has exact degree `k`. -/
theorem boostedSatHypergraph_degree {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) (v : Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ))) :
    (boostedSatHypergraph hk hm).degree v = k := by
  rw [boostedSatHypergraph, degree_mapEquiv]
  exact boostH_degree hk (baseSatHypergraph hm)
    (fun u ↦ by rw [baseSatHypergraph_degree hm u]; exact (baseDegree_bounds Φ _).2.trans hk) _

/-- Equisatisfiability: `boostedSatHypergraph hk hm` has a `1`-in-`3`-colouring iff
`Φ ∈ threeSATLanguage`. -/
theorem boostedSatHypergraph_hasOneInThreeColoring_iff {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) :
    HasOneInThreeColoring (boostedSatHypergraph hk hm) ↔ Φ ∈ threeSATLanguage := by
  rw [boostedSatHypergraph, hasOneInThreeColoring_mapEquiv_iff,
    boostH_hasOneInThreeColoring_iff hk, baseSatHypergraph_hasOneInThreeColoring_iff hm]

/-- Closed-form polynomial-time triple membership characterization of `boostedSatHypergraph`. -/
theorem boostedSatHypergraph_triple_mem_iff {k : ℕ} (hk : 3 ≤ k) {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length)
    (a b c : Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ))) :
    ({a, b, c} : Finset _) ∈ (boostedSatHypergraph hk hm).edges ↔
      symOrdPred (boostedOrdEdge k Φ) a.1 b.1 c.1 = true := by
  let N₀ := baseNumVerts Φ; let d₀ := baseDegree Φ; let W := 3 * k - 1
  have hN₀ : 0 < N₀ := by dsimp [N₀]; rw [baseNumVerts_def]; omega
  have hW : 0 < W := by omega
  have hmem : ∀ e : Finset (Fin (boostedVerts k N₀ d₀)),
      e ∈ (boostedSatHypergraph hk hm).edges ↔
        ∃ x y z : Fin (boostedVerts k N₀ d₀), boostedOrdEdge k Φ x.1 y.1 z.1 = true ∧
          e = {x, y, z} := by
    intro e
    rw [boostedSatHypergraph, TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff]
    constructor
    · intro he
      simp only [boostH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and] at he
      have hmap (u₁ u₂ u₃ : BoostVert k (baseSatHypergraph hm))
          (h : e.map (boostEquiv hk hm).symm.toEmbedding = {u₁, u₂, u₃}) :
          e = {boostEquiv hk hm u₁, boostEquiv hk hm u₂, boostEquiv hk hm u₃} := by
        ext v; have := congrArg ((boostEquiv hk hm).symm v ∈ ·) h
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert,
          Finset.mem_singleton] at this ⊢
        simpa [Equiv.symm_apply_eq] using this
      rcases he with (⟨r, e₀, he₀, h⟩ | ⟨⟨⟨u, t⟩, r⟩, h⟩) | ⟨⟨⟨u, t⟩, i, r⟩, h⟩
      · obtain ⟨u₁, u₂, u₃, _, _, _, rfl⟩ :=
          Finset.card_eq_three.mp ((baseSatHypergraph hm).edge_card e₀ he₀)
        have htri := (baseSatHypergraph_triple_mem_iff hm u₁ u₂ u₃).mp he₀
        have hord_ex : ∃ p₁ p₂ p₃ : Fin N₀, baseOrdEdge Φ p₁.1 p₂.1 p₃.1 = true ∧
            ({u₁, u₂, u₃} : Finset (Fin N₀)) = {p₁, p₂, p₃} := by
          rw [symOrdPred_def] at htri
          simp only [Bool.or_eq_true] at htri
          rcases htri with (((((hp | hp) | hp) | hp) | hp) | hp)
          · exact ⟨_, _, _, hp, rfl⟩
          · exact ⟨_, _, _, hp, by ext x; simp; tauto⟩
          · exact ⟨_, _, _, hp, by ext x; simp; tauto⟩
          · exact ⟨_, _, _, hp, by ext x; simp; tauto⟩
          · exact ⟨_, _, _, hp, by ext x; simp; tauto⟩
          · exact ⟨_, _, _, hp, by ext x; simp; tauto⟩
        obtain ⟨p₁, p₂, p₃, hp, hpeq⟩ := hord_ex
        have hplt : p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 := by
          have hp' := hp
          rw [baseOrdEdge_def] at hp'
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hp'
          rcases hp' with ((hh | hh) | hh) | hh <;> omega
        refine ⟨boostEquiv hk hm (Sum.inl (r, p₁)),
          boostEquiv hk hm (Sum.inl (r, p₂)),
          boostEquiv hk hm (Sum.inl (r, p₃)), ?_, ?_⟩
        · have dm1 := div_mod_lin (i := r.1) p₁.2
          have dm2 := div_mod_lin (i := r.1) p₂.2
          have dm3 := div_mod_lin (i := r.1) p₃.2
          have hlt3 : r.1 * N₀ + p₃.1 < k * N₀ := loc_bound_mul r.2 p₃.2
          rw [boostedOrdEdge_def]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; left
          rw [boostEquiv_inl_val, boostEquiv_inl_val, boostEquiv_inl_val]
          dsimp only [N₀] at dm1 dm2 dm3 ⊢
          rw [dm1.1, dm2.1, dm3.1, dm1.2, dm2.2, dm3.2]
          exact ⟨⟨by omega, by omega, hlt3, rfl, rfl⟩, hp⟩
        · have heq' : e.map (boostEquiv hk hm).symm.toEmbedding =
              {Sum.inl (r, p₁), Sum.inl (r, p₂), Sum.inl (r, p₃)} := by
            rw [← h, hpeq]; simp
          exact hmap _ _ _ heq'
      · refine ⟨boostEquiv hk hm (Sum.inl (r, u)),
          boostEquiv hk hm (Sum.inr (⟨u, t⟩, Sum.inr (Sum.inl r))),
          boostEquiv hk hm (Sum.inr (⟨u, t⟩, Sum.inr (Sum.inr r))), ?_, hmap _ _ _ h.symm⟩
        have dm0 := div_mod_lin (i := r.1) u.2
        have dm1 := div_mod_lin (i := boosterOff k d₀ u.1 + t.1) (s := k - 1 + r.1)
          (show k - 1 + r.1 < W by dsimp [W]; omega)
        have dm2 := div_mod_lin (i := boosterOff k d₀ u.1 + t.1) (s := 2 * k - 1 + r.1)
          (show 2 * k - 1 + r.1 < W by dsimp [W]; omega)
        have hru : r.1 * N₀ + u.1 < k * N₀ := loc_bound_mul r.2 u.2
        have hltz := (boostEquiv hk hm (Sum.inr (⟨u, t⟩, Sum.inr (Sum.inr r)))).2
        have hd := baseSatHypergraph_degree hm u
        rw [boostedOrdEdge_def]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; right
        rw [boostEquiv_inl_val, boostEquiv_inr_val, boostEquiv_inr_val,
          locEquiv_inr_inl_val, locEquiv_inr_inr_val]
        have hltz' : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (2 * k - 1 + r.1) <
            boostedVerts k N₀ d₀ := by
          simpa [boostEquiv_inr_val, locEquiv_inr_inr_val] using hltz
        have hsub1 : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (k - 1 + r.1) - k * N₀ =
            (boosterOff k d₀ u.1 + t.1) * W + (k - 1 + r.1) := by omega
        have hsub2 : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (2 * k - 1 + r.1) - k * N₀ =
            (boosterOff k d₀ u.1 + t.1) * W + (2 * k - 1 + r.1) := by omega
        dsimp only [N₀, d₀, W] at dm0 dm1 dm2 hsub1 hsub2 hltz' ⊢
        rw [hsub1, hsub2, dm0.1, dm0.2, dm1.1, dm1.2, dm2.1, dm2.2]
        refine ⟨hru, by omega, by omega, hltz', rfl, by omega,
          by rw [boosterOff_succ, ← hd]; omega, rfl, rfl⟩
      · refine ⟨boostEquiv hk hm (Sum.inr (⟨u, t⟩, Sum.inl i)),
          boostEquiv hk hm (Sum.inr (⟨u, t⟩, Sum.inr (Sum.inl r))),
          boostEquiv hk hm (Sum.inr (⟨u, t⟩,
            Sum.inr (Sum.inr ⟨(r.1 + i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))),
          ?_, hmap _ _ _ h.symm⟩
        have hm' := Nat.mod_lt (r.1 + i.1 + 1) (by omega : 0 < k)
        have dm0 := div_mod_lin (i := boosterOff k d₀ u.1 + t.1) (s := i.1)
          (show i.1 < W by dsimp [W]; omega)
        have dm1 := div_mod_lin (i := boosterOff k d₀ u.1 + t.1) (s := k - 1 + r.1)
          (show k - 1 + r.1 < W by dsimp [W]; omega)
        have dm2 := div_mod_lin (i := boosterOff k d₀ u.1 + t.1)
          (s := 2 * k - 1 + (r.1 + i.1 + 1) % k)
          (show 2 * k - 1 + (r.1 + i.1 + 1) % k < W by dsimp [W]; omega)
        have hltz := (boostEquiv hk hm (Sum.inr (⟨u, t⟩,
          Sum.inr (Sum.inr ⟨(r.1 + i.1 + 1) % k, hm'⟩)))).2
        rw [boostedOrdEdge_def]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [boostEquiv_inr_val, boostEquiv_inr_val, boostEquiv_inr_val,
          locEquiv_inl_val, locEquiv_inr_inl_val, locEquiv_inr_inr_val]
        have hltz' : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W +
            (2 * k - 1 + (r.1 + i.1 + 1) % k) < boostedVerts k N₀ d₀ := by
          simpa [boostEquiv_inr_val, locEquiv_inr_inr_val] using hltz
        have hs0 : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + i.1 - k * N₀ =
            (boosterOff k d₀ u.1 + t.1) * W + i.1 := by omega
        have hs1 : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (k - 1 + r.1) - k * N₀ =
            (boosterOff k d₀ u.1 + t.1) * W + (k - 1 + r.1) := by omega
        have hs2 : k * N₀ + (boosterOff k d₀ u.1 + t.1) * W +
            (2 * k - 1 + (r.1 + i.1 + 1) % k) - k * N₀ =
            (boosterOff k d₀ u.1 + t.1) * W + (2 * k - 1 + (r.1 + i.1 + 1) % k) := by omega
        dsimp only [N₀, d₀, W] at dm0 dm1 dm2 hs0 hs1 hs2 hltz' ⊢
        rw [hs0, hs1, hs2, dm0.1, dm0.2, dm1.1, dm1.2, dm2.1, dm2.2]
        refine ⟨by omega, by omega, by omega, hltz', rfl, rfl, i.2, by omega, by omega, ?_⟩
        rw [show k - 1 + r.1 - (k - 1) = r.1 by omega]
    · rintro ⟨x, y, z, hord, rfl⟩
      rw [boostedOrdEdge_def] at hord
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hord
      have hmap : ({x, y, z} : Finset _).map (boostEquiv hk hm).symm.toEmbedding =
          {(boostEquiv hk hm).symm x, (boostEquiv hk hm).symm y, (boostEquiv hk hm).symm z} := by
        ext v; simp
      rw [hmap]
      simp only [boostH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      have hsym_eq {u : BoostVert k (baseSatHypergraph hm)} {w : Fin (boostedVerts k N₀ d₀)}
          (hw : w.1 = (boostEquiv hk hm u).1) : (boostEquiv hk hm).symm w = u := by
        rw [← (boostEquiv hk hm).symm_apply_apply u]; exact congrArg _ (Fin.ext hw)
      rcases hord with (⟨h1, hP⟩ | h2) | h3
      · left; left
        rcases h1 with ⟨hxy, hyz, hzc, hq1, hq2⟩
        have hxlt : x.1 < k * N₀ := by change _ < k * baseNumVerts Φ; omega
        have hylt : y.1 < k * N₀ := by change _ < k * baseNumVerts Φ; omega
        have hzlt : z.1 < k * N₀ := by change _ < k * baseNumVerts Φ; omega
        let r : Fin k := ⟨x.1 / N₀,
          (Nat.div_lt_iff_lt_mul hN₀).mpr (Nat.mul_comm k N₀ ▸ hxlt)⟩
        let p₁ : Fin N₀ := ⟨x.1 % N₀, Nat.mod_lt _ hN₀⟩
        let p₂ : Fin N₀ := ⟨y.1 % N₀, Nat.mod_lt _ hN₀⟩
        let p₃ : Fin N₀ := ⟨z.1 % N₀, Nat.mod_lt _ hN₀⟩
        have he₀ : ({p₁, p₂, p₃} : Finset (Fin N₀)) ∈ (baseSatHypergraph hm).edges := by
          rw [baseSatHypergraph_triple_mem_iff hm p₁ p₂ p₃, symOrdPred_def]
          simp only [Bool.or_eq_true]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hP))))
        have hdx := Nat.div_add_mod x.1 N₀; rw [Nat.mul_comm N₀] at hdx
        have hdy := Nat.div_add_mod y.1 N₀; rw [Nat.mul_comm N₀] at hdy
        have hdz := Nat.div_add_mod z.1 N₀; rw [Nat.mul_comm N₀] at hdz
        refine ⟨r, {p₁, p₂, p₃}, he₀, ?_⟩
        rw [hsym_eq (u := Sum.inl (r, p₁)) (by rw [boostEquiv_inl_val]; exact hdx.symm),
          hsym_eq (u := Sum.inl (r, p₂)) (by
            rw [boostEquiv_inl_val]; dsimp only [r, p₂]; change _ = x.1 / N₀ * N₀ + y.1 % N₀
            rw [show x.1 / N₀ = y.1 / N₀ from hq1]; exact hdy.symm),
          hsym_eq (u := Sum.inl (r, p₃)) (by
            rw [boostEquiv_inl_val]; dsimp only [r, p₃]; change _ = x.1 / N₀ * N₀ + z.1 % N₀
            rw [show x.1 / N₀ = z.1 / N₀ from hq1.trans hq2]; exact hdz.symm)]
        ext v; simp
      · left; right
        rcases h2 with ⟨hx, hyb, hyz, hzN, hyzW, hlo, hhi, hyr, hzr⟩
        have hx' : x.1 < k * N₀ := hx
        let r : Fin k := ⟨x.1 / N₀,
          (Nat.div_lt_iff_lt_mul hN₀).mpr (Nat.mul_comm k N₀ ▸ hx')⟩
        let u : Fin N₀ := ⟨x.1 % N₀, Nat.mod_lt _ hN₀⟩
        have hdu : (baseSatHypergraph hm).degree u = d₀ u.1 := baseSatHypergraph_degree hm u
        let t : Fin (k - (baseSatHypergraph hm).degree u) :=
          ⟨(y.1 - k * N₀) / W - boosterOff k d₀ u.1, by
            have hlo' : boosterOff k d₀ u.1 ≤ (y.1 - k * N₀) / W := hlo
            have hhi' : (y.1 - k * N₀) / W < boosterOff k d₀ (u.1 + 1) := hhi
            rw [boosterOff_succ, ← hdu] at hhi'
            omega⟩
        have hdx := Nat.div_add_mod x.1 N₀; rw [Nat.mul_comm N₀] at hdx
        have hdy := Nat.div_add_mod (y.1 - k * N₀) W; rw [Nat.mul_comm W] at hdy
        have hdz := Nat.div_add_mod (z.1 - k * N₀) W; rw [Nat.mul_comm W] at hdz
        have hyq : boosterOff k d₀ u.1 + t.1 = (y.1 - k * N₀) / W := by
          have hlo' : boosterOff k d₀ u.1 ≤ (y.1 - k * N₀) / W := hlo
          dsimp only [t]; omega
        have hz_eq : (z.1 - k * N₀) / W = (y.1 - k * N₀) / W := hyzW.symm
        refine ⟨(⟨u, t⟩, r), ?_⟩
        rw [hsym_eq (u := Sum.inl (r, u)) (by rw [boostEquiv_inl_val]; exact hdx.symm),
          hsym_eq (u := Sum.inr (⟨u, t⟩, Sum.inr (Sum.inl r))) (by
            rw [boostEquiv_inr_val, locEquiv_inr_inl_val]
            change y.1 = k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (k - 1 + r.1)
            have hyr' : (y.1 - k * N₀) % W = k - 1 + r.1 := hyr
            have hyb' : k * N₀ ≤ y.1 := hyb
            rw [hyq, ← hyr']
            omega),
          hsym_eq (u := Sum.inr (⟨u, t⟩, Sum.inr (Sum.inr r))) (by
            rw [boostEquiv_inr_val, locEquiv_inr_inr_val]
            change z.1 = k * N₀ + (boosterOff k d₀ u.1 + t.1) * W + (2 * k - 1 + r.1)
            have hzr' : (z.1 - k * N₀) % W = 2 * k - 1 + r.1 := hzr
            have hyb' : k * N₀ ≤ y.1 := hyb
            have hz' : k * N₀ ≤ z.1 := by omega
            rw [hyq, ← hz_eq, ← hzr']
            omega)]
        rfl
      · right
        rcases h3 with ⟨hax, hxy, hyz, hzN, hxyW, hyzW, hxlo, hylo, hyhi, hzrem⟩
        have hzN' : z.1 < k * N₀ + boosterOff k d₀ N₀ * W := by
          simpa only [boostedVerts_def] using hzN
        have hb : (x.1 - k * N₀) / W < boosterOff k d₀ N₀ :=
          (Nat.div_lt_iff_lt_mul hW).mpr (by have hax' : k * N₀ ≤ x.1 := hax; omega)
        let hown := existsUnique_booster_owner k N₀ d₀ hb
        let u : Fin N₀ := ⟨hown.choose, hown.choose_spec.1.1⟩
        have hdu : (baseSatHypergraph hm).degree u = d₀ u.1 := baseSatHypergraph_degree hm u
        have h1own : boosterOff k d₀ u.1 ≤ (x.1 - k * N₀) / W := hown.choose_spec.1.2.1
        have h2own : (x.1 - k * N₀) / W < boosterOff k d₀ u.1 + (k - d₀ u.1) := by
          have := hown.choose_spec.1.2.2
          rw [boosterOff_succ] at this
          exact this
        let b : Σ u' : Fin N₀, Fin (k - (baseSatHypergraph hm).degree u') :=
          ⟨u, ⟨(x.1 - k * N₀) / W - boosterOff k d₀ u.1, by omega⟩⟩
        let i : Fin (k - 1) := ⟨(x.1 - k * N₀) % W, hxlo⟩
        let r : Fin k := ⟨(y.1 - k * N₀) % W - (k - 1), by
          have hylo' : k - 1 ≤ (y.1 - k * N₀) % W := hylo
          have hyhi' : (y.1 - k * N₀) % W < 2 * k - 1 := hyhi
          omega⟩
        have hbq : boosterOff k d₀ u.1 + b.2.1 = (x.1 - k * N₀) / W := by
          dsimp only [b]; omega
        have hdx := Nat.div_add_mod (x.1 - k * N₀) W; rw [Nat.mul_comm W] at hdx
        have hdy := Nat.div_add_mod (y.1 - k * N₀) W; rw [Nat.mul_comm W] at hdy
        have hdz := Nat.div_add_mod (z.1 - k * N₀) W; rw [Nat.mul_comm W] at hdz
        refine ⟨(b, i, r), ?_⟩
        rw [hsym_eq (u := Sum.inr (b, Sum.inl i)) (by
            rw [boostEquiv_inr_val, locEquiv_inl_val]
            change x.1 = k * N₀ + (boosterOff k d₀ u.1 + b.2.1) * W + i.1
            rw [hbq]
            have hax' : k * N₀ ≤ x.1 := hax
            dsimp only [i]; omega),
          hsym_eq (u := Sum.inr (b, Sum.inr (Sum.inl r))) (by
            rw [boostEquiv_inr_val, locEquiv_inr_inl_val]
            change y.1 = k * N₀ + (boosterOff k d₀ u.1 + b.2.1) * W + (k - 1 + r.1)
            rw [hbq, show (x.1 - k * N₀) / W = (y.1 - k * N₀) / W from hxyW]
            have hylo' : k - 1 ≤ (y.1 - k * N₀) % W := hylo
            have hy' : k * N₀ ≤ y.1 := by omega
            dsimp only [r]; omega),
          hsym_eq (u := Sum.inr (b, Sum.inr (Sum.inr
              ⟨(r.1 + i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))) (by
            rw [boostEquiv_inr_val, locEquiv_inr_inr_val]
            change z.1 = k * N₀ + (boosterOff k d₀ u.1 + b.2.1) * W +
              (2 * k - 1 + (r.1 + i.1 + 1) % k)
            have hzrem' : (z.1 - k * N₀) % W = 2 * k - 1 + (r.1 + i.1 + 1) % k := hzrem
            have hxzW : (x.1 - k * N₀) / W = (z.1 - k * N₀) / W := hxyW.trans hyzW
            have hz' : k * N₀ ≤ z.1 := by omega
            rw [hbq, hxzW, ← hzrem']
            omega)]
        rfl
  rw [hmem, symOrdPred_def]; simp only [Bool.or_eq_true]
  constructor
  · rintro ⟨x, y, z, hord, heq⟩
    have hlt : x.1 < y.1 ∧ y.1 < z.1 := by
      simp only [boostedOrdEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hord
      rcases hord with (⟨h, _⟩ | h) | h <;> omega
    have hm' : ∀ u, u ∈ ({a, b, c} : Finset _) ↔ u ∈ ({x, y, z} : Finset _) := fun u ↦ by rw [heq]
    have hx := (hm' x).mpr (by simp)
    have hy := (hm' y).mpr (by simp)
    have hz := (hm' z).mpr (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> first | omega | simp [hord]
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨a, b, c, h, rfl⟩
    · exact ⟨a, c, b, h, by ext u; simp; tauto⟩
    · exact ⟨b, a, c, h, by ext u; simp; tauto⟩
    · exact ⟨b, c, a, h, by ext u; simp; tauto⟩
    · exact ⟨c, a, b, h, by ext u; simp; tauto⟩
    · exact ⟨c, b, a, h, by ext u; simp; tauto⟩

end Papers.arxiv_2311_09042
