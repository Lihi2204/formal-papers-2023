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

public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2311_09042.FactorVariants

/-!
# Base Bounded-Degree $3$-SAT Hypergraph Gadget $H_0(\Phi)$

Constructs the bounded-degree `3`-uniform hypergraph gadget `baseSatHypergraph` ($H_0(\Phi)$) for
canonical `3`-SAT (`Computability.ThreeSATInstance`), together with `TauCeti.UniformHypergraph`
isomorphism transport lemmas, concrete yes/no witnesses ($K_4^{(3)}$ from Figure 2 and the
$k$-regular tripartite hypergraph), and closed-form polynomial-time degree and triple-membership
formulas for Section 3 of Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`).

## Main declarations

- `Papers.arxiv_2311_09042.exactlyOneTrue`, `Papers.arxiv_2311_09042.symOrdPred`,
  `Papers.arxiv_2311_09042.card_filter_triple_eq_one_iff`,
  `Papers.arxiv_2311_09042.degree_mapEquiv`,
  `Papers.arxiv_2311_09042.hasOneInThreeColoring_mapEquiv_iff`: colouring and isomorphism
  transport lemmas for `TauCeti.UniformHypergraph 3`.
- `Papers.arxiv_2311_09042.complete_fin4_degree`,
  `Papers.arxiv_2311_09042.not_hasOneInThreeColoring_complete_fin4`,
  `Papers.arxiv_2311_09042.tripartiteHypergraph`,
  `Papers.arxiv_2311_09042.tripartiteHypergraph_degree`,
  `Papers.arxiv_2311_09042.tripartiteHypergraph_hasOneInThreeColoring`: negative $K_4^{(3)}$ and
  positive $k$-regular tripartite witnesses.
- `Papers.arxiv_2311_09042.baseSatHypergraph`, `Papers.arxiv_2311_09042.baseDegree`,
  `Papers.arxiv_2311_09042.baseOrdEdge`, `Papers.arxiv_2311_09042.baseSatHypergraph_degree`,
  `Papers.arxiv_2311_09042.baseSatHypergraph_hasOneInThreeColoring_iff`,
  `Papers.arxiv_2311_09042.baseSatHypergraph_triple_mem_iff`: `Fin`-indexed bounded-degree
  (`d₀ ∈ {1, 2, 3}`) `3`-SAT hypergraph equisatisfiable with `Φ ∈ threeSATLanguage`.

## Source correspondence

- Section 3: $3$-uniform hypergraph $1$-in-$3$-colouring gadgets and the
  $K_4^{(3)}$ example in Figure 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open Finset Computability

/-! ### Section 1: Colouring, Isomorphism Transport, and Witnesses -/

/-- Boolean predicate holding iff exactly one of `b₁, b₂, b₃` is `true`. -/
def exactlyOneTrue (b₁ b₂ b₃ : Bool) : Bool :=
  (b₁ && !b₂ && !b₃) || (!b₁ && b₂ && !b₃) || (!b₁ && !b₂ && b₃)

lemma exactlyOneTrue_def (b₁ b₂ b₃ : Bool) :
    exactlyOneTrue b₁ b₂ b₃ =
      ((b₁ && !b₂ && !b₃) || (!b₁ && b₂ && !b₃) || (!b₁ && !b₂ && b₃)) := by rfl

/-- Symmetrization of a strictly ordered triple predicate `P` over all six permutations. -/
def symOrdPred (P : ℕ → ℕ → ℕ → Bool) (a b c : ℕ) : Bool :=
  P a b c || P a c b || P b a c || P b c a || P c a b || P c b a

lemma symOrdPred_def (P : ℕ → ℕ → ℕ → Bool) (a b c : ℕ) :
    symOrdPred P a b c =
      (P a b c || P a c b || P b a c || P b c a || P c a b || P c b a) := by rfl

/-- For pairwise distinct `a, b, c`, filtering `{a, b, c}` by `φ` has cardinality `1` iff
`exactlyOneTrue (φ a) (φ b) (φ c) = true`. -/
theorem card_filter_triple_eq_one_iff {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (φ : V → Bool) :
    (({a, b, c} : Finset V).filter fun v ↦ φ v).card = 1 ↔
      exactlyOneTrue (φ a) (φ b) (φ c) = true := by
  have h1 : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset V) := by simp [hbc]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  cases ha : φ a <;> cases hb : φ b <;> cases hc : φ c <;>
    simp [exactlyOneTrue, hab, hac, h1, h2]

/-- Three pairwise distinct elements form a `Finset` of cardinality `3`. -/
lemma card_triple_of_ne {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- Transport of vertex degree along `TauCeti.UniformHypergraph.mapEquiv`. -/
theorem degree_mapEquiv {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V] (e : U ≃ V)
    (H : TauCeti.UniformHypergraph r U) (v : V) :
    (H.mapEquiv e).degree v = H.degree (e.symm v) := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.degree_def,
    TauCeti.UniformHypergraph.incEdges_def, TauCeti.UniformHypergraph.incEdges_def]
  refine Finset.card_bij (fun f _ ↦ f.map e.symm.toEmbedding) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfE, hvf⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨(TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff).mp hfE,
      Finset.mem_map.mpr ⟨v, hvf, rfl⟩⟩
  · intro f₁ _ f₂ _ h
    ext x; have hx := congrArg (e.symm x ∈ ·) h
    simpa [Finset.mem_map] using hx
  · intro f hf
    obtain ⟨hfE, hvf⟩ := Finset.mem_filter.mp hf
    refine ⟨f.map e.toEmbedding, Finset.mem_filter.mpr
      ⟨(TauCeti.UniformHypergraph.map_mem_mapEquiv_edges_iff).mpr hfE,
        Finset.mem_map.mpr ⟨e.symm v, hvf, by simp⟩⟩, by ext x; simp⟩

/-- Transport of `HasOneInThreeColoring` along `TauCeti.UniformHypergraph.mapEquiv`. -/
theorem hasOneInThreeColoring_mapEquiv_iff {U V : Type*} (e : U ≃ V)
    (H : TauCeti.UniformHypergraph 3 U) :
    HasOneInThreeColoring (H.mapEquiv e) ↔ HasOneInThreeColoring H := by
  simp only [hasOneInThreeColoring_def, isOneInThreeColoring_def]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ∘ e, fun f hf ↦ ?_⟩
    have h1 := hφ (f.map e.toEmbedding)
      ((TauCeti.UniformHypergraph.map_mem_mapEquiv_edges_iff).mpr hf)
    rwa [Finset.filter_map, Finset.card_map] at h1
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ∘ e.symm, fun f hf ↦ ?_⟩
    have h1 := hφ (f.map e.symm.toEmbedding)
      ((TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff).mp hf)
    rwa [Finset.filter_map, Finset.card_map] at h1

lemma div_mod_lin {S i s : ℕ} (hs : s < S) :
    (i * S + s) / S = i ∧ (i * S + s) % S = s := by
  have hS : 0 < S := by omega
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hs, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]⟩

/-- Every vertex in the complete `3`-uniform hypergraph on `Fin 4` has degree `3`. -/
theorem complete_fin4_degree (v : Fin 4) :
    (TauCeti.UniformHypergraph.complete 3 (Fin 4)).degree v = 3 := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
  have heq : (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges =
      (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
    ext e; simp [TauCeti.UniformHypergraph.mem_edges_complete]
  rw [heq]; fin_cases v <;> decide

/-- Figure 2 (`fig:GHc`): the complete `3`-uniform hypergraph on `4` vertices has no
`1`-in-`3`-colouring. -/
theorem not_hasOneInThreeColoring_complete_fin4 :
    ¬ HasOneInThreeColoring (TauCeti.UniformHypergraph.complete 3 (Fin 4)) := by
  rw [hasOneInThreeColoring_def]; rintro ⟨φ, hφ⟩; rw [isOneInThreeColoring_def] at hφ
  have h012 := hφ {0, 1, 2} (by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide)
  have h013 := hφ {0, 1, 3} (by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide)
  have h023 := hφ {0, 2, 3} (by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide)
  have h123 := hφ {1, 2, 3} (by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide)
  rw [card_filter_triple_eq_one_iff (by decide) (by decide) (by decide)] at h012 h013 h023 h123
  cases h0 : φ 0 <;> cases h1 : φ 1 <;> cases h2 : φ 2 <;> cases h3 : φ 3 <;>
    simp_all [exactlyOneTrue]

private def triEdge {k : ℕ} (hk : 1 ≤ k) (i r : Fin k) : Finset (Fin 3 × Fin k) :=
  {(0, i), (1, r), (2, ⟨(r.1 + i.1) % k, Nat.mod_lt _ hk⟩)}

private lemma triEdge_inj {k : ℕ} (hk : 1 ≤ k) {p₁ p₂ : Fin k × Fin k}
    (h : triEdge hk p₁.1 p₁.2 = triEdge hk p₂.1 p₂.2) : p₁ = p₂ := by
  have h0 : (0, p₁.1) ∈ triEdge hk p₂.1 p₂.2 := by rw [← h]; simp [triEdge]
  have h1 : (1, p₁.2) ∈ triEdge hk p₂.1 p₂.2 := by rw [← h]; simp [triEdge]
  simp only [triEdge, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    false_and, or_false, false_or, true_and] at h0 h1
  exact Prod.ext h0 h1

private lemma prod_fin3_ne {k : ℕ} {a b : Fin 3} (hab : a ≠ b) (x y : Fin k) :
    (a, x) ≠ (b, y) := fun h ↦ hab (congrArg Prod.fst h)

private def triH {k : ℕ} (hk : 1 ≤ k) : TauCeti.UniformHypergraph 3 (Fin 3 × Fin k) where
  edges := (Finset.univ : Finset (Fin k × Fin k)).image fun p ↦ triEdge hk p.1 p.2
  edge_card := by
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨i, r⟩, _, rfl⟩
    exact card_triple_of_ne (prod_fin3_ne (by decide) i r)
      (prod_fin3_ne (by decide) i _) (prod_fin3_ne (by decide) r _)

private def triEquiv {k : ℕ} (hk : 1 ≤ k) : (Fin 3 × Fin k) ≃ Fin (3 * k) where
  toFun p := ⟨p.1.1 * k + p.2.1, by
    have : p.1.1 * k + p.2.1 < (p.1.1 + 1) * k := by rw [Nat.add_one_mul]; omega
    exact this.trans_le (Nat.mul_le_mul_right k p.1.2)⟩
  invFun v := (⟨v.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (by
      have hv : v.1 < 3 * k := v.2; omega)⟩,
    ⟨v.1 % k, Nat.mod_lt _ hk⟩)
  left_inv p := by
    rcases p with ⟨c, x⟩
    have h := div_mod_lin (i := c.1) x.2
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  right_inv v := Fin.ext (by
    dsimp only
    have := Nat.div_add_mod v.1 k
    rw [Nat.mul_comm] at this
    exact this)

/-- Concrete `k`-regular `3`-uniform hypergraph on `3 * k` vertices (`Fin (3 * k)`). -/
def tripartiteHypergraph (k : ℕ) (hk : 1 ≤ k) : TauCeti.UniformHypergraph 3 (Fin (3 * k)) :=
  (triH hk).mapEquiv (triEquiv hk)

/-- Every vertex of `tripartiteHypergraph k hk` has exact degree `k`. -/
theorem tripartiteHypergraph_degree {k : ℕ} (hk : 1 ≤ k) (v : Fin (3 * k)) :
    (tripartiteHypergraph k hk).degree v = k := by
  rw [tripartiteHypergraph, degree_mapEquiv]
  set u := (triEquiv hk).symm v
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def, triH]
  have hflt : ((Finset.univ : Finset (Fin k × Fin k)).image
      fun p ↦ triEdge hk p.1 p.2).filter (u ∈ ·) =
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ u ∈ triEdge hk p.1 p.2)).image
        fun p ↦ triEdge hk p.1 p.2 := by
    ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨p, hp⟩, hu⟩ ↦ ⟨p, hp ▸ hu, hp⟩, fun ⟨p, hu, hp⟩ ↦ ⟨⟨p, hp⟩, hp ▸ hu⟩⟩
  rw [hflt, Finset.card_image_of_injOn (fun p₁ _ p₂ _ h ↦ triEdge_inj hk h)]
  rcases u with ⟨c, x⟩; fin_cases c
  · refine Finset.card_eq_of_bijective (f := fun r hr ↦ (x, ⟨r, hr⟩)) ?_ ?_ ?_
    · rintro ⟨i, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, triEdge, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hp
      rcases hp with ⟨_, hxi⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
      · exact ⟨r.1, r.2, Prod.ext (Fin.ext hxi) rfl⟩
      · omega
      · omega
    · intro r hr; simp [triEdge]
    · intro r₁ r₂ _ _ h; exact congrArg (fun p : Fin k × Fin k ↦ p.2.1) h
  · refine Finset.card_eq_of_bijective (f := fun i hi ↦ (⟨i, hi⟩, x)) ?_ ?_ ?_
    · rintro ⟨i, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, triEdge, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hp
      rcases hp with ⟨h10, _⟩ | ⟨_, hxr⟩ | ⟨h12, _⟩
      · omega
      · exact ⟨i.1, i.2, Prod.ext rfl (Fin.ext hxr)⟩
      · omega
    · intro i hi; simp [triEdge]
    · intro i₁ i₂ _ _ h; exact congrArg (fun p : Fin k × Fin k ↦ p.1.1) h
  · refine Finset.card_eq_of_bijective
        (f := fun i hi ↦ (⟨i, hi⟩, ⟨(x.1 + (k - i)) % k, Nat.mod_lt _ hk⟩)) ?_ ?_ ?_
    · rintro ⟨i, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, triEdge, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hp
      rcases hp with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, hxv⟩
      · omega
      · omega
      · refine ⟨i.1, i.2, Prod.ext rfl (Fin.ext ?_)⟩
        dsimp only at hxv ⊢
        rw [hxv, show ((r.1 + i.1) % k + (k - i.1)) % k = (r.1 + i.1 + (k - i.1)) % k by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
          show r.1 + i.1 + (k - i.1) = r.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, triEdge, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, true_and]
      right; right; refine ⟨Fin.ext rfl, Fin.ext ?_⟩
      dsimp only
      rw [show ((x.1 + (k - i)) % k + i) % k = (x.1 + (k - i) + i) % k by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
        show x.1 + (k - i) + i = x.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    · intro i₁ i₂ _ _ h; exact congrArg (fun p : Fin k × Fin k ↦ p.1.1) h

/-- `tripartiteHypergraph k hk` admits a `1`-in-`3`-colouring for every `k ≥ 1`. -/
theorem tripartiteHypergraph_hasOneInThreeColoring {k : ℕ} (hk : 1 ≤ k) :
    HasOneInThreeColoring (tripartiteHypergraph k hk) := by
  rw [tripartiteHypergraph, hasOneInThreeColoring_mapEquiv_iff, hasOneInThreeColoring_def]
  refine ⟨fun p ↦ decide (p.1 = 0), ?_⟩
  rw [isOneInThreeColoring_def]
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨i, r⟩, _, rfl⟩
  exact (card_filter_triple_eq_one_iff (prod_fin3_ne (by decide) i r)
    (prod_fin3_ne (by decide) i _) (prod_fin3_ne (by decide) r _) _).mpr rfl

/-! ### Section 2: Base Bounded-Degree `3`-SAT Gadget Hypergraph `H₀` -/

/-- Variable index of the `r`-th literal (`r ∈ {0, 1, 2}`) of clause `j` in `Φ`. -/
def clauseLitVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

lemma clauseLitVar_def (Φ : ThreeSATInstance) (j r : ℕ) :
    clauseLitVar Φ j r = (if r = 0 then clauseLit1Var Φ j
      else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j) := by rfl

/-- Polarity bit of the `r`-th literal (`r ∈ {0, 1, 2}`) of clause `j` in `Φ`. -/
def clauseLitPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

lemma clauseLitPol_def (Φ : ThreeSATInstance) (j r : ℕ) :
    clauseLitPol Φ j r = (if r = 0 then clauseLit1Pol Φ j
      else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j) := by rfl

lemma clauseLitVar_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length) (r : ℕ) :
    clauseLitVar Φ j r < Φ.numVars := by
  dsimp only [clauseLitVar]; split_ifs
  · rw [clauseLit1Var_of_lt hj]; exact (Φ.clauses[j]'hj).1.1.2
  · rw [clauseLit2Var_of_lt hj]; exact (Φ.clauses[j]'hj).2.1.1.2
  · rw [clauseLit3Var_of_lt hj]; exact (Φ.clauses[j]'hj).2.2.1.2

private abbrev BaseVert (Φ : ThreeSATInstance) :=
  (Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 6) ⊕ (Fin Φ.clauses.length × Fin 6)

private def blockTriple : Fin 4 → Fin 6 × Fin 6 × Fin 6
  | 0 => (2, 3, 4) | 1 => (2, 3, 5) | 2 => (2, 4, 5) | 3 => (0, 1, 4)

private def mkConstE {Φ : ThreeSATInstance} (i : Fin Φ.numVars)
    (s : Fin (3 * Φ.clauses.length)) (t : Fin 4) : Finset (BaseVert Φ) :=
  let r := blockTriple t
  {Sum.inl (i, s, r.1), Sum.inl (i, s, r.2.1), Sum.inl (i, s, r.2.2)}

private def mkChainE {Φ : ThreeSATInstance} (i : Fin Φ.numVars)
    (s : Fin (3 * Φ.clauses.length - 1)) : Finset (BaseVert Φ) :=
  {Sum.inl (i, ⟨s.1, by omega⟩, 1), Sum.inl (i, ⟨s.1, by omega⟩, 5),
   Sum.inl (i, ⟨s.1 + 1, by omega⟩, 0)}

private def mkSelE {Φ : ThreeSATInstance} (j : Fin Φ.clauses.length) : Finset (BaseVert Φ) :=
  {Sum.inr (j, 0), Sum.inr (j, 1), Sum.inr (j, 2)}

private def mkLitE {Φ : ThreeSATInstance} (j : Fin Φ.clauses.length) (r : Fin 3) :
    Finset (BaseVert Φ) :=
  let v : Fin Φ.numVars := ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩
  let p : Bool := clauseLitPol Φ j.1 r.1
  let s : Fin (3 * Φ.clauses.length) := ⟨3 * j.1 + r.1, by omega⟩
  {Sum.inl (v, s, if p then 1 else 0), Sum.inr (j, ⟨r.1, by omega⟩),
   Sum.inr (j, ⟨r.1 + 3, by omega⟩)}

private lemma sum_inl_role_ne {α β : Type*} {a : α} {x y : Fin 6} (hxy : x ≠ y) :
    (Sum.inl (a, x) : (α × Fin 6) ⊕ β) ≠ Sum.inl (a, y) := by
  intro h; exact hxy (Prod.mk.inj (Sum.inl.inj h)).2

private lemma sum_inr_role_ne {α β : Type*} {a : α} {x y : Fin 6} (hxy : x ≠ y) :
    (Sum.inr (a, x) : β ⊕ (α × Fin 6)) ≠ Sum.inr (a, y) := by
  intro h; exact hxy (Prod.mk.inj (Sum.inr.inj h)).2

private lemma sum_inl3_role_ne {α β γ : Type*} {a : α} {b : β} {x y : Fin 6} (hxy : x ≠ y) :
    (Sum.inl (a, b, x) : (α × β × Fin 6) ⊕ γ) ≠ Sum.inl (a, b, y) := by
  intro h; exact hxy (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2

private lemma blockTriple_ne (t : Fin 4) :
    (blockTriple t).1 ≠ (blockTriple t).2.1 ∧
    (blockTriple t).1 ≠ (blockTriple t).2.2 ∧
    (blockTriple t).2.1 ≠ (blockTriple t).2.2 := by
  fin_cases t <;> decide

private def baseH (Φ : ThreeSATInstance) : TauCeti.UniformHypergraph 3 (BaseVert Φ) where
  edges :=
    ((Finset.univ : Finset (Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4)).image
        fun p ↦ mkConstE p.1 p.2.1 p.2.2) ∪
    ((Finset.univ : Finset (Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1))).image
        fun p ↦ mkChainE p.1 p.2) ∪
    ((Finset.univ : Finset (Fin Φ.clauses.length)).image mkSelE) ∪
    ((Finset.univ : Finset (Fin Φ.clauses.length × Fin 3)).image fun p ↦ mkLitE p.1 p.2)
  edge_card := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with (((⟨⟨i, s, t⟩, rfl⟩ | ⟨⟨i, s⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨j, r⟩, rfl⟩)
    · have ht := blockTriple_ne t
      exact card_triple_of_ne (sum_inl3_role_ne ht.1)
        (sum_inl3_role_ne ht.2.1) (sum_inl3_role_ne ht.2.2)
    · exact card_triple_of_ne (sum_inl3_role_ne (by decide))
        (fun h ↦ by have := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2; revert this; decide)
        (fun h ↦ by have := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2; revert this; decide)
    · exact card_triple_of_ne
        (sum_inr_role_ne (by decide)) (sum_inr_role_ne (by decide)) (sum_inr_role_ne (by decide))
    · exact card_triple_of_ne (by simp) (by simp)
        (by intro h; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega)

/-- Number of variable-block vertices in `H₀(Φ)`. -/
def baseVarVerts (Φ : ThreeSATInstance) : ℕ := 6 * (Φ.numVars * (3 * Φ.clauses.length))

lemma baseVarVerts_def (Φ : ThreeSATInstance) :
    baseVarVerts Φ = 6 * (Φ.numVars * (3 * Φ.clauses.length)) := by rfl

/-- Total number of vertices in `H₀(Φ)`. -/
def baseNumVerts (Φ : ThreeSATInstance) : ℕ := baseVarVerts Φ + 6 * Φ.clauses.length

lemma baseNumVerts_def (Φ : ThreeSATInstance) :
    baseNumVerts Φ = baseVarVerts Φ + 6 * Φ.clauses.length := by rfl

/-- Exact closed-form degree `d₀(u) ∈ {1, 2, 3}` of vertex `u` in `H₀(Φ)`. -/
def baseDegree (Φ : ThreeSATInstance) (u : ℕ) : ℕ :=
  let S := 3 * Φ.clauses.length; let V := baseVarVerts Φ
  if u < V then
    let i := (u / 6) / S; let s := (u / 6) % S
    if u % 6 = 0 then
      1 + (if 0 < s then 1 else 0) +
        (if clauseLitVar Φ (s / 3) (s % 3) = i ∧ clauseLitPol Φ (s / 3) (s % 3) = false
         then 1 else 0)
    else if u % 6 = 1 then
      1 + (if s + 1 < S then 1 else 0) +
        (if clauseLitVar Φ (s / 3) (s % 3) = i ∧ clauseLitPol Φ (s / 3) (s % 3) = true
         then 1 else 0)
    else if u % 6 = 3 then 2
    else if u % 6 = 5 then (if s + 1 < S then 3 else 2)
    else 3
  else if (u - V) % 6 < 3 then 2 else 1

lemma baseDegree_def (Φ : ThreeSATInstance) (u : ℕ) :
    baseDegree Φ u = (let S := 3 * Φ.clauses.length; let V := baseVarVerts Φ
      if u < V then
        let i := (u / 6) / S; let s := (u / 6) % S
        if u % 6 = 0 then
          1 + (if 0 < s then 1 else 0) +
            (if clauseLitVar Φ (s / 3) (s % 3) = i ∧ clauseLitPol Φ (s / 3) (s % 3) = false
             then 1 else 0)
        else if u % 6 = 1 then
          1 + (if s + 1 < S then 1 else 0) +
            (if clauseLitVar Φ (s / 3) (s % 3) = i ∧ clauseLitPol Φ (s / 3) (s % 3) = true
             then 1 else 0)
        else if u % 6 = 3 then 2
        else if u % 6 = 5 then (if s + 1 < S then 3 else 2)
        else 3
      else if (u - V) % 6 < 3 then 2 else 1) := by rfl

lemma baseDegree_bounds (Φ : ThreeSATInstance) (u : ℕ) :
    1 ≤ baseDegree Φ u ∧ baseDegree Φ u ≤ 3 := by
  dsimp only [baseDegree]; split_ifs <;> omega

private lemma mul_add_lt_mul {a n b S : ℕ} (ha : a < n) (hb : b < S) :
    a * S + b < n * S := by
  have h1 : a * S + b < (a + 1) * S := by rw [Nat.add_one_mul]; omega
  exact h1.trans_le (Nat.mul_le_mul_right S ha)

private def baseEquiv {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    BaseVert Φ ≃ Fin (baseNumVerts Φ) where
  toFun
    | Sum.inl (i, s, r) => ⟨6 * (i.1 * (3 * Φ.clauses.length) + s.1) + r.1, by
        have := mul_add_lt_mul i.2 s.2
        dsimp [baseNumVerts, baseVarVerts]; omega⟩
    | Sum.inr (j, r) => ⟨baseVarVerts Φ + 6 * j.1 + r.1, by dsimp [baseNumVerts]; omega⟩
  invFun u :=
    if hu : u.1 < baseVarVerts Φ then
      have hq : u.1 / 6 < Φ.numVars * (3 * Φ.clauses.length) := by
        dsimp [baseVarVerts] at hu; omega
      Sum.inl (⟨(u.1 / 6) / (3 * Φ.clauses.length),
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hq⟩,
        ⟨(u.1 / 6) % (3 * Φ.clauses.length), Nat.mod_lt _ (by omega)⟩,
        ⟨u.1 % 6, Nat.mod_lt _ (by omega)⟩)
    else
      Sum.inr (⟨(u.1 - baseVarVerts Φ) / 6, by have := u.2; dsimp [baseNumVerts] at this; omega⟩,
        ⟨(u.1 - baseVarVerts Φ) % 6, Nat.mod_lt _ (by omega)⟩)
  left_inv v := by
    rcases v with ⟨i, s, r⟩ | ⟨j, r⟩
    · have hlt : 6 * (i.1 * (3 * Φ.clauses.length) + s.1) + r.1 < baseVarVerts Φ := by
        have := mul_add_lt_mul i.2 s.2
        dsimp [baseVarVerts]; omega
      dsimp only; rw [dite_eq_left hlt]
      have hd6 : (6 * (i.1 * (3 * Φ.clauses.length) + s.1) + r.1) / 6 =
          i.1 * (3 * Φ.clauses.length) + s.1 := by omega
      have hdm := div_mod_lin (i := i.1) s.2
      simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [hd6, hdm.1]
      · rw [hd6, hdm.2]
      · have := r.2; omega
    · dsimp only; rw [dite_eq_right (by omega)]
      have h1 : (baseVarVerts Φ + 6 * j.1 + r.1 - baseVarVerts Φ) / 6 = j.1 := by omega
      have h2 : (baseVarVerts Φ + 6 * j.1 + r.1 - baseVarVerts Φ) % 6 = r.1 := by omega
      exact congrArg Sum.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))
  right_inv u := by
    dsimp only; split_ifs with hu
    · apply Fin.ext; dsimp only
      have := Nat.div_add_mod (u.1 / 6) (3 * Φ.clauses.length)
      rw [Nat.mul_comm (3 * Φ.clauses.length)] at this
      omega
    · apply Fin.ext; dsimp only; omega

private lemma baseEquiv_inl_val {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (i : Fin Φ.numVars) (s : Fin (3 * Φ.clauses.length)) (r : Fin 6) :
    (baseEquiv hm (Sum.inl (i, s, r))).1 =
      6 * (i.1 * (3 * Φ.clauses.length) + s.1) + r.1 := rfl

private lemma baseEquiv_inr_val {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (j : Fin Φ.clauses.length) (r : Fin 6) :
    (baseEquiv hm (Sum.inr (j, r))).1 = baseVarVerts Φ + 6 * j.1 + r.1 := rfl

private lemma baseH_degree_inl {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (i : Fin Φ.numVars) (s : Fin (3 * Φ.clauses.length)) (role : Fin 6) :
    #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4 ↦
        Sum.inl (i, s, role) ∈ mkConstE p.1 p.2.1 p.2.2) +
      #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1) ↦
        Sum.inl (i, s, role) ∈ mkChainE p.1 p.2) +
      #(Finset.univ.filter fun j : Fin Φ.clauses.length ↦
        Sum.inl (i, s, role) ∈ mkSelE j) +
      #(Finset.univ.filter fun p : Fin Φ.clauses.length × Fin 3 ↦
        Sum.inl (i, s, role) ∈ mkLitE p.1 p.2) =
      baseDegree Φ (baseEquiv hm (Sum.inl (i, s, role))).1 := by
  have h1 : #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4 ↦
      Sum.inl (i, s, role) ∈ mkConstE p.1 p.2.1 p.2.2) =
      if role.1 = 0 ∨ role.1 = 1 then 1 else if role.1 = 3 ∨ role.1 = 5 then 2 else 3 := by
    have hbij : #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4 ↦
        Sum.inl (i, s, role) ∈ mkConstE p.1 p.2.1 p.2.2) =
        #(Finset.univ.filter fun t : Fin 4 ↦
          role = (blockTriple t).1 ∨ role = (blockTriple t).2.1 ∨ role = (blockTriple t).2.2) := by
      refine Finset.card_bij (fun p _ ↦ p.2.2) ?_ ?_ ?_
      · rintro ⟨i', s', t⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkConstE, Finset.mem_insert,
          Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hp ⊢
        rcases hp with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> tauto
      · rintro ⟨i₁, s₁, t₁⟩ h1 ⟨i₂, s₂, t₂⟩ h2 ht; dsimp at ht; subst ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkConstE, Finset.mem_insert,
          Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
          rcases h2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rfl
      · intro t ht; refine ⟨(i, s, t), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkConstE, Finset.mem_insert,
          Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at ht ⊢; tauto
    have hval (r : Fin 6) :
        #(Finset.univ.filter fun t : Fin 4 ↦
          r = (blockTriple t).1 ∨ r = (blockTriple t).2.1 ∨ r = (blockTriple t).2.2) =
        if r.1 = 0 ∨ r.1 = 1 then 1 else if r.1 = 3 ∨ r.1 = 5 then 2 else 3 := by
      fin_cases r <;> decide
    exact hbij.trans (hval role)
  have h2 : #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1) ↦
      Sum.inl (i, s, role) ∈ mkChainE p.1 p.2) =
      if (role = 0 ∧ 0 < s.1) ∨ ((role = 1 ∨ role = 5) ∧ s.1 + 1 < 3 * Φ.clauses.length)
      then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_eq_one]
      rcases h with ⟨rfl, hs0⟩ | ⟨h15, hs1⟩
      · refine ⟨(i, ⟨s.1 - 1, by omega⟩), Finset.ext fun ⟨i', s'⟩ ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkChainE,
          Finset.mem_insert, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, hs', _⟩)
          · cases h
          · cases h
          · have hs'' := congrArg Fin.val hs'; dsimp only at hs''
            exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨rfl, rfl⟩
          right; right; refine ⟨rfl, Fin.ext (by dsimp only; omega), trivial⟩
      · refine ⟨(i, ⟨s.1, by omega⟩), Finset.ext fun ⟨i', s'⟩ ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkChainE,
          Finset.mem_insert, Sum.inl.injEq, Prod.mk.injEq]
        rcases h15 with rfl | rfl
        · constructor
          · rintro (⟨rfl, hs', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
            · have hs'' := congrArg Fin.val hs'; dsimp only at hs''
              exact ⟨rfl, Fin.ext hs''.symm⟩
            · cases h
            · cases h
          · rintro ⟨rfl, rfl⟩
            left; exact ⟨rfl, Fin.ext rfl, rfl⟩
        · constructor
          · rintro (⟨_, _, h⟩ | ⟨rfl, hs', _⟩ | ⟨_, _, h⟩)
            · cases h
            · have hs'' := congrArg Fin.val hs'; dsimp only at hs''
              exact ⟨rfl, Fin.ext hs''.symm⟩
            · cases h
          · rintro ⟨rfl, rfl⟩
            right; left; exact ⟨rfl, Fin.ext rfl, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i', s'⟩ _ hm'
      simp only [mkChainE, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, hs, rfl⟩ | ⟨rfl, hs, rfl⟩ | ⟨rfl, hs, rfl⟩ <;>
        (have hs' := congrArg Fin.val hs; dsimp only at hs'; apply h; omega)
  have h3 : #(Finset.univ.filter fun j : Fin Φ.clauses.length ↦
      Sum.inl (i, s, role) ∈ mkSelE j) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hj; simp [mkSelE] at hj
  have h4 : #(Finset.univ.filter fun p : Fin Φ.clauses.length × Fin 3 ↦
      Sum.inl (i, s, role) ∈ mkLitE p.1 p.2) =
      if (role = 0 ∧ clauseLitVar Φ (s.1 / 3) (s.1 % 3) = i.1 ∧
          clauseLitPol Φ (s.1 / 3) (s.1 % 3) = false) ∨
         (role = 1 ∧ clauseLitVar Φ (s.1 / 3) (s.1 % 3) = i.1 ∧
          clauseLitPol Φ (s.1 / 3) (s.1 % 3) = true) then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨(⟨s.1 / 3, by have := s.2; omega⟩, ⟨s.1 % 3, Nat.mod_lt _ (by omega)⟩),
        Finset.ext fun ⟨j', r'⟩ ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkLitE,
        Finset.mem_insert, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq]
      constructor
      · rintro (⟨_, hs', _⟩ | hbot | hbot)
        · have hs'' : s.1 = 3 * j'.1 + r'.1 := congrArg Fin.val hs'
          have hrlt := r'.2
          exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
        · cases hbot
        · cases hbot
      · rintro ⟨rfl, rfl⟩
        left
        refine ⟨?_, Fin.ext (by dsimp only; omega), ?_⟩
        · rcases h with ⟨rfl, hv, _⟩ | ⟨rfl, hv, _⟩ <;> exact Fin.ext hv.symm
        · rcases h with ⟨rfl, _, hpol⟩ | ⟨rfl, _, hpol⟩ <;> simp [hpol]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨j', r'⟩ _ hm'
      simp only [mkLitE, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq] at hm'
      rcases hm' with ⟨hi, hs', hrole⟩ | hbot | hbot
      · have hs'' : s.1 = 3 * j'.1 + r'.1 := congrArg Fin.val hs'
        have hrlt := r'.2
        have hj' : j'.1 = s.1 / 3 := by omega
        have hr' : r'.1 = s.1 % 3 := by omega
        have hiv : clauseLitVar Φ (s.1 / 3) (s.1 % 3) = i.1 := by
          rw [← hj', ← hr']; exact (congrArg Fin.val hi).symm
        cases hp : clauseLitPol Φ (s.1 / 3) (s.1 % 3)
        · have hp' : clauseLitPol Φ j'.1 r'.1 = false := by rwa [hj', hr']
          simp only [hp', Bool.false_eq_true, ↓reduceIte] at hrole
          exact h (Or.inl ⟨hrole, hiv, hp⟩)
        · have hp' : clauseLitPol Φ j'.1 r'.1 = true := by rwa [hj', hr']
          simp only [hp', ↓reduceIte] at hrole
          exact h (Or.inr ⟨hrole, hiv, hp⟩)
      · cases hbot
      · cases hbot
  rw [h1, h2, h3, h4, baseDegree_def]
  have hltV : (baseEquiv hm (Sum.inl (i, s, role))).1 < baseVarVerts Φ := by
    rw [baseEquiv_inl_val]; have := mul_add_lt_mul i.2 s.2; have := role.2
    dsimp [baseVarVerts]; omega
  have hd6 : (baseEquiv hm (Sum.inl (i, s, role))).1 / 6 =
      i.1 * (3 * Φ.clauses.length) + s.1 := by
    rw [baseEquiv_inl_val]; have := role.2; omega
  have hm6 : (baseEquiv hm (Sum.inl (i, s, role))).1 % 6 = role.1 := by
    rw [baseEquiv_inl_val]; have := role.2; omega
  dsimp only
  rw [ite_eq_left hltV, hd6, hm6]
  have hdm' := div_mod_lin (i := i.1) s.2
  rw [hdm'.1, hdm'.2]
  have hr_cases : role = 0 ∨ role = 1 ∨ role = 2 ∨ role = 3 ∨ role = 4 ∨ role = 5 := by
    fin_cases role <;> decide
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 6).1 = 2 from rfl,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, show (0 : Fin 6) = 1 ↔ False by decide,
      show (0 : Fin 6) = 5 ↔ False by decide, show (1 : Fin 6) = 0 ↔ False by decide,
      show (1 : Fin 6) = 5 ↔ False by decide, show (2 : Fin 6) = 0 ↔ False by decide,
      show (2 : Fin 6) = 1 ↔ False by decide, show (2 : Fin 6) = 5 ↔ False by decide,
      show (3 : Fin 6) = 0 ↔ False by decide, show (3 : Fin 6) = 1 ↔ False by decide,
      show (3 : Fin 6) = 5 ↔ False by decide, show (4 : Fin 6) = 0 ↔ False by decide,
      show (4 : Fin 6) = 1 ↔ False by decide, show (4 : Fin 6) = 5 ↔ False by decide,
      show (5 : Fin 6) = 0 ↔ False by decide, show (5 : Fin 6) = 1 ↔ False by decide]
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp; split_ifs <;> omega

private lemma baseH_degree_inr {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (j : Fin Φ.clauses.length) (role : Fin 6) :
    #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4 ↦
        Sum.inr (j, role) ∈ mkConstE p.1 p.2.1 p.2.2) +
      #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1) ↦
        Sum.inr (j, role) ∈ mkChainE p.1 p.2) +
      #(Finset.univ.filter fun j' : Fin Φ.clauses.length ↦
        Sum.inr (j, role) ∈ mkSelE j') +
      #(Finset.univ.filter fun p : Fin Φ.clauses.length × Fin 3 ↦
        Sum.inr (j, role) ∈ mkLitE p.1 p.2) =
      baseDegree Φ (baseEquiv hm (Sum.inr (j, role))).1 := by
  have h1 : #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4 ↦
      Sum.inr (j, role) ∈ mkConstE p.1 p.2.1 p.2.2) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hp; simp [mkConstE] at hp
  have h2 : #(Finset.univ.filter fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1) ↦
      Sum.inr (j, role) ∈ mkChainE p.1 p.2) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hp; simp [mkChainE] at hp
  have h3 : #(Finset.univ.filter fun j' : Fin Φ.clauses.length ↦
      Sum.inr (j, role) ∈ mkSelE j') = if role.1 < 3 then 1 else 0 := by
    have hrole_lt : role.1 < 3 ↔ (role = 0 ∨ role = 1 ∨ role = 2) := by
      fin_cases role <;> decide
    split_ifs with h
    · rw [Finset.card_eq_one]; refine ⟨j, Finset.ext fun j' ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkSelE,
        Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq]
      rcases hrole_lt.mp h with rfl | rfl | rfl <;>
        exact ⟨fun hh ↦ by rcases hh with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> exact h'.symm,
          fun h' ↦ by subst h'; simp⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j' _ hj'
      simp only [mkSelE, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
        Prod.mk.injEq] at hj'
      rcases hj' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact h (hrole_lt.mpr (by simp))
  have h4 : #(Finset.univ.filter fun p : Fin Φ.clauses.length × Fin 3 ↦
      Sum.inr (j, role) ∈ mkLitE p.1 p.2) = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨(j, ⟨role.1 % 3, Nat.mod_lt _ (by omega)⟩), Finset.ext fun ⟨j', r'⟩ ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mkLitE,
      Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq]
    constructor
    · rintro (hbot | ⟨rfl, hr⟩ | ⟨rfl, hr⟩)
      · cases hbot
      · have hr' := Fin.mk.inj hr; have := r'.2
        exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
      · have hr' := Fin.mk.inj hr; have := r'.2
        exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨rfl, rfl⟩
      have hrole6 := role.2
      by_cases hlt : role.1 < 3
      · right; left; exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
      · right; right; exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
  rw [h1, h2, h3, h4, baseDegree_def]
  have hge : ¬ ((baseEquiv hm (Sum.inr (j, role))).1 < baseVarVerts Φ) := by
    rw [baseEquiv_inr_val]; omega
  dsimp only
  rw [ite_eq_right hge]
  have hm_eq : ((baseEquiv hm (Sum.inr (j, role))).1 - baseVarVerts Φ) % 6 = role.1 := by
    rw [baseEquiv_inr_val]; have := role.2; omega
  rw [hm_eq]
  split_ifs <;> omega

private lemma baseH_degree {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) (v : BaseVert Φ) :
    (baseH Φ).degree v = baseDegree Φ (baseEquiv hm v).1 := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def, baseH]
  set E1 := (Finset.univ : Finset (Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4)).image
    fun p ↦ mkConstE p.1 p.2.1 p.2.2
  set E2 := (Finset.univ : Finset (Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1))).image
    fun p ↦ mkChainE p.1 p.2
  set E3 := (Finset.univ : Finset (Fin Φ.clauses.length)).image mkSelE
  set E4 := (Finset.univ : Finset (Fin Φ.clauses.length × Fin 3)).image fun p ↦ mkLitE p.1 p.2
  have h12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨⟨i₁, s₁, t₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨i₂, s₂⟩, _, he⟩
    have h0 : Sum.inl (i₂, ⟨s₂.1 + 1, by omega⟩, 0) ∈ mkConstE i₁ s₁ t₁ := by
      have hm0 : Sum.inl (i₂, ⟨s₂.1 + 1, by omega⟩, 0) ∈ mkChainE i₂ s₂ := by simp [mkChainE]
      rwa [he] at hm0
    have h5 : Sum.inl (i₂, ⟨s₂.1, by omega⟩, 5) ∈ mkConstE i₁ s₁ t₁ := by
      have hm5 : Sum.inl (i₂, ⟨s₂.1, by omega⟩, 5) ∈ mkChainE i₂ s₂ := by simp [mkChainE]
      rwa [he] at hm5
    fin_cases t₁ <;> simp [mkConstE, blockTriple] at h0 h5
  have h123 : Disjoint (E1 ∪ E2) E3 := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨⟨i₁, s₁, t₁⟩, _, he⟩
      have hm0 : (Sum.inr (j, 0) : BaseVert Φ) ∈ mkSelE j := by simp [mkSelE]
      rw [← he] at hm0; simp [mkConstE] at hm0
    · rcases Finset.mem_image.mp h1 with ⟨⟨i₂, s₂⟩, _, he⟩
      have hm0 : (Sum.inr (j, 0) : BaseVert Φ) ∈ mkSelE j := by simp [mkSelE]
      rw [← he] at hm0; simp [mkChainE] at hm0
  have h1234 : Disjoint (E1 ∪ E2 ∪ E3) E4 := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨⟨j, r⟩, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨⟨i₁, s₁, t₁⟩, _, he⟩
        have hm0 : (Sum.inr (j, ⟨r.1, by omega⟩) : BaseVert Φ) ∈ mkLitE j r := by simp [mkLitE]
        rw [← he] at hm0; simp [mkConstE] at hm0
      · rcases Finset.mem_image.mp h1 with ⟨⟨i₂, s₂⟩, _, he⟩
        have hm0 : (Sum.inr (j, ⟨r.1, by omega⟩) : BaseVert Φ) ∈ mkLitE j r := by simp [mkLitE]
        rw [← he] at hm0; simp [mkChainE] at hm0
    · rcases Finset.mem_image.mp h1 with ⟨j', _, he⟩
      have hm0 : (Sum.inr (j, ⟨r.1 + 3, by omega⟩) : BaseVert Φ) ∈ mkLitE j r := by simp [mkLitE]
      rw [← he] at hm0
      simp only [mkSelE, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff] at hm0
      rcases hm0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> dsimp at h <;> omega
  have hfltU {A B : Finset (Finset (BaseVert Φ))} (hD : Disjoint A B) :
      #((A ∪ B).filter (v ∈ ·)) = #(A.filter (v ∈ ·)) + #(B.filter (v ∈ ·)) := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hD)]
  rw [hfltU h1234, hfltU h123, hfltU h12]
  have hinj1 : Function.Injective (fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length) × Fin 4 ↦
      mkConstE p.1 p.2.1 p.2.2) := by
    rintro ⟨i₁, s₁, t₁⟩ ⟨i₂, s₂, t₂⟩ h; dsimp only at h
    have hmem (r : Fin 6) : Sum.inl (i₁, s₁, r) ∈ mkConstE i₁ s₁ t₁ ↔
        Sum.inl (i₁, s₁, r) ∈ mkConstE i₂ s₂ t₂ := by rw [h]
    have hroles : (blockTriple t₁).1 ∈ ({(blockTriple t₂).1, (blockTriple t₂).2.1,
        (blockTriple t₂).2.2} : Finset (Fin 6)) ∧
        (blockTriple t₁).2.1 ∈ ({(blockTriple t₂).1, (blockTriple t₂).2.1,
          (blockTriple t₂).2.2} : Finset (Fin 6)) ∧
        (blockTriple t₁).2.2 ∈ ({(blockTriple t₂).1, (blockTriple t₂).2.1,
          (blockTriple t₂).2.2} : Finset (Fin 6)) ∧ i₁ = i₂ ∧ s₁ = s₂ := by
      have ha := (hmem (blockTriple t₁).1).mp (by simp [mkConstE])
      have hb := (hmem (blockTriple t₁).2.1).mp (by simp [mkConstE])
      have hc := (hmem (blockTriple t₁).2.2).mp (by simp [mkConstE])
      simp only [mkConstE, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq] at ha hb hc ⊢
      rcases ha with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩
      · exact ⟨Or.inl ha, by tauto, by tauto, rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl ha), by tauto, by tauto, rfl, rfl⟩
      · exact ⟨Or.inr (Or.inr ha), by tauto, by tauto, rfl, rfl⟩
    rcases hroles with ⟨hr1, hr2, hr3, rfl, rfl⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have ht_eq (t₁ t₂ : Fin 4)
        (h1 : (blockTriple t₁).1 ∈ ({(blockTriple t₂).1, (blockTriple t₂).2.1,
          (blockTriple t₂).2.2} : Finset (Fin 6)))
        (h2 : (blockTriple t₁).2.1 ∈ ({(blockTriple t₂).1, (blockTriple t₂).2.1,
          (blockTriple t₂).2.2} : Finset (Fin 6)))
        (h3 : (blockTriple t₁).2.2 ∈ ({(blockTriple t₂).1, (blockTriple t₂).2.1,
          (blockTriple t₂).2.2} : Finset (Fin 6))) : t₁ = t₂ := by
      fin_cases t₁ <;> fin_cases t₂ <;> revert h1 h2 h3 <;> decide
    exact ht_eq t₁ t₂ hr1 hr2 hr3
  have hinj2 : Function.Injective (fun p : Fin Φ.numVars × Fin (3 * Φ.clauses.length - 1) ↦
      mkChainE p.1 p.2) := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h; dsimp only at h
    have hm : Sum.inl (i₁, ⟨s₁.1, by omega⟩, 1) ∈ mkChainE i₂ s₂ := by rw [← h]; simp [mkChainE]
    simp only [mkChainE, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
      show (1 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 0 by decide, and_false, or_false,
      and_true] at hm
    exact Prod.ext hm.1 (Fin.ext (Fin.mk.inj hm.2))
  have hinj3 : Function.Injective (mkSelE (Φ := Φ)) := by
    intro j₁ j₂ h; have hm : Sum.inr (j₁, 0) ∈ mkSelE j₂ := by rw [← h]; simp [mkSelE]
    simp only [mkSelE, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
      show (0 : Fin 6) ≠ 1 by decide, show (0 : Fin 6) ≠ 2 by decide, and_false, or_false,
      and_true] at hm
    exact hm
  have hinj4 : Function.Injective (fun p : Fin Φ.clauses.length × Fin 3 ↦ mkLitE p.1 p.2) := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h; dsimp only at h
    have hm : Sum.inr (j₁, ⟨r₁.1, by omega⟩) ∈ mkLitE j₂ r₂ := by rw [← h]; simp [mkLitE]
    simp only [mkLitE, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at hm
    rcases hm with hbot | ⟨rfl, hrv⟩ | ⟨rfl, hrv⟩
    · cases hbot
    · exact Prod.ext rfl (Fin.ext (Fin.mk.inj hrv))
    · have := Fin.mk.inj hrv; have := r₁.2; omega
  have hcardImg {α : Type} [Fintype α] [DecidableEq α] (f : α → Finset (BaseVert Φ))
      (hf : Function.Injective f) :
      #(((Finset.univ : Finset α).image f).filter (v ∈ ·)) =
        #(Finset.univ.filter fun a : α ↦ v ∈ f a) := by
    have heq : ((Finset.univ : Finset α).image f).filter (v ∈ ·) =
        (Finset.univ.filter fun a : α ↦ v ∈ f a).image f := by
      ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ ⟨a, ha ▸ hv, ha⟩, fun ⟨a, hv, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ hv⟩⟩
    rw [heq, Finset.card_image_of_injective _ hf]
  rw [show #(E1.filter (v ∈ ·)) = _ from hcardImg _ hinj1,
    show #(E2.filter (v ∈ ·)) = _ from hcardImg _ hinj2,
    show #(E3.filter (v ∈ ·)) = _ from hcardImg _ hinj3,
    show #(E4.filter (v ∈ ·)) = _ from hcardImg _ hinj4]
  rcases v with ⟨i, s, role⟩ | ⟨j, role⟩
  · exact baseH_degree_inl hm i s role
  · exact baseH_degree_inr hm j role

private lemma baseH_hasOneInThreeColoring_iff {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    HasOneInThreeColoring (baseH Φ) ↔ Φ ∈ threeSATLanguage := by
  have hS3 : 3 ≤ 3 * Φ.clauses.length := by omega
  rw [hasOneInThreeColoring_def, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  constructor
  · rintro ⟨φ, hφ⟩; rw [isOneInThreeColoring_def] at hφ
    have hconst (i : Fin Φ.numVars) (s : Fin (3 * Φ.clauses.length)) :
        φ (Sum.inl (i, s, 4)) = false ∧ φ (Sum.inl (i, s, 5)) = false := by
      have ht (t : Fin 4) :
          exactlyOneTrue (φ (Sum.inl (i, s, (blockTriple t).1)))
            (φ (Sum.inl (i, s, (blockTriple t).2.1)))
            (φ (Sum.inl (i, s, (blockTriple t).2.2))) = true := by
        have hm' : mkConstE i s t ∈ (baseH Φ).edges := by
          simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inl ⟨(i, s, t), rfl⟩))
        have hbt := blockTriple_ne t
        exact (card_filter_triple_eq_one_iff (sum_inl3_role_ne hbt.1)
          (sum_inl3_role_ne hbt.2.1) (sum_inl3_role_ne hbt.2.2) φ).mp (hφ _ hm')
      have e0 := ht 0; have e1 := ht 1; have e2 := ht 2
      cases h2 : φ (Sum.inl (i, s, 2)) <;> cases h3 : φ (Sum.inl (i, s, 3)) <;>
        cases h4 : φ (Sum.inl (i, s, 4)) <;> cases h5 : φ (Sum.inl (i, s, 5)) <;>
        simp_all [blockTriple, exactlyOneTrue]
    have hneg (i : Fin Φ.numVars) (s : Fin (3 * Φ.clauses.length)) :
        φ (Sum.inl (i, s, 1)) = !(φ (Sum.inl (i, s, 0))) := by
      have hm' : mkConstE i s 3 ∈ (baseH Φ).edges := by
        simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl ⟨(i, s, 3), rfl⟩))
      have hbt := blockTriple_ne 3
      have e3 := (card_filter_triple_eq_one_iff (sum_inl3_role_ne hbt.1)
        (sum_inl3_role_ne hbt.2.1) (sum_inl3_role_ne hbt.2.2) φ).mp (hφ _ hm')
      dsimp only [blockTriple] at e3
      rw [(hconst i s).1] at e3
      cases h0 : φ (Sum.inl (i, s, 0)) <;> cases h1 : φ (Sum.inl (i, s, 1)) <;>
        simp_all [exactlyOneTrue]
    have hval (i : Fin Φ.numVars) : ∀ (s : ℕ) (hs : s < 3 * Φ.clauses.length),
        φ (Sum.inl (i, ⟨s, hs⟩, 0)) = φ (Sum.inl (i, ⟨0, by omega⟩, 0)) := by
      intro s; induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs1
        have hm' : mkChainE i ⟨s, by omega⟩ ∈ (baseH Φ).edges := by
          simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inr ⟨(i, ⟨s, by omega⟩), rfl⟩))
        have eB := (card_filter_triple_eq_one_iff (sum_inl3_role_ne (by decide))
          (fun h ↦ by have := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2; revert this; decide)
          (fun h ↦ by have := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2; revert this; decide)
          φ).mp (hφ _ hm')
        rw [(hconst i ⟨s, by omega⟩).2, hneg i ⟨s, by omega⟩, ih (by omega)] at eB
        cases h0 : φ (Sum.inl (i, ⟨0, by omega⟩, 0)) <;>
          cases h1 : φ (Sum.inl (i, ⟨s + 1, hs1⟩, 0)) <;> simp_all [exactlyOneTrue]
    refine ⟨fun i ↦ φ (Sum.inl (i, ⟨0, by omega⟩, 0)), fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    let jF : Fin Φ.clauses.length := ⟨j, hj⟩
    have hmSel : mkSelE jF ∈ (baseH Φ).edges := by
      simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨jF, rfl⟩)
    have eSel := (card_filter_triple_eq_one_iff (sum_inr_role_ne (by decide))
      (sum_inr_role_ne (by decide)) (sum_inr_role_ne (by decide)) φ).mp (hφ _ hmSel)
    have hsat (r : Fin 3) (hsel : φ (Sum.inr (jF, ⟨r.1, by omega⟩)) = true) :
        φ (Sum.inl (⟨clauseLitVar Φ j r.1, clauseLitVar_lt hj r.1⟩, ⟨0, by omega⟩, 0)) =
          clauseLitPol Φ j r.1 := by
      have hmLit : mkLitE jF r ∈ (baseH Φ).edges := by
        simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨(jF, r), rfl⟩
      have eLit := (card_filter_triple_eq_one_iff (by simp) (by simp)
        (by intro h; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega) φ).mp
        (hφ _ hmLit)
      rw [hsel] at eLit
      have hf : φ (Sum.inl (⟨clauseLitVar Φ j r.1, clauseLitVar_lt hj r.1⟩,
          ⟨3 * j + r.1, by omega⟩, if clauseLitPol Φ j r.1 then 1 else 0)) = false := by
        change exactlyOneTrue (φ (Sum.inl (⟨clauseLitVar Φ j r.1, clauseLitVar_lt hj r.1⟩,
            ⟨3 * j + r.1, by omega⟩, if clauseLitPol Φ j r.1 then 1 else 0)))
          true (φ (Sum.inr (jF, ⟨r.1 + 3, by omega⟩))) = true at eLit
        cases h1 : φ (Sum.inl (⟨clauseLitVar Φ j r.1, clauseLitVar_lt hj r.1⟩,
            ⟨3 * j + r.1, by omega⟩, if clauseLitPol Φ j r.1 then 1 else 0)) <;>
          cases h2 : φ (Sum.inr (jF, ⟨r.1 + 3, by omega⟩)) <;>
          simp_all only [exactlyOneTrue, Bool.not_true, Bool.not_false, Bool.and_false,
            Bool.and_true, Bool.false_or, Bool.or_false, Bool.false_eq_true]
      cases hp : clauseLitPol Φ j r.1
      · simp only [hp, Bool.false_eq_true, ite_false] at hf
        rwa [hval _ (3 * j + r.1) (by omega)] at hf
      · simp only [hp, ite_true] at hf
        rw [hneg, hval _ (3 * j + r.1) (by omega)] at hf
        cases h0 : φ (Sum.inl (⟨clauseLitVar Φ j r.1, clauseLitVar_lt hj r.1⟩,
          ⟨0, by omega⟩, 0)) <;> simp_all
    rw [ThreeSATClause.satisfies_iff]
    cases h0 : φ (Sum.inr (jF, 0)) <;> cases h1 : φ (Sum.inr (jF, 1)) <;>
      cases h2 : φ (Sum.inr (jF, 2)) <;> simp_all only [Fin.isValue, exactlyOneTrue, Bool.true_and,
        Bool.not_false, Bool.false_and, Bool.not_true, Bool.false_or, Bool.or_false,
        Bool.false_eq_true]
    · have h := hsat 2 h2
      simp only [clauseLitVar, clauseLitPol, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] at h
      exact Or.inr (Or.inr h)
    · have h := hsat 1 h1
      simp only [clauseLitVar, clauseLitPol, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj] at h
      exact Or.inr (Or.inl h)
    · have h := hsat 0 h0
      simp only [clauseLitVar, clauseLitPol, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj] at h
      exact Or.inl h
  · rintro ⟨τ, hτ⟩
    let pick (j : Fin Φ.clauses.length) : Fin 3 :=
      if τ (Φ.clauses[j.1]'j.2).1.1 = (Φ.clauses[j.1]'j.2).1.2 then 0
      else if τ (Φ.clauses[j.1]'j.2).2.1.1 = (Φ.clauses[j.1]'j.2).2.1.2 then 1 else 2
    have hpick (j : Fin Φ.clauses.length) :
        τ ⟨clauseLitVar Φ j.1 (pick j).1, clauseLitVar_lt j.2 (pick j).1⟩ =
          clauseLitPol Φ j.1 (pick j).1 := by
      have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2))
      dsimp only [pick]; split_ifs with h0 h1
      · simp [clauseLitVar, clauseLitPol, h0]
      · simp [clauseLitVar, clauseLitPol, h1]
      · have h2 : τ (Φ.clauses[j.1]'j.2).2.2.1 = (Φ.clauses[j.1]'j.2).2.2.2 := by tauto
        simp [clauseLitVar, clauseLitPol, h2]
    let φ : BaseVert Φ → Bool
      | Sum.inl (i, _, role) =>
          if role = 0 then τ i else if role = 1 then !(τ i) else if role = 2 then true else false
      | Sum.inr (j, role) =>
          if hr : role.1 < 3 then decide (role.1 = (pick j).1)
          else if role.1 - 3 = (pick j).1 then false
          else decide (τ ⟨clauseLitVar Φ j.1 (role.1 - 3), clauseLitVar_lt j.2 (role.1 - 3)⟩ =
            clauseLitPol Φ j.1 (role.1 - 3))
    refine ⟨φ, ?_⟩
    rw [isOneInThreeColoring_def]
    intro e he
    simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with (((⟨⟨i, s, t⟩, rfl⟩ | ⟨⟨i, s⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨j, r⟩, rfl⟩)
    · have hbt := blockTriple_ne t
      exact (card_filter_triple_eq_one_iff (sum_inl3_role_ne hbt.1)
        (sum_inl3_role_ne hbt.2.1) (sum_inl3_role_ne hbt.2.2) φ).mpr
        (by fin_cases t <;> (dsimp [φ, blockTriple]; cases τ i <;> rfl))
    · have h15 : (Sum.inl (i, ⟨s.1, by omega⟩, 1) : BaseVert Φ) ≠
          Sum.inl (i, ⟨s.1, by omega⟩, 5) := sum_inl3_role_ne (by decide)
      have h10 : (Sum.inl (i, ⟨s.1, by omega⟩, 1) : BaseVert Φ) ≠
          Sum.inl (i, ⟨s.1 + 1, by omega⟩, 0) := by
        intro h; have := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2; revert this; decide
      have h50 : (Sum.inl (i, ⟨s.1, by omega⟩, 5) : BaseVert Φ) ≠
          Sum.inl (i, ⟨s.1 + 1, by omega⟩, 0) := by
        intro h; have := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2; revert this; decide
      exact (card_filter_triple_eq_one_iff h15 h10 h50 φ).mpr (by dsimp [φ]; cases τ i <;> rfl)
    · exact (card_filter_triple_eq_one_iff (sum_inr_role_ne (by decide))
        (sum_inr_role_ne (by decide)) (sum_inr_role_ne (by decide)) φ).mpr
        (by dsimp [φ]; generalize pick j = pk; fin_cases pk <;> rfl)
    · refine (card_filter_triple_eq_one_iff (by simp) (by simp)
        (by intro h; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega) φ).mpr ?_
      dsimp only [φ]
      rw [dite_eq_left r.2, dite_eq_right (by omega), show r.1 + 3 - 3 = r.1 by omega]
      have hφa : (if (if clauseLitPol Φ j.1 r.1 then (1 : Fin 6) else 0) = 0 then
            τ ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩
          else if (if clauseLitPol Φ j.1 r.1 then (1 : Fin 6) else 0) = 1 then
            !(τ ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩)
          else if (if clauseLitPol Φ j.1 r.1 then (1 : Fin 6) else 0) = 2 then true else false) =
          !(decide (τ ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩ =
            clauseLitPol Φ j.1 r.1)) := by
        cases clauseLitPol Φ j.1 r.1 <;>
          cases τ ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩ <;> rfl
      rw [hφa]
      by_cases hrp : r.1 = (pick j).1
      · have hp := hpick j
        have heq_lt : (⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩ : Fin Φ.numVars) =
            ⟨clauseLitVar Φ j.1 (pick j).1, clauseLitVar_lt j.2 (pick j).1⟩ := by
          simp [hrp]
        have hpol : clauseLitPol Φ j.1 r.1 = clauseLitPol Φ j.1 (pick j).1 := by simp [hrp]
        rw [heq_lt, hpol, hp]
        simp [hrp, exactlyOneTrue]
      · simp only [hrp, decide_false, ite_false]
        cases decide (τ ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩ =
          clauseLitPol Φ j.1 r.1) <;> rfl

/-- Ordered triple predicate for `H₀(Φ)` on `Fin (baseNumVerts Φ)`. -/
def baseOrdEdge (Φ : ThreeSATInstance) (a b c : ℕ) : Bool :=
  let S := 3 * Φ.clauses.length; let V := baseVarVerts Φ; let N := baseNumVerts Φ
  decide (a < b ∧ b < c ∧ c < V ∧ a / 6 = b / 6 ∧ b / 6 = c / 6 ∧
    ((a % 6 = 2 ∧ b % 6 = 3 ∧ c % 6 = 4) ∨ (a % 6 = 2 ∧ b % 6 = 3 ∧ c % 6 = 5) ∨
     (a % 6 = 2 ∧ b % 6 = 4 ∧ c % 6 = 5) ∨ (a % 6 = 0 ∧ b % 6 = 1 ∧ c % 6 = 4))) ||
  decide (a < b ∧ b < c ∧ c < V ∧ a / 6 = b / 6 ∧ a % 6 = 1 ∧ b % 6 = 5 ∧ c % 6 = 0 ∧
    c / 6 = a / 6 + 1 ∧ (a / 6) % S + 1 < S) ||
  decide (V ≤ a ∧ a < b ∧ b < c ∧ c < N ∧ (a - V) / 6 = (b - V) / 6 ∧
    (b - V) / 6 = (c - V) / 6 ∧ (a - V) % 6 = 0 ∧ (b - V) % 6 = 1 ∧ (c - V) % 6 = 2) ||
  decide (a < V ∧ V ≤ b ∧ b < c ∧ c < N ∧ (b - V) / 6 = (c - V) / 6 ∧ (b - V) % 6 < 3 ∧
    (c - V) % 6 = (b - V) % 6 + 3 ∧
    a = 6 * (clauseLitVar Φ ((b - V) / 6) ((b - V) % 6) * S +
      (3 * ((b - V) / 6) + (b - V) % 6)) +
      cond (clauseLitPol Φ ((b - V) / 6) ((b - V) % 6)) 1 0)

lemma baseOrdEdge_def (Φ : ThreeSATInstance) (a b c : ℕ) :
    baseOrdEdge Φ a b c =
      (let S := 3 * Φ.clauses.length; let V := baseVarVerts Φ; let N := baseNumVerts Φ
       decide (a < b ∧ b < c ∧ c < V ∧ a / 6 = b / 6 ∧ b / 6 = c / 6 ∧
         ((a % 6 = 2 ∧ b % 6 = 3 ∧ c % 6 = 4) ∨ (a % 6 = 2 ∧ b % 6 = 3 ∧ c % 6 = 5) ∨
          (a % 6 = 2 ∧ b % 6 = 4 ∧ c % 6 = 5) ∨ (a % 6 = 0 ∧ b % 6 = 1 ∧ c % 6 = 4))) ||
       decide (a < b ∧ b < c ∧ c < V ∧ a / 6 = b / 6 ∧ a % 6 = 1 ∧ b % 6 = 5 ∧ c % 6 = 0 ∧
         c / 6 = a / 6 + 1 ∧ (a / 6) % S + 1 < S) ||
       decide (V ≤ a ∧ a < b ∧ b < c ∧ c < N ∧ (a - V) / 6 = (b - V) / 6 ∧
         (b - V) / 6 = (c - V) / 6 ∧ (a - V) % 6 = 0 ∧ (b - V) % 6 = 1 ∧ (c - V) % 6 = 2) ||
       decide (a < V ∧ V ≤ b ∧ b < c ∧ c < N ∧ (b - V) / 6 = (c - V) / 6 ∧ (b - V) % 6 < 3 ∧
         (c - V) % 6 = (b - V) % 6 + 3 ∧
         a = 6 * (clauseLitVar Φ ((b - V) / 6) ((b - V) % 6) * S +
           (3 * ((b - V) / 6) + (b - V) % 6)) +
           cond (clauseLitPol Φ ((b - V) / 6) ((b - V) % 6)) 1 0)) := by rfl

/-- The `Fin`-indexed bounded-degree `3`-SAT hypergraph $H_0(\Phi)$ on `Fin (baseNumVerts Φ)`. -/
def baseSatHypergraph {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    TauCeti.UniformHypergraph 3 (Fin (baseNumVerts Φ)) :=
  (baseH Φ).mapEquiv (baseEquiv hm)

/-- Vertex `u` of `baseSatHypergraph hm` has exact degree `baseDegree Φ u.1`. -/
theorem baseSatHypergraph_degree {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (u : Fin (baseNumVerts Φ)) :
    (baseSatHypergraph hm).degree u = baseDegree Φ u.1 := by
  rw [baseSatHypergraph, degree_mapEquiv, baseH_degree hm, Equiv.apply_symm_apply]

/-- `baseSatHypergraph hm` has a `1`-in-`3`-colouring iff `Φ ∈ threeSATLanguage`. -/
theorem baseSatHypergraph_hasOneInThreeColoring_iff {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) :
    HasOneInThreeColoring (baseSatHypergraph hm) ↔ Φ ∈ threeSATLanguage := by
  rw [baseSatHypergraph, hasOneInThreeColoring_mapEquiv_iff, baseH_hasOneInThreeColoring_iff hm]

/-- Closed-form triple membership characterization of `baseSatHypergraph hm`. -/
theorem baseSatHypergraph_triple_mem_iff {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (a b c : Fin (baseNumVerts Φ)) :
    ({a, b, c} : Finset (Fin (baseNumVerts Φ))) ∈ (baseSatHypergraph hm).edges ↔
      symOrdPred (baseOrdEdge Φ) a.1 b.1 c.1 = true := by
  have hmem : ∀ e : Finset (Fin (baseNumVerts Φ)),
      e ∈ (baseSatHypergraph hm).edges ↔
        ∃ x y z : Fin (baseNumVerts Φ), baseOrdEdge Φ x.1 y.1 z.1 = true ∧ e = {x, y, z} := by
    intro e
    rw [baseSatHypergraph, TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff]
    constructor
    · intro he
      simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
      have hmap (u₁ u₂ u₃ : BaseVert Φ) (h : e.map (baseEquiv hm).symm.toEmbedding = {u₁, u₂, u₃}) :
          e = {baseEquiv hm u₁, baseEquiv hm u₂, baseEquiv hm u₃} := by
        ext v; have hv := congrArg ((baseEquiv hm).symm v ∈ ·) h
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq,
          exists_eq_right, Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Equiv.apply_symm_apply] at hv
        rw [hv, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rcases he with (((⟨⟨i, s, t⟩, h⟩ | ⟨⟨i, s⟩, h⟩) | ⟨j, h⟩) | ⟨⟨j, r⟩, h⟩)
      · refine ⟨baseEquiv hm (Sum.inl (i, s, (blockTriple t).1)),
          baseEquiv hm (Sum.inl (i, s, (blockTriple t).2.1)),
          baseEquiv hm (Sum.inl (i, s, (blockTriple t).2.2)), ?_, hmap _ _ _ h.symm⟩
        have hlt : 6 * (i.1 * (3 * Φ.clauses.length) + s.1) + 5 < baseVarVerts Φ := by
          have := mul_add_lt_mul i.2 s.2
          dsimp [baseVarVerts]; omega
        rw [baseOrdEdge_def]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        fin_cases t <;>
          (left; left; left
           simp only [baseEquiv_inl_val, blockTriple]; omega)
      · refine ⟨baseEquiv hm (Sum.inl (i, ⟨s.1, by omega⟩, 1)),
          baseEquiv hm (Sum.inl (i, ⟨s.1, by omega⟩, 5)),
          baseEquiv hm (Sum.inl (i, ⟨s.1 + 1, by omega⟩, 0)), ?_, hmap _ _ _ h.symm⟩
        have hlt : 6 * (i.1 * (3 * Φ.clauses.length) + (s.1 + 1)) < baseVarVerts Φ := by
          have := mul_add_lt_mul i.2 (show s.1 + 1 < 3 * Φ.clauses.length by omega)
          dsimp [baseVarVerts]; omega
        have hs_lt : s.1 < 3 * Φ.clauses.length := by have := s.2; omega
        have hdm := div_mod_lin (i := i.1) hs_lt
        rw [baseOrdEdge_def]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; left; right
        simp only [baseEquiv_inl_val, Fin.val_one, Fin.val_zero, show (5 : Fin 6).1 = 5 from rfl]
        refine ⟨by omega, by omega, hlt, by omega, by omega, by omega, by omega, by omega, ?_⟩
        have hs' : (6 * (i.1 * (3 * Φ.clauses.length) + s.1) + 1) / 6 =
            i.1 * (3 * Φ.clauses.length) + s.1 := by omega
        rw [hs', hdm.2]; have := s.2; omega
      · refine ⟨baseEquiv hm (Sum.inr (j, 0)), baseEquiv hm (Sum.inr (j, 1)),
          baseEquiv hm (Sum.inr (j, 2)), ?_, hmap _ _ _ h.symm⟩
        rw [baseOrdEdge_def]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; right
        rw [baseEquiv_inr_val, baseEquiv_inr_val, baseEquiv_inr_val]
        simp only [baseNumVerts, Fin.val_zero, Fin.val_one, show (2 : Fin 6).1 = 2 from rfl]
        omega
      · refine ⟨baseEquiv hm (Sum.inl (⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩,
            ⟨3 * j.1 + r.1, by omega⟩, if clauseLitPol Φ j.1 r.1 then 1 else 0)),
          baseEquiv hm (Sum.inr (j, ⟨r.1, by omega⟩)),
          baseEquiv hm (Sum.inr (j, ⟨r.1 + 3, by omega⟩)), ?_, hmap _ _ _ h.symm⟩
        have hlt : 6 * (clauseLitVar Φ j.1 r.1 * (3 * Φ.clauses.length) + (3 * j.1 + r.1)) +
            (if clauseLitPol Φ j.1 r.1 = true then (1 : Fin 6) else 0).1 < baseVarVerts Φ := by
          have := mul_add_lt_mul (clauseLitVar_lt j.2 r.1)
            (show 3 * j.1 + r.1 < 3 * Φ.clauses.length by omega)
          dsimp [baseVarVerts]; split_ifs <;> simp <;> omega
        rw [baseOrdEdge_def]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [baseEquiv_inl_val, baseEquiv_inr_val, baseEquiv_inr_val]
        dsimp only [Fin.val_mk]
        have hd1 : (baseVarVerts Φ + 6 * j.1 + r.1 - baseVarVerts Φ) / 6 = j.1 := by omega
        have hm1 : (baseVarVerts Φ + 6 * j.1 + r.1 - baseVarVerts Φ) % 6 = r.1 := by omega
        have hd2 : (baseVarVerts Φ + 6 * j.1 + (r.1 + 3) - baseVarVerts Φ) / 6 = j.1 := by omega
        have hm2 : (baseVarVerts Φ + 6 * j.1 + (r.1 + 3) - baseVarVerts Φ) % 6 = r.1 + 3 := by omega
        rw [hd1, hm1, hd2, hm2]
        have hltb : baseVarVerts Φ + 6 * j.1 + (r.1 + 3) < baseNumVerts Φ := by
          dsimp [baseNumVerts]; omega
        refine ⟨hlt, by omega, by omega, hltb, rfl, r.2, rfl, ?_⟩
        cases clauseLitPol Φ j.1 r.1 <;> rfl
    · rintro ⟨x, y, z, hord, rfl⟩
      simp only [baseOrdEdge, Bool.or_eq_true, decide_eq_true_eq] at hord
      have hmap : ({x, y, z} : Finset (Fin (baseNumVerts Φ))).map (baseEquiv hm).symm.toEmbedding =
          {(baseEquiv hm).symm x, (baseEquiv hm).symm y, (baseEquiv hm).symm z} := by
        ext v; simp
      rw [hmap]
      simp only [baseH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rcases hord with ((h | h) | h) | h
      · have hxV : x.1 < baseVarVerts Φ := by omega
        have hyV : y.1 < baseVarVerts Φ := by omega
        have hq : x.1 / 6 < Φ.numVars * (3 * Φ.clauses.length) := by
          dsimp [baseVarVerts] at hxV; omega
        let i : Fin Φ.numVars := ⟨(x.1 / 6) / (3 * Φ.clauses.length),
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hq⟩
        let s : Fin (3 * Φ.clauses.length) := ⟨(x.1 / 6) % (3 * Φ.clauses.length),
          Nat.mod_lt _ (by omega)⟩
        have hsym (u : Fin (baseNumVerts Φ)) (huV : u.1 < baseVarVerts Φ)
            (hq' : u.1 / 6 = x.1 / 6) :
            (baseEquiv hm).symm u = Sum.inl (i, s, ⟨u.1 % 6, Nat.mod_lt _ (by omega)⟩) := by
          dsimp [baseEquiv]; rw [dite_eq_left huV]; simp [i, s, hq']
        rw [hsym x hxV rfl, hsym y hyV h.2.2.2.1.symm,
          hsym z h.2.2.1 (h.2.2.2.1.trans h.2.2.2.2.1).symm]
        left; left; left
        rcases h.2.2.2.2.2 with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
        · exact ⟨(i, s, 0), by simp [mkConstE, blockTriple, r1, r2, r3]⟩
        · exact ⟨(i, s, 1), by simp [mkConstE, blockTriple, r1, r2, r3]⟩
        · exact ⟨(i, s, 2), by simp [mkConstE, blockTriple, r1, r2, r3]⟩
        · exact ⟨(i, s, 3), by simp [mkConstE, blockTriple, r1, r2, r3]⟩
      · have hxV : x.1 < baseVarVerts Φ := by omega
        have hyV : y.1 < baseVarVerts Φ := by omega
        have hq : x.1 / 6 < Φ.numVars * (3 * Φ.clauses.length) := by
          dsimp [baseVarVerts] at hxV; omega
        let i : Fin Φ.numVars := ⟨(x.1 / 6) / (3 * Φ.clauses.length),
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hq⟩
        let s : Fin (3 * Φ.clauses.length - 1) := ⟨(x.1 / 6) % (3 * Φ.clauses.length), by omega⟩
        have hdm : (z.1 / 6) / (3 * Φ.clauses.length) = i.1 ∧
            (z.1 / 6) % (3 * Φ.clauses.length) = s.1 + 1 := by
          rw [h.2.2.2.2.2.2.2.1]
          have heq : x.1 / 6 + 1 = i.1 * (3 * Φ.clauses.length) + (s.1 + 1) := by
            have := Nat.div_add_mod (x.1 / 6) (3 * Φ.clauses.length)
            rw [Nat.mul_comm (3 * Φ.clauses.length)] at this
            dsimp [i, s]; omega
          rw [heq]; exact div_mod_lin (i := i.1) h.2.2.2.2.2.2.2.2
        left; left; right; refine ⟨(i, s), ?_⟩
        dsimp [baseEquiv, mkChainE]
        rw [dite_eq_left hxV, dite_eq_left hyV, dite_eq_left h.2.2.1]
        simp [i, s, h.2.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hdm.1, hdm.2]
      · left; right
        let j : Fin Φ.clauses.length := ⟨(x.1 - baseVarVerts Φ) / 6, by
          dsimp [baseNumVerts] at h; omega⟩
        refine ⟨j, ?_⟩; dsimp [baseEquiv, mkSelE]
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega)]
        simp [j, h.2.2.2.2.1.symm, (h.2.2.2.2.1.trans h.2.2.2.2.2.1).symm,
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
      · right
        let j : Fin Φ.clauses.length := ⟨(y.1 - baseVarVerts Φ) / 6, by
          dsimp [baseNumVerts] at h; omega⟩
        let r : Fin 3 := ⟨(y.1 - baseVarVerts Φ) % 6, h.2.2.2.2.2.1⟩
        refine ⟨(j, r), ?_⟩; dsimp [baseEquiv, mkLitE]
        rw [dite_eq_left h.1, dite_eq_right (by omega), dite_eq_right (by omega)]
        have hx_eq : x.1 =
            (clauseLitVar Φ j.1 r.1 * (3 * Φ.clauses.length) + (3 * j.1 + r.1)) * 6 +
              (if clauseLitPol Φ j.1 r.1 then 1 else 0) := by
          have := h.2.2.2.2.2.2.2
          rw [Nat.mul_comm 6] at this
          simpa [j, r, Bool.cond_eq_ite] using this
        have hplt : (if clauseLitPol Φ j.1 r.1 then 1 else 0) < 6 := by split_ifs <;> omega
        have hx6 := div_mod_lin (i := clauseLitVar Φ j.1 r.1 * (3 * Φ.clauses.length) +
          (3 * j.1 + r.1)) hplt
        rw [← hx_eq] at hx6
        have hs3 : 3 * j.1 + r.1 < 3 * Φ.clauses.length := by
          have hjlt : j.1 < Φ.clauses.length := j.2
          have hrlt : r.1 < 3 := r.2
          omega
        have hdm := div_mod_lin (i := clauseLitVar Φ j.1 r.1) hs3
        have hmod : (⟨x.1 % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            if clauseLitPol Φ j.1 r.1 then 1 else 0 := by
          apply Fin.ext; simp only [hx6.2]; split_ifs <;> rfl
        have hjz : (z.1 - baseVarVerts Φ) / 6 = j.1 := h.2.2.2.2.1.symm
        have hrz : (z.1 - baseVarVerts Φ) % 6 = r.1 + 3 := h.2.2.2.2.2.2.1
        have hs_eq : (⟨(x.1 / 6) % (3 * Φ.clauses.length), Nat.mod_lt _ (by omega)⟩ :
            Fin (3 * Φ.clauses.length)) = ⟨3 * j.1 + r.1, hs3⟩ :=
          Fin.ext (by dsimp only; rw [hx6.1, hdm.2])
        have hi_eq : (⟨(x.1 / 6) / (3 * Φ.clauses.length),
            (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
              have hxV := h.1; dsimp [baseVarVerts] at hxV; omega)⟩ :
            Fin Φ.numVars) = ⟨clauseLitVar Φ j.1 r.1, clauseLitVar_lt j.2 r.1⟩ :=
          Fin.ext (by dsimp only; rw [hx6.1, hdm.1])
        have hpin_eq : (⟨x.1 % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            if clauseLitPol Φ j.1 r.1 then 1 else 0 := hmod
        have hy_eq : (⟨(y.1 - baseVarVerts Φ) / 6,
            by have := y.2; dsimp [baseNumVerts] at this; omega⟩ : Fin Φ.clauses.length) = j :=
          Fin.ext rfl
        have hyr_eq : (⟨(y.1 - baseVarVerts Φ) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨r.1, by omega⟩ := Fin.ext rfl
        have hz_eq : (⟨(z.1 - baseVarVerts Φ) / 6,
            by have := z.2; dsimp [baseNumVerts] at this; omega⟩ : Fin Φ.clauses.length) = j :=
          Fin.ext hjz
        have hzr_eq : (⟨(z.1 - baseVarVerts Φ) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨r.1 + 3, by omega⟩ := Fin.ext hrz
        rw [hi_eq, hs_eq, hpin_eq, hy_eq, hyr_eq, hz_eq, hzr_eq]
  rw [hmem]; simp only [symOrdPred, Bool.or_eq_true]
  constructor
  · rintro ⟨x, y, z, hord, heq⟩
    have hlt : x.1 < y.1 ∧ y.1 < z.1 := by
      simp only [baseOrdEdge, Bool.or_eq_true, decide_eq_true_eq] at hord
      rcases hord with ((h | h) | h) | h <;> omega
    have hm' : ∀ u, u ∈ ({a, b, c} : Finset (Fin (baseNumVerts Φ))) ↔ u ∈ ({x, y, z} : Finset _) :=
      fun u ↦ by rw [heq]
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
