module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine W. Bang, Vanessa Didelez, "Do we
   become wiser with time? On causal equivalence with tiered background knowledge",
   arXiv:2306.01638 (v1), https://arxiv.org/abs/2306.01638. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01638.Properties

/-!
# Meek-1-Initial Characterization of Tiered MPDAGs (`arXiv:2306.01638v1`, Section 4 & Supplement E)

Formalizes the first-cross-tier predicates, unimodality along unshielded undirected paths,
fully shielded edge characterizations, and sharp graphical criteria for tiered MPDAG equivalence
and informativeness via Meek-1-initial cross-tier edges.

## Main declarations

- First cross-tier predicates: `IsFirstCrossTierForward`, `IsFirstCrossTierOnPath`,
  `isFirstCrossTierForward_unique`, `isFirstCrossTierOnPath_at_most_two`.
- Unimodality and path propagation: `isUnshieldedPath_tier_unimodal`,
  `firstCrossTierOnPath_isMin_tier`, `isForcedByTieredPath_iff_exists_meek1Initial`.
- Sharp Theorem 2 and Corollary 4 characterizations (`README.md#formalization-notes`):
  `knowledgeEquiv_tiered_iff_meek1Initial`, `isMoreInformative_tiered_iff_meek1Initial`,
  `isStrictlyMoreInformative_tiered_iff_meek1Initial`.
- Fully shielded edges: `isFullyShieldedEdge_digon_not_forced_by_meek1`,
  `isFullyShieldedEdge_not_forced_by_meek1`,
  `essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge_digon`,
  `essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 4, Section 4.1,
  Section 4.2, and Supplement Section E.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Function Relation

namespace Papers.arxiv_2306_01638

section FirstCrossTierAndUnimodality
variable {V : Type*}

/-- `u → v` is the first cross-tier edge encountered moving forward along `π` in `C.digon`. -/
def IsFirstCrossTierForward (C : MixedGraph V) (τ : TieredOrdering V) (π : List V)
    (u v : V) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < π.length,
    π[i]'(by omega) = u ∧ π[i + 1]'hi = v ∧ (tieredUndirected C τ).arc u v ∧
      ∀ k : ℕ, (hk : k < i) →
        ¬ (tieredUndirected C τ).arc (π[k]'(by omega)) (π[k + 1]'(by omega))

/-- Definitional unfolding of `IsFirstCrossTierForward`. -/
lemma isFirstCrossTierForward_def (C : MixedGraph V) (τ : TieredOrdering V) (π : List V)
    (u v : V) :
    IsFirstCrossTierForward C τ π u v =
      (∃ i : ℕ, ∃ hi : i + 1 < π.length,
        π[i]'(by omega) = u ∧ π[i + 1]'hi = v ∧ (tieredUndirected C τ).arc u v ∧
          ∀ k : ℕ, (hk : k < i) →
            ¬ (tieredUndirected C τ).arc (π[k]'(by omega)) (π[k + 1]'(by omega))) := by
  with_unfolding_all rfl

/-- Characterization of `IsFirstCrossTierForward`. -/
theorem isFirstCrossTierForward_iff {C : MixedGraph V} {τ : TieredOrdering V} {π : List V}
    {u v : V} :
    IsFirstCrossTierForward C τ π u v ↔
      ∃ i : ℕ, ∃ hi : i + 1 < π.length,
        π[i]'(by omega) = u ∧ π[i + 1]'hi = v ∧ (tieredUndirected C τ).arc u v ∧
          ∀ k : ℕ, (hk : k < i) →
            ¬ (tieredUndirected C τ).arc (π[k]'(by omega)) (π[k + 1]'(by omega)) := by
  rw [isFirstCrossTierForward_def]

/-- `u → v` is a first cross-tier edge on `π`, encountered either moving forward along `π` or
moving backward along `π.reverse`. -/
def IsFirstCrossTierOnPath (C : MixedGraph V) (τ : TieredOrdering V) (π : List V)
    (u v : V) : Prop :=
  IsFirstCrossTierForward C τ π u v ∨ IsFirstCrossTierForward C τ π.reverse u v

/-- Definitional unfolding of `IsFirstCrossTierOnPath`. -/
lemma isFirstCrossTierOnPath_def (C : MixedGraph V) (τ : TieredOrdering V) (π : List V)
    (u v : V) :
    IsFirstCrossTierOnPath C τ π u v =
      (IsFirstCrossTierForward C τ π u v ∨ IsFirstCrossTierForward C τ π.reverse u v) := by
  with_unfolding_all rfl

/-- Characterization of `IsFirstCrossTierOnPath`. -/
@[simp, grind =] theorem isFirstCrossTierOnPath_iff {C : MixedGraph V} {τ : TieredOrdering V}
    {π : List V} {u v : V} :
    IsFirstCrossTierOnPath C τ π u v ↔
      IsFirstCrossTierForward C τ π u v ∨ IsFirstCrossTierForward C τ π.reverse u v := by
  rw [isFirstCrossTierOnPath_def]

/-- Reversing `π` preserves `IsFirstCrossTierOnPath`. -/
theorem isFirstCrossTierOnPath_reverse_iff {C : MixedGraph V} {τ : TieredOrdering V}
    {π : List V} {u v : V} :
    IsFirstCrossTierOnPath C τ π.reverse u v ↔ IsFirstCrossTierOnPath C τ π u v := by
  simp only [isFirstCrossTierOnPath_iff, List.reverse_reverse, or_comm]

/-- At most one oriented pair `(u, v)` can satisfy `IsFirstCrossTierForward C τ π u v`. -/
theorem isFirstCrossTierForward_unique {C : MixedGraph V} {τ : TieredOrdering V} {π : List V}
    {u₁ v₁ u₂ v₂ : V} (h₁ : IsFirstCrossTierForward C τ π u₁ v₁)
    (h₂ : IsFirstCrossTierForward C τ π u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨i₁, hi₁, rfl, rfl, ha₁, hm₁⟩ := isFirstCrossTierForward_iff.mp h₁
  obtain ⟨i₂, hi₂, rfl, rfl, ha₂, hm₂⟩ := isFirstCrossTierForward_iff.mp h₂
  rcases Nat.lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact (hm₂ i₁ hlt ha₁).elim
  · exact ⟨rfl, rfl⟩
  · exact (hm₁ i₂ hgt ha₂).elim

/-- At most two oriented edges on any path `π` can satisfy `IsFirstCrossTierOnPath`. -/
theorem isFirstCrossTierOnPath_at_most_two {C : MixedGraph V} {τ : TieredOrdering V}
    {π : List V} {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h₁ : IsFirstCrossTierOnPath C τ π u₁ v₁) (h₂ : IsFirstCrossTierOnPath C τ π u₂ v₂)
    (h₃ : IsFirstCrossTierOnPath C τ π u₃ v₃) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = u₃ ∧ v₁ = v₃) ∨ (u₂ = u₃ ∧ v₂ = v₃) := by
  rcases isFirstCrossTierOnPath_iff.mp h₁ with h1 | h1 <;>
    rcases isFirstCrossTierOnPath_iff.mp h₂ with h2 | h2 <;>
    rcases isFirstCrossTierOnPath_iff.mp h₃ with h3 | h3 <;>
    first
    | exact .inl (isFirstCrossTierForward_unique h1 h2)
    | exact .inr (.inl (isFirstCrossTierForward_unique h1 h3))
    | exact .inr (.inr (isFirstCrossTierForward_unique h2 h3))

private lemma not_underlying_of_digon_reachable {C : MixedGraph V} (hC : C.IsChainGraph)
    {u v : V} (hreach : C.digon.Reachable u v) (hnd : ¬ C.digon.Adj u v) :
    ¬ C.underlyingGraph.Adj u v := by
  rw [C.underlyingGraph_adj]; rintro (hd | ha | ha)
  exacts [hnd hd, hC.not_arc_of_digon_reachable hreach ha,
    hC.not_arc_of_digon_reachable hreach.symm ha]

/-- Any unshielded path in `C.digon` of a chain graph `C` is also an unshielded path in `C`. -/
theorem isUnshieldedPath_of_isUnshieldedPath_digon {C : MixedGraph V} (hchain : C.IsChainGraph)
    {π : List V} (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) :
    IsUnshieldedPath C π := by
  rcases isUnshieldedPath_iff.mp hπ with ⟨hsimp, hunsh⟩
  rcases isSimplePath_iff.mp hsimp with ⟨hne, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep hunsh
  refine isUnshieldedPath_iff.mpr ⟨isSimplePath_iff.mpr ⟨hne, hnodup, fun i hi ↦
    C.adj_underlyingGraph_of_digon (hstep i hi)⟩, fun i hi ↦ ?_⟩
  exact not_underlying_of_digon_reachable hchain
    ((hstep i (by omega)).reachable.trans (hstep (i + 1) hi).reachable) (hunsh i hi)

/-- Reversing `π` preserves `IsSimplePath (MixedGraph.ofSimpleGraph H)`. -/
theorem isSimplePath_digon_reverse_iff {H : SimpleGraph V} {π : List V} :
    IsSimplePath (MixedGraph.ofSimpleGraph H) π.reverse ↔
      IsSimplePath (MixedGraph.ofSimpleGraph H) π := by
  suffices h : ∀ {ρ : List V}, IsSimplePath (MixedGraph.ofSimpleGraph H) ρ →
      IsSimplePath (MixedGraph.ofSimpleGraph H) ρ.reverse from ⟨fun hr ↦ by simpa using h hr, h⟩
  intro ρ hρ; rcases isSimplePath_iff.mp hρ with ⟨hne, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  refine isSimplePath_iff.mpr ⟨mt List.reverse_eq_nil_iff.mp hne,
    List.nodup_reverse.mpr hnodup, fun i hi ↦ ?_⟩
  simp only [List.length_reverse] at hi
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph, List.getElem_reverse]
  simpa only [show ρ.length - 1 - (i + 1) + 1 = ρ.length - 1 - i by omega] using
    (hstep (ρ.length - 1 - (i + 1)) (by omega)).symm

/-- Reversing `π` preserves `IsUnshieldedPath (MixedGraph.ofSimpleGraph H)`. -/
theorem isUnshieldedPath_digon_reverse_iff {H : SimpleGraph V} {π : List V} :
    IsUnshieldedPath (MixedGraph.ofSimpleGraph H) π.reverse ↔
      IsUnshieldedPath (MixedGraph.ofSimpleGraph H) π := by
  suffices h : ∀ {ρ : List V}, IsUnshieldedPath (MixedGraph.ofSimpleGraph H) ρ →
      IsUnshieldedPath (MixedGraph.ofSimpleGraph H) ρ.reverse from ⟨fun hr ↦ by simpa using h hr, h⟩
  intro ρ hρ; rcases isUnshieldedPath_iff.mp hρ with ⟨hsimp, hunsh⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hunsh
  refine isUnshieldedPath_iff.mpr ⟨isSimplePath_digon_reverse_iff.mpr hsimp, fun i hi ↦ ?_⟩
  simp only [List.length_reverse] at hi
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph, List.getElem_reverse]; intro hadj
  exact hunsh (ρ.length - 1 - (i + 2)) (by omega)
    (by simpa only [show ρ.length - 1 - (i + 2) + 2 = ρ.length - 1 - i by omega] using hadj.symm)

private lemma toSimpleGraphInclusive_adj_iff {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-- If `D` shares the underlying skeleton of `G`, has arcs `u → w ← v`, and `u, v` are not
adjacent in `G`, then `u → w ← v` is an immorality in `D`. -/
theorem isImmorality_of_not_underlying {G : MixedGraph V} {D : Digraph V}
    (hsk : D.toSimpleGraphInclusive = G.underlyingGraph) {u w v : V} (hne : u ≠ v)
    (huw : D.Adj u w) (hvw : D.Adj v w) (hnuv : ¬ G.underlyingGraph.Adj u v) :
    D.IsImmorality u w v := by
  have hsk' : ¬ D.toSimpleGraphInclusive.Adj u v := hsk.symm ▸ hnuv
  rw [toSimpleGraphInclusive_adj_iff] at hsk'
  exact ⟨hne, huw, hvw, fun h1 ↦ hsk' ⟨hne, .inl h1⟩, fun h2 ↦ hsk' ⟨hne, .inr h2⟩⟩

/-- Along any unshielded path `π` in `C.digon` of a CPDAG `C`, if one step `i → i + 1` is oriented
forward in a DAG extension `D` of `C`, then all subsequent steps along `π` are also oriented
forward in `D`. -/
theorem digraph_adj_along_unshielded_from [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {D : Digraph V} (hrep : C.Represents D) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) {i : ℕ}
    (hi : i + 1 < π.length) (hDi : D.Adj (π[i]'(by omega)) (π[i + 1]'hi)) :
    ∀ k : ℕ, i ≤ k → (hk : k + 1 < π.length) → D.Adj (π[k]'(by omega)) (π[k + 1]'hk) := by
  have hπC := isUnshieldedPath_of_isUnshieldedPath_digon hC.isChainGraph hπ
  rcases isUnshieldedPath_iff.mp hπ with ⟨hsimp, _⟩
  rcases isSimplePath_iff.mp hsimp with ⟨_, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  have hunshC := (isUnshieldedPath_iff.mp hπC).2
  suffices key : ∀ d : ℕ, (hd : i + d + 1 < π.length) →
      D.Adj (π[i + d]'(by omega)) (π[i + d + 1]'hd) from fun k hik hk ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩; exact key d hk
  intro d; induction d with
  | zero => intro hd; simpa using hDi
  | succ d ih =>
    intro hd
    rcases hrep.adj_or_adj_of_digon (hstep (i + d + 1) hd) with h | h
    · exact h
    · have hne : π[i + d]'(by omega) ≠ π[i + d + 2]'hd := fun heq ↦ by
        have := hnodup.getElem_inj_iff.mp heq; omega
      have himm := isImmorality_of_not_underlying hrep.toSimpleGraphInclusive_eq hne
        (ih (by omega)) h (hunshC (i + d) hd)
      exact (C.disjoint_digon_arc (hstep (i + d) (by omega))
        (hrep.isVStructure_of_isImmorality himm).arc_left).elim

private lemma list_tier_le_of_step_le {f : V → ℕ} {π : List V} {a b : ℕ}
    (hab : a ≤ b) (hb : b < π.length)
    (h : ∀ k, a ≤ k → (hk : k + 1 < π.length) → k < b → f (π[k]'(by omega)) ≤ f (π[k + 1]'hk)) :
    f (π[a]'(by omega)) ≤ f (π[b]'hb) := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd; induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega) fun k h1 hk h2 ↦ h k h1 hk (by omega)).trans
      (h (a + d) (by omega) hb (by omega))

private lemma list_tier_le_of_step_ge {f : V → ℕ} {π : List V} {a b : ℕ}
    (hab : a ≤ b) (hb : b < π.length)
    (h : ∀ k, a ≤ k → (hk : k + 1 < π.length) → k < b → f (π[k + 1]'hk) ≤ f (π[k]'(by omega))) :
    f (π[b]'hb) ≤ f (π[a]'(by omega)) := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd; induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (h (a + d) (by omega) hb (by omega)).trans
      (ih (by omega) (by omega) fun k h1 hk h2 ↦ h k h1 hk (by omega))

private lemma reflTransGen_of_chain {R : V → V → Prop} {ξ : List V}
    (hR : ∀ k : ℕ, (hk : k + 1 < ξ.length) → R (ξ[k]'(by omega)) (ξ[k + 1]'hk))
    {a b : ℕ} (hab : a ≤ b) (hb : b < ξ.length) :
    ReflTransGen R (ξ[a]'(by omega)) (ξ[b]'hb) := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd; induction d with
  | zero => exact .refl
  | succ d ih => exact (ih (by omega) (by omega)).tail (hR (a + d) hb)

/-- Unimodality along unshielded undirected paths: once `τ` strictly increases along `π` at some
step `i`, it can never strictly decrease at any subsequent step `j > i`. -/
theorem isUnshieldedPath_tier_unimodal [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) :
    ∀ i j : ℕ, (hij : i < j) → (hj : j + 1 < π.length) →
      τ (π[i]'(by omega)) < τ (π[i + 1]'(by omega)) →
      ¬ τ (π[j + 1]'hj) < τ (π[j]'(by omega)) := by
  obtain ⟨D, hrep, henc⟩ := consistentWith_iff.mp hc
  have hstep := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hπ).1).2.2
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  intro i j hij hj hlt_i hlt_j
  have hDi : D.Adj (π[i]'(by omega)) (π[i + 1]'(by omega)) := by
    rcases hrep.adj_or_adj_of_digon (hstep i (by omega)) with h | h
    · exact h
    · exact absurd ((digraphEncodes_tieredKnowledge_iff D τ).mp henc h) (not_le_of_gt hlt_i)
  have hDj := digraph_adj_along_unshielded_from hC hrep hπ (by omega) hDi j hij.le hj
  exact not_le_of_gt hlt_j ((digraphEncodes_tieredKnowledge_iff D τ).mp henc hDj)

/-- Along an unshielded path `π` in `C.digon` starting with a strictly increasing step
`τ π[0] < τ π[1]`, every subsequent vertex `π[m]` (`1 ≤ m`) satisfies `τ π[0] < τ π[m]`. -/
theorem tier_lt_of_unimodal_zero [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) (h01 : 1 < π.length)
    (hlt : τ (π[0]'(by omega)) < τ (π[1]'h01)) :
    ∀ m : ℕ, 1 ≤ m → (hm : m < π.length) → τ (π[0]'(by omega)) < τ (π[m]'hm) := by
  intro m hm hm_len
  exact lt_of_lt_of_le hlt (list_tier_le_of_step_le (f := τ) hm hm_len
    fun k hk1 hk _ ↦ not_lt.mp (isUnshieldedPath_tier_unimodal hC hc hπ 0 k hk1 hk hlt))

private lemma firstCrossTierForward_isMin_tier [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) {u v : V}
    (hf : IsFirstCrossTierForward C τ π u v) : ∀ w ∈ π, τ u ≤ τ w := by
  obtain ⟨i, hi, hu, hv, harc, hmin⟩ := isFirstCrossTierForward_iff.mp hf
  have hstep := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hπ).1).2.2
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  have hlt_i : τ (π[i]'(by omega)) < τ (π[i + 1]'hi) := by
    rw [hu, hv]; exact ((tieredUndirected_arc C τ u v).mp harc).2
  intro w hw; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hw; rw [← hu]
  rcases le_total m i with hmi | him
  · exact list_tier_le_of_step_ge (f := τ) hmi (by omega) fun k _ hk hki ↦
      not_lt.mp fun hlt ↦ hmin k hki ((tieredUndirected_arc C τ _ _).mpr ⟨hstep k hk, hlt⟩)
  · rcases eq_or_lt_of_le him with rfl | him_lt
    · exact le_rfl
    · exact hlt_i.le.trans (list_tier_le_of_step_le (f := τ) (by omega : i + 1 ≤ m) hm
        fun k hki hk _ ↦
          not_lt.mp (isUnshieldedPath_tier_unimodal hC hc hπ i k (by omega) hk hlt_i))

/-- Any vertex `u` starting a first cross-tier edge `(u, v)` on an unshielded path `π` in
`C.digon` attains the minimum tier value along `π`. -/
theorem firstCrossTierOnPath_isMin_tier [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) {u v : V}
    (hf : IsFirstCrossTierOnPath C τ π u v) : ∀ w ∈ π, τ u ≤ τ w := by
  rcases isFirstCrossTierOnPath_iff.mp hf with hf_fwd | hf_rev
  · exact firstCrossTierForward_isMin_tier hC hc hπ hf_fwd
  · intro w hw
    exact firstCrossTierForward_isMin_tier hC hc (isUnshieldedPath_digon_reverse_iff.mpr hπ) hf_rev
      w (List.mem_reverse.mpr hw)

end FirstCrossTierAndUnimodality

section Meek1InitialCharacterization
variable {V : Type*}

/-- Any nonempty prefix `γ.take m` (`1 ≤ m`) of a simple path in `H` is a simple path in `H`. -/
theorem isSimplePath_digon_take {H : SimpleGraph V} {γ : List V}
    (hγ : IsSimplePath (MixedGraph.ofSimpleGraph H) γ) {m : ℕ} (hm : 1 ≤ m) :
    IsSimplePath (MixedGraph.ofSimpleGraph H) (γ.take m) := by
  rcases isSimplePath_iff.mp hγ with ⟨hne, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  refine isSimplePath_iff.mpr ⟨List.ne_nil_of_length_pos ?_, hnodup.sublist (List.take_sublist m γ),
    fun k hk ↦ ?_⟩
  · have := List.length_pos_of_ne_nil hne; rw [List.length_take]; omega
  · simp only [MixedGraph.underlyingGraph_ofSimpleGraph, List.getElem_take]
    rw [List.length_take] at hk; exact hstep k (by omega)

/-- Appending a fresh neighbor `w ∉ γ` of the last vertex of a nonempty simple path `γ` in `H`
yields a simple path `γ ++ [w]` in `H`. -/
theorem isSimplePath_digon_append_singleton {H : SimpleGraph V} {γ : List V}
    (hγ : IsSimplePath (MixedGraph.ofSimpleGraph H) γ) (hne : γ ≠ []) {w : V} (hw : w ∉ γ)
    (hadj : H.Adj (γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) w) :
    IsSimplePath (MixedGraph.ofSimpleGraph H) (γ ++ [w]) := by
  rcases isSimplePath_iff.mp hγ with ⟨_, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  refine isSimplePath_iff.mpr ⟨by simp,
    List.nodup_append.mpr ⟨hnodup, List.nodup_singleton w,
      fun a ha b hb heq ↦ hw (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩, fun k hk ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk_lt | hk_eq
  · rw [List.getElem_append_left hk_lt, List.getElem_append_left (by omega)]
    exact hstep k hk_lt
  · have hlast : k = γ.length - 1 := by omega
    subst hlast
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simpa using hadj

/-- Dropping a prefix (`p < ρ.length`) from an unshielded path `ρ` in `C.digon` preserves
unshieldedness. -/
theorem drop_unshieldedPath_digon {C : MixedGraph V} {ρ : List V}
    (hρ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) ρ) {p : ℕ} (hp : p < ρ.length) :
    IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) (ρ.drop p) := by
  rcases isUnshieldedPath_iff.mp hρ with ⟨hsimp, hunsh⟩
  rcases isSimplePath_iff.mp hsimp with ⟨_, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep hunsh
  refine isUnshieldedPath_iff.mpr ⟨isSimplePath_iff.mpr
    ⟨List.ne_nil_of_length_pos (by rw [List.length_drop]; omega),
      hnodup.sublist (List.drop_sublist p ρ), fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
  · simp only [MixedGraph.underlyingGraph_ofSimpleGraph, List.getElem_drop]
    simp only [List.length_drop] at hk; simpa only [Nat.add_assoc] using hstep (p + k) (by omega)
  · simp only [MixedGraph.underlyingGraph_ofSimpleGraph, List.getElem_drop]
    simp only [List.length_drop] at hk; simpa only [Nat.add_assoc] using hunsh (p + k) (by omega)

/-- Along an unshielded path `π` in `C.digon` whose first edge `π[0] → π[1]` is directed in
`essentialMPDAG C (tieredKnowledge τ)`, every subsequent edge `π[k] → π[k + 1]` is directed in
`essentialMPDAG C (tieredKnowledge τ)` by Meek's Rule 1. -/
theorem arc_along_unshielded_of_arc_head [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {π : List V}
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) (h2 : 2 ≤ π.length)
    (hhead : (essentialMPDAG C (tieredKnowledge τ)).arc (π[0]'(by omega)) (π[1]'(by omega))) :
    ∀ k : ℕ, (hk : k + 1 < π.length) →
      (essentialMPDAG C (tieredKnowledge τ)).arc (π[k]'(by omega)) (π[k + 1]'hk) := by
  let G := essentialMPDAG C (tieredKnowledge τ)
  have hm1 := essentialMPDAG_tiered_isMeek1Closed hC hc
  have hG_und : G.underlyingGraph = C.underlyingGraph := essentialMPDAG_underlyingGraph C _
  have hunshC := (isUnshieldedPath_iff.mp (isUnshieldedPath_of_isUnshieldedPath_digon
    hC.isChainGraph hπ)).2
  have hsimp := isSimplePath_iff.mp (isUnshieldedPath_iff.mp hπ).1
  have hstep := hsimp.2.2; simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  obtain ⟨D₀, hrep₀, henc₀⟩ := consistentWith_iff.mp hc
  have hG_rep : G.Represents D₀ := (essentialMPDAG_tiered_represents_iff hC hc).mpr ⟨hrep₀, henc₀⟩
  intro k hk; induction k with
  | zero => exact hhead
  | succ k ih =>
    have hc_dig : C.digon.Adj (π[k + 1]'(by omega)) (π[k + 2]'hk) := hstep (k + 1) hk
    rcases (G.underlyingGraph_adj _ _).mp
        (hG_und.symm ▸ C.adj_underlyingGraph_of_digon hc_dig) with hd | ha | ha
    · exact ((MixedGraph.isMeek1Closed_iff).mp hm1 (π[k + 1]'(by omega)) (π[k + 2]'hk)
        ((MixedGraph.meekRule1_iff).mpr
          ⟨hd, π[k]'(by omega), ih (by omega), hG_und.symm ▸ hunshC k hk⟩)).elim
    · exact ha
    · have hne : π[k]'(by omega) ≠ π[k + 2]'hk := fun heq ↦ by
        have := hsimp.2.1.getElem_inj_iff.mp heq; omega
      have himm := isImmorality_of_not_underlying hG_rep.toSimpleGraphInclusive_eq hne
        (hG_rep.adj_of_arc (ih (by omega))) (hG_rep.adj_of_arc ha) (hG_und.symm ▸ hunshC k hk)
      exact (C.disjoint_digon_arc (hstep k (by omega))
        (hrep₀.isVStructure_of_isImmorality himm).arc_left).elim

/-- Every arc of `tieredUndirected C τ` is an arc of `essentialMPDAG C (tieredKnowledge τ)` when
`τ` is consistent with `C`. -/
theorem arc_essentialMPDAG_of_tieredUndirected {C : MixedGraph V}
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {u v : V} (h : (tieredUndirected C τ).arc u v) :
    (essentialMPDAG C (tieredKnowledge τ)).arc u v := by
  rw [tieredUndirected_arc] at h; rw [essentialMPDAG_arc]
  refine ⟨C.adj_underlyingGraph_of_digon h.1, hc, fun D hrep henc ↦ ?_⟩
  rcases hrep.adj_or_adj_of_digon h.1 with huv | hvu
  · exact huv
  · exact absurd ((digraphEncodes_tieredKnowledge_iff D τ).mp henc hvu) (not_le_of_gt h.2)

/-- Two pieces of background knowledge yield `KnowledgeEquiv C K₁ K₂` whenever their semantic
MPDAGs have the exact same directed arcs. -/
theorem knowledgeEquiv_of_arc_iff {C : MixedGraph V} {K₁ K₂ : BackgroundKnowledge V}
    (h : ∀ u v : V, (essentialMPDAG C K₁).arc u v ↔ (essentialMPDAG C K₂).arc u v) :
    KnowledgeEquiv C K₁ K₂ := by
  rw [knowledgeEquiv_iff]; ext u v
  · simp only [essentialMPDAG_digon_adj]
    exact and_congr_right fun _ ↦ and_congr (not_congr (h u v)) (not_congr (h v u))
  · exact h u v

/-- Splicing two unshielded paths `σ` and `π` in `C.digon` along a shared directed edge
`σ[σ.length - 2] = π[0] → σ[σ.length - 1] = π[1]` in `essentialMPDAG C (tieredKnowledge τ)`
produces an unshielded path `σ.dropLast ++ π.tail` in `C.digon`. -/
theorem unshielded_splice_dropLast_tail [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {σ π : List V}
    (hσ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) σ) (hσ2 : 2 ≤ σ.length)
    (hσ_arc : (essentialMPDAG C (tieredKnowledge τ)).arc (σ[0]'(by omega)) (σ[1]'(by omega)))
    (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π) (hπ2 : 2 ≤ π.length)
    (hπ_arc : (essentialMPDAG C (tieredKnowledge τ)).arc (π[0]'(by omega)) (π[1]'(by omega)))
    (ha_eq : σ[σ.length - 2]'(by omega) = π[0]'(by omega))
    (hb_eq : σ[σ.length - 1]'(by omega) = π[1]'(by omega)) :
    let ρ := σ.dropLast ++ π.tail
    IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) ρ ∧
      ρ.length = σ.length + π.length - 2 ∧
      (∃ h : 1 < ρ.length, ρ[0]'(by omega) = σ[0]'(by omega) ∧
        ρ[1]'h = σ[1]'(by omega)) ∧
      (∃ h : 2 ≤ ρ.length,
        ρ[ρ.length - 2]'(by omega) = π[π.length - 2]'(by omega) ∧
        ρ[ρ.length - 1]'(by omega) = π[π.length - 1]'(by omega)) := by
  intro ρ
  have hσ_simp := isSimplePath_iff.mp (isUnshieldedPath_iff.mp hσ).1
  have hπ_simp := isSimplePath_iff.mp (isUnshieldedPath_iff.mp hπ).1
  have hσ_step := hσ_simp.2.2; have hπ_step := hπ_simp.2.2
  have hσ_unsh := (isUnshieldedPath_iff.mp hσ).2; have hπ_unsh := (isUnshieldedPath_iff.mp hπ).2
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hσ_step hπ_step hσ_unsh hπ_unsh
  obtain ⟨D, hrep, henc⟩ := consistentWith_iff.mp hc
  have hG_rep : (essentialMPDAG C (tieredKnowledge τ)).Represents D :=
    (essentialMPDAG_tiered_represents_iff hC hc).mpr ⟨hrep, henc⟩
  have hGσ := arc_along_unshielded_of_arc_head hC hc hσ hσ2 hσ_arc
  have hGπ := arc_along_unshielded_of_arc_head hC hc hπ hπ2 hπ_arc
  have hdisj : List.Disjoint σ.dropLast π.tail := by
    intro x hxσ hxπ
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxσ
    obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.mp hxπ
    rw [List.length_dropLast] at hk; rw [List.getElem_dropLast] at hkx
    rw [List.length_tail] at hm; rw [List.getElem_tail] at hmx
    have h1 : ReflTransGen D.Adj x (π[0]'(by omega)) := by
      rw [← ha_eq, ← hkx]
      exact reflTransGen_of_chain (fun j hj ↦ hG_rep.adj_of_arc (hGσ j hj))
        (by omega : k ≤ σ.length - 2) (by omega)
    have h2 : ReflTransGen D.Adj (π[1]'(by omega)) x := by
      rw [← hmx]
      exact reflTransGen_of_chain (fun j hj ↦ hG_rep.adj_of_arc (hGπ j hj))
        (by omega : 1 ≤ m + 1) (by omega)
    exact hrep.isAcyclic.not_transGen_self (π[0]'(by omega))
      (TransGen.head' (hG_rep.adj_of_arc (hGπ 0 (by omega))) (h2.trans h1))
  have hL : σ.dropLast.length = σ.length - 1 := List.length_dropLast
  have hρ_len : ρ.length = σ.length + π.length - 2 := by
    dsimp [ρ]; rw [List.length_append, hL, List.length_tail]; omega
  have hρ_left : ∀ k : ℕ, (hk : k ≤ σ.length - 1) → (hkρ : k < ρ.length) →
      ρ[k]'hkρ = σ[k]'(by omega) := by
    intro k hk hkρ; rcases lt_or_eq_of_le hk with hlt | rfl
    · dsimp [ρ]; rw [List.getElem_append_left (by rw [hL]; exact hlt), List.getElem_dropLast]
    · dsimp [ρ]; rw [List.getElem_append_right (by rw [hL]), List.getElem_tail]
      have hidx : σ.length - 1 - σ.dropLast.length + 1 = 1 := by rw [hL]; omega
      simp only [hidx]; exact hb_eq.symm
  have hρ_right : ∀ k : ℕ, (hk1 : σ.length - 2 ≤ k) → (hk2 : k < ρ.length) →
      ρ[k]'hk2 = π[k - (σ.length - 2)]'(by omega) := by
    intro k hk1 hk2; rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [hρ_left (σ.length - 2) (by omega) hk2, ha_eq]; simp only [Nat.sub_self]
    · dsimp [ρ]; rw [List.getElem_append_right (by rw [hL]; omega), List.getElem_tail]
      congr 1; rw [hL]; omega
  have hnodup_ρ : ρ.Nodup := List.nodup_append.mpr
    ⟨hσ_simp.2.1.sublist (List.dropLast_sublist σ), hπ_simp.2.1.sublist (List.tail_sublist π),
      fun _ hx _ hy heq ↦ hdisj hx (heq ▸ hy)⟩
  refine ⟨isUnshieldedPath_iff.mpr ⟨isSimplePath_iff.mpr ⟨List.ne_nil_of_length_pos (by omega),
      hnodup_ρ, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩, hρ_len, ⟨by omega, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩⟩
  · simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
    rcases le_or_gt (i + 1) (σ.length - 1) with hle | hgt
    · rw [hρ_left i (by omega) (by omega), hρ_left (i + 1) hle hi]; exact hσ_step i (by omega)
    · rw [hρ_right i (by omega) (by omega), hρ_right (i + 1) (by omega) hi]
      simpa only [show i + 1 - (σ.length - 2) = i - (σ.length - 2) + 1 by omega] using
        hπ_step (i - (σ.length - 2)) (by omega)
  · simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
    rcases le_or_gt (i + 2) (σ.length - 1) with hle | hgt
    · rw [hρ_left i (by omega) (by omega), hρ_left (i + 2) hle hi]; exact hσ_unsh i (by omega)
    · rw [hρ_right i (by omega) (by omega), hρ_right (i + 2) (by omega) hi]
      simpa only [show i + 2 - (σ.length - 2) = i - (σ.length - 2) + 2 by omega] using
        hπ_unsh (i - (σ.length - 2)) (by omega)
  · exact hρ_left 0 (by omega) (by omega)
  · exact hρ_left 1 (by omega) (by omega)
  · rw [hρ_right (ρ.length - 2) (by omega) (by omega)]; congr 1; omega
  · rw [hρ_right (ρ.length - 1) (by omega) (by omega)]; congr 1; omega

/-- `u → v` is forced by `τ` via Meek's Rule 1 along an unshielded path iff it is forced along
some unshielded path starting with a Meek-1-initial cross-tier edge. -/
theorem isForcedByTieredPath_iff_exists_meek1Initial [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    (u v : V) :
    IsForcedByTieredPath C τ u v ↔
      ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧ 2 ≤ π.length ∧
        ∃ h : 2 ≤ π.length, IsMeek1InitialCrossTier C τ (π[0]'(by omega)) (π[1]'(by omega)) ∧
          π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v := by
  constructor
  · intro hf
    obtain ⟨π, hπ, h2, ⟨_, h01⟩, ⟨_, hu, hv⟩⟩ := isForcedByTieredPath_iff.mp hf
    suffices key : ∀ t : ℕ, ∀ ρ : List V,
        IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) ρ → 2 ≤ ρ.length →
        ∀ h1 : 1 < ρ.length, τ (ρ[0]'(by omega)) < τ (ρ[1]'h1) → τ (ρ[0]'(by omega)) = t →
        ∃ π' : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π' ∧
          2 ≤ π'.length ∧ ∃ h : 2 ≤ π'.length,
          IsMeek1InitialCrossTier C τ (π'[0]'(by omega)) (π'[1]'(by omega)) ∧
          π'[π'.length - 2]'(by omega) = ρ[ρ.length - 2]'(by omega) ∧
          π'[π'.length - 1]'(by omega) = ρ[ρ.length - 1]'(by omega) by
      obtain ⟨π', hπ', h2', _, hinit', hu', hv'⟩ :=
        key (τ (π[0]'(by omega))) π hπ h2 (by omega) h01 rfl
      exact ⟨π', hπ', h2', h2', hinit', hu'.trans hu, hv'.trans hv⟩
    intro t; induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ρ hρ hρ2 hρ1 hρ01 ht_eq
      by_cases hinit : IsMeek1InitialCrossTier C τ (ρ[0]'(by omega)) (ρ[1]'(by omega))
      · exact ⟨ρ, hρ, hρ2, hρ2, hinit, rfl, rfl⟩
      · have hstep0 := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hρ).1).2.2 0 (by omega)
        simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep0
        rw [isMeek1InitialCrossTier_iff] at hinit; push Not at hinit
        obtain ⟨σ, hσ, hσ3, ⟨_, hσ01⟩, ⟨_, ha_eq, hb_eq⟩⟩ := hinit hstep0 hρ01
        have hlt_t : τ (σ[0]'(by omega)) < t := by
          rw [← ht_eq, ← ha_eq]
          exact tier_lt_of_unimodal_zero hC hc hσ (by omega) hσ01 (σ.length - 2)
            (by omega) (by omega)
        have hσ_step0 := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hσ).1).2.2 0 (by omega)
        simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hσ_step0
        have hσ_arc := arc_essentialMPDAG_of_tieredUndirected hc
          ((tieredUndirected_arc C τ _ _).mpr ⟨hσ_step0, hσ01⟩)
        have hρ_arc := arc_essentialMPDAG_of_tieredUndirected hc
          ((tieredUndirected_arc C τ _ _).mpr ⟨hstep0, hρ01⟩)
        obtain ⟨hsp_unsh, _, ⟨_, hsp0, hsp1⟩, ⟨_, hsp_u, hsp_v⟩⟩ :=
          unshielded_splice_dropLast_tail hC hc hσ (by omega) hσ_arc hρ hρ2 hρ_arc ha_eq hb_eq
        have hsp01 : τ ((σ.dropLast ++ ρ.tail)[0]'(by omega)) <
            τ ((σ.dropLast ++ ρ.tail)[1]'(by omega)) := by rw [hsp0, hsp1]; exact hσ01
        obtain ⟨π', hπ', h2', _, hinit', hu', hv'⟩ :=
          ih (τ (σ[0]'(by omega))) hlt_t (σ.dropLast ++ ρ.tail) hsp_unsh (by omega) (by omega)
            hsp01 (congrArg τ hsp0)
        exact ⟨π', hπ', h2', h2', hinit', hu'.trans hsp_u, hv'.trans hsp_v⟩
  · rintro ⟨π, hπ, h2, _, hinit, hu, hv⟩
    exact isForcedByTieredPath_iff.mpr
      ⟨π, hπ, h2, ⟨by omega, (isMeek1InitialCrossTier_iff.mp hinit).2.1⟩, ⟨h2, hu, hv⟩⟩

/-- Sharp equivalence characterization: two consistent tiered orderings produce the same MPDAG
given a CPDAG `C` iff they have the exact same Meek-1-initial cross-tier edges. -/
theorem knowledgeEquiv_tiered_iff_meek1Initial [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) :
    KnowledgeEquiv C (tieredKnowledge τ₁) (tieredKnowledge τ₂) ↔
      ∀ u v : V, IsMeek1InitialCrossTier C τ₁ u v ↔ IsMeek1InitialCrossTier C τ₂ u v := by
  constructor
  · intro heq
    have hG_eq := knowledgeEquiv_iff.mp heq
    suffices fwd : ∀ {τₐ τ_b : TieredOrdering V},
        ConsistentWith C (tieredKnowledge τₐ) → ConsistentWith C (tieredKnowledge τ_b) →
        essentialMPDAG C (tieredKnowledge τₐ) = essentialMPDAG C (tieredKnowledge τ_b) →
        ∀ u v : V, IsMeek1InitialCrossTier C τₐ u v → IsMeek1InitialCrossTier C τ_b u v from
      fun u v ↦ ⟨fwd hc₁ hc₂ hG_eq u v, fwd hc₂ hc₁ hG_eq.symm u v⟩
    intro τₐ τ_b hca hcb hG_ab u v hinit_a
    obtain ⟨hd_uv, hlt_a, hno_a⟩ := isMeek1InitialCrossTier_iff.mp hinit_a
    have harc_a := arc_essentialMPDAG_of_tieredUndirected hca
      ((tieredUndirected_arc C τₐ u v).mpr ⟨hd_uv, hlt_a⟩)
    have hf_b : IsForcedByTieredPath C τ_b u v :=
      ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hcb u v).mp
        (hG_ab ▸ harc_a)).resolve_left (C.disjoint_digon_arc hd_uv)
    obtain ⟨π, hπ, h2, _, hinit_b, hu, hv⟩ :=
      (isForcedByTieredPath_iff_exists_meek1Initial hC hcb u v).mp hf_b
    rcases eq_or_lt_of_le h2 with hlen2 | h3
    · have h0 : π[0]'(by omega) = u := by convert hu using 2; omega
      have h1 : π[1]'(by omega) = v := by convert hv using 2; omega
      rwa [← h0, ← h1]
    · obtain ⟨hd_01, hlt_b, _⟩ := isMeek1InitialCrossTier_iff.mp hinit_b
      have harc_a01 :
          (essentialMPDAG C (tieredKnowledge τₐ)).arc (π[0]'(by omega)) (π[1]'(by omega)) :=
        hG_ab.symm ▸ arc_essentialMPDAG_of_tieredUndirected hcb
          ((tieredUndirected_arc C τ_b _ _).mpr ⟨hd_01, hlt_b⟩)
      have hf_a01 : IsForcedByTieredPath C τₐ (π[0]'(by omega)) (π[1]'(by omega)) :=
        ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hca _ _).mp harc_a01).resolve_left
          (C.disjoint_digon_arc hd_01)
      obtain ⟨σ, hσ, hσ2, ⟨_, hσ01⟩, _, ha_eq, hb_eq⟩ := isForcedByTieredPath_iff.mp hf_a01
      have hσ_step0 := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hσ).1).2.2 0 (by omega)
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hσ_step0
      have hσ_arc := arc_essentialMPDAG_of_tieredUndirected hca
        ((tieredUndirected_arc C τₐ _ _).mpr ⟨hσ_step0, hσ01⟩)
      obtain ⟨hsp_unsh, _, ⟨_, hsp0, hsp1⟩, ⟨_, hsp_u, hsp_v⟩⟩ :=
        unshielded_splice_dropLast_tail hC hca hσ hσ2 hσ_arc hπ h2 harc_a01 ha_eq hb_eq
      exact (hno_a ⟨σ.dropLast ++ π.tail, hsp_unsh, by omega,
        ⟨by omega, by rw [hsp0, hsp1]; exact hσ01⟩,
        ⟨by omega, hsp_u.trans hu, hsp_v.trans hv⟩⟩).elim
  · intro hall; refine knowledgeEquiv_of_arc_iff fun u v ↦ ?_
    simp only [essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₁,
      essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₂,
      isForcedByTieredPath_iff_exists_meek1Initial hC hc₁,
      isForcedByTieredPath_iff_exists_meek1Initial hC hc₂, hall]

/-- Sharp weak-informativeness characterization: `τ₁` is more informative than `τ₂` given a
CPDAG `C` iff every Meek-1-initial cross-tier edge of `(C, τ₂)` is directed in the MPDAG of
`τ₁`. -/
theorem isMoreInformative_tiered_iff_meek1Initial [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) :
    IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂) ↔
      ∀ u v : V, IsMeek1InitialCrossTier C τ₂ u v →
        (essentialMPDAG C (tieredKnowledge τ₁)).arc u v := by
  rw [isMoreInformative_iff, isContainedIn_iff, essentialMPDAG_underlyingGraph,
    essentialMPDAG_underlyingGraph, eq_self_iff_true, true_and]
  constructor
  · intro hle u v hinit
    obtain ⟨hd, hlt, _⟩ := isMeek1InitialCrossTier_iff.mp hinit
    exact hle u v
      (arc_essentialMPDAG_of_tieredUndirected hc₂ ((tieredUndirected_arc C τ₂ u v).mpr ⟨hd, hlt⟩))
  · intro hall u v harc₂
    rcases (essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₂ u v).mp harc₂ with hCu | hf₂
    · exact (essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₁ u v).mpr (.inl hCu)
    · obtain ⟨π, hπ, h2, _, hinit, hu, hv⟩ :=
        (isForcedByTieredPath_iff_exists_meek1Initial hC hc₂ u v).mp hf₂
      have hstep := arc_along_unshielded_of_arc_head hC hc₁ hπ h2 (hall _ _ hinit)
        (π.length - 2) (by omega)
      simpa only [hu, show π.length - 2 + 1 = π.length - 1 by omega, hv] using hstep

/-- Sharp Corollary 4: `τ₁` is strictly more informative than `τ₂` given `C` iff every
Meek-1-initial cross-tier edge of `(C, τ₂)` is oriented in `G₁` and `(C, τ₁)` has at least one
Meek-1-initial cross-tier edge not oriented in `G₂`. -/
theorem isStrictlyMoreInformative_tiered_iff_meek1Initial [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ₁ τ₂ : TieredOrdering V}
    (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) :
    IsStrictlyMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂) ↔
      (∀ u v : V, IsMeek1InitialCrossTier C τ₂ u v →
        (essentialMPDAG C (tieredKnowledge τ₁)).arc u v) ∧
      (∃ u v : V, IsMeek1InitialCrossTier C τ₁ u v ∧
        ¬ (essentialMPDAG C (tieredKnowledge τ₂)).arc u v) := by
  rw [isStrictlyMoreInformative_iff, isMoreInformative_tiered_iff_meek1Initial hC hc₁ hc₂]
  constructor
  · rintro ⟨hsub, hne⟩; refine ⟨hsub, ?_⟩
    by_contra hnone; push Not at hnone
    have hle₁ := (isContainedIn_iff.mp (isMoreInformative_iff.mp
      ((isMoreInformative_tiered_iff_meek1Initial hC hc₂ hc₁).mpr hnone))).2
    have hle₂ := (isContainedIn_iff.mp (isMoreInformative_iff.mp
      ((isMoreInformative_tiered_iff_meek1Initial hC hc₁ hc₂).mpr hsub))).2
    exact hne (knowledgeEquiv_iff.mp (knowledgeEquiv_of_arc_iff fun u v ↦ ⟨hle₁ u v, hle₂ u v⟩))
  · rintro ⟨hsub, u, v, hinit, hnot⟩
    refine ⟨hsub, fun heq ↦ hnot ?_⟩
    obtain ⟨hd, hlt, _⟩ := isMeek1InitialCrossTier_iff.mp hinit
    rw [← heq]
    exact arc_essentialMPDAG_of_tieredUndirected hc₁ ((tieredUndirected_arc C τ₁ u v).mpr ⟨hd, hlt⟩)

private lemma not_forced_ge3_of_isFullyShieldedEdge_aux {C G : MixedGraph V} {u v : V}
    (hfs : IsFullyShieldedEdge G u v)
    (hπ_to_G : ∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
      IsUnshieldedPath G π) :
    ¬ ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
      ∃ h : 3 ≤ π.length, π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v := by
  rintro ⟨π, hπ, h3, hu, hv⟩
  have hπG := isUnshieldedPath_iff.mp (hπ_to_G π hπ)
  rcases isSimplePath_iff.mp hπG.1 with ⟨_, hnodup, hstep⟩
  let w : V := π[π.length - 3]'(by omega)
  have hwu : G.underlyingGraph.Adj w u := by
    simpa only [w, hu, show π.length - 3 + 1 = π.length - 2 by omega] using
      hstep (π.length - 3) (by omega)
  have hwv : w ≠ v := fun heq ↦ by have := hnodup.getElem_inj_iff.mp (heq.trans hv.symm); omega
  have hw_mem : w ∈ G.underlyingGraph.neighborSet u \ {v} := ⟨hwu.symm, hwv⟩
  rw [(isFullyShieldedEdge_iff.mp hfs).2] at hw_mem
  exact hπG.2 (π.length - 3) (by omega)
    (by simpa only [w, hv, show π.length - 3 + 2 = π.length - 1 by omega] using hw_mem.1.symm)

/-- A fully shielded edge `{u, v}` of `C.digon` cannot terminate any unshielded path in
`C.digon` of length `≥ 3`. -/
theorem isFullyShieldedEdge_digon_not_forced_by_meek1 {C : MixedGraph V} {u v : V}
    (hfs : IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v) :
    ¬ ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
      ∃ h : 3 ≤ π.length,
        π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v :=
  not_forced_ge3_of_isFullyShieldedEdge_aux hfs fun _ h ↦ h

/-- A fully shielded edge `{u, v}` of a chain graph `C` cannot terminate any unshielded path in
`C.digon` of length `≥ 3`. -/
theorem isFullyShieldedEdge_not_forced_by_meek1 {C : MixedGraph V} (hchain : C.IsChainGraph)
    {u v : V} (hfs : IsFullyShieldedEdge C u v) :
    ¬ ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
      ∃ h : 3 ≤ π.length,
        π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v :=
  not_forced_ge3_of_isFullyShieldedEdge_aux hfs fun _ ↦
    isUnshieldedPath_of_isUnshieldedPath_digon hchain

private lemma isForcedByTieredPath_of_digon_lt {C : MixedGraph V} {τ : TieredOrdering V}
    {u v : V} (hd : C.digon.Adj u v) (hlt : τ u < τ v) : IsForcedByTieredPath C τ u v :=
  isForcedByTieredPath_iff.mpr
    ⟨[u, v], isUnshieldedPath_iff.mpr ⟨isSimplePath_iff.mpr
      ⟨by simp, List.nodup_cons.mpr ⟨by simp [hd.ne], List.nodup_singleton v⟩,
        fun i hi ↦ by
          obtain rfl : i = 0 := by simp at hi; omega
          simpa using hd⟩,
      fun i hi ↦ by simp at hi⟩, by simp, ⟨by simp, hlt⟩, ⟨by simp, rfl, rfl⟩⟩

private lemma essentialMPDAG_tiered_arc_iff_of_not_forced_ge3 [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {u v : V}
    (hno : ¬ ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
      ∃ h : 3 ≤ π.length, π[π.length - 2]'(by omega) = u ∧ π[π.length - 1]'(by omega) = v) :
    (essentialMPDAG C (tieredKnowledge τ)).arc u v ↔
      C.arc u v ∨ (C.digon.Adj u v ∧ τ u < τ v) := by
  rw [essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc u v]
  refine or_congr_right ⟨fun hf ↦ ?_, fun ⟨hd, hlt⟩ ↦ isForcedByTieredPath_of_digon_lt hd hlt⟩
  obtain ⟨π, hπ, h2, ⟨_, h01⟩, _, hu, hv⟩ := isForcedByTieredPath_iff.mp hf
  rcases eq_or_lt_of_le h2 with hlen2 | h3
  · have h0 : π[0]'(by omega) = u := by convert hu using 2; omega
    have h1 : π[1]'(by omega) = v := by convert hv using 2; omega
    have hstep0 := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hπ).1).2.2 0 (by omega)
    simp only [MixedGraph.underlyingGraph_ofSimpleGraph, h0, h1] at hstep0 h01
    exact ⟨hstep0, h01⟩
  · exact (hno ⟨π, hπ, h3, hu, hv⟩).elim

/-- A fully shielded edge of `C.digon` is oriented in the tiered MPDAG iff it is already oriented
in `C` or directly forced cross-tier by `τ`. -/
theorem essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge_digon [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {u v : V} (hfs : IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v) :
    (essentialMPDAG C (tieredKnowledge τ)).arc u v ↔
      C.arc u v ∨ (C.digon.Adj u v ∧ τ u < τ v) :=
  essentialMPDAG_tiered_arc_iff_of_not_forced_ge3 hC hc
    (isFullyShieldedEdge_digon_not_forced_by_meek1 hfs)

/-- A fully shielded edge of `C` is oriented in the tiered MPDAG iff it is already oriented in `C`
or directly forced cross-tier by `τ`. -/
theorem essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {u v : V} (hfs : IsFullyShieldedEdge C u v) :
    (essentialMPDAG C (tieredKnowledge τ)).arc u v ↔
      C.arc u v ∨ (C.digon.Adj u v ∧ τ u < τ v) :=
  essentialMPDAG_tiered_arc_iff_of_not_forced_ge3 hC hc
    (isFullyShieldedEdge_not_forced_by_meek1 hC.isChainGraph hfs)

end Meek1InitialCharacterization

end Papers.arxiv_2306_01638
