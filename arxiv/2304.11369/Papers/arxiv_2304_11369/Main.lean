module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11369.HusimiCliques
public import Papers.arxiv_2304_11369.Setup
public import Papers.arxiv_2304_11369.TemperedLineGraph

import Mathlib.Analysis.Real.Cardinality
import Papers.arxiv_2304_11369.StrongUniqueness

/-!
# Main Uniqueness and Global Markov Theorem and Overlapping-Cliques Husimi Applications

This module formalizes the main deterministic theorem of
Kępa-Maksymowicz–Kozitsky (`arXiv:2304.11369`), its explicit degree-controlled corollary, its
Section 3.1 overlapping-cliques Husimi applications, and concrete non-degenerate intended-domain
joint non-vacuity witnesses demonstrating strict extension beyond Dobrushin's criterion:

1. **Main Theorem**:
   - `existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered`: under a locally finite hypergraph
     `H` with finite edges and locally finite line graph on a countable vertex set `V` and
     standard Borel single-spin space `S`, pre-modification weights `IsPreModWeights`,
     `(g, a)`-tempered sequences on `H.lineGraph` with `g n ≥ log n` (`n ≥ 1`), and
     `SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N a ε` (`ε > 0`), the
     pre-modification specification `preModKernel H hH h χ` admits a unique DLR-compatible
     probability measure `μ`, and `μ` satisfies `IsCylinderGlobalMarkov H μ`.
   - `existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul`: explicit companion corollary
     combining the main theorem with the degree-controlled oscillation bound
     `preModLogOsc (m e) (M e) ≤ κ * (a + g (H.lineGraph.degree e))` for
     `0 < κ ≤ Real.exp (-(7 * a + ε))`.
2. **Section 3.1 Husimi Overlapping-Cliques Applications**:
   - `husimi_const_unique_dlr_globalMarkov`: constant-degree `n₀`-tree Husimi model under
     `K < (1 / (2 * c₀)) * Real.log ((n₀ + 1) / n₀)`.
   - `husimi_unbounded_log_unique_dlr_globalMarkov`: repaired unbounded-clique logarithmic Husimi
     model under sparse hubs `φ(k) = (log k)^2`.
   - `husimi_curieWeiss_unbounded_unique_dlr_globalMarkov`: repaired unbounded-clique Curie–Weiss
     Ising Husimi model under quadratic sparse hubs `φ(k) = k^2` with explicit coupling threshold
     `0 ≤ K ≤ 2 * Real.exp (-50)`.
3. **Intended-Domain Joint Non-Vacuity and Strict Extension Witnesses**:
   - `exists_unbounded_curieWeiss_husimi_witness`: concrete unbounded-degree Curie–Weiss Ising
     Husimi hypergraph on `Bool` jointly exhibiting unbounded hyperedge cardinalities, unbounded
     line-graph degrees, unbounded logarithmic oscillations, non-constant weights, failure of
     Dobrushin's criterion (`2 * preModDobrushinBound` unbounded), satisfaction of all hypotheses
     of the main theorem, and a unique globally Markov DLR probability measure.
   - `exists_unbounded_real_spin_husimi_witness`: companion uncountable continuous real-spin
     witness on `ℝ` with Lebesgue reference measure restricted to `[0, 1]`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered`
- `existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul`
- `husimi_const_unique_dlr_globalMarkov`
- `husimi_unbounded_log_unique_dlr_globalMarkov`
- `husimi_curieWeiss_unbounded_unique_dlr_globalMarkov`
- `exists_unbounded_curieWeiss_husimi_witness`
- `exists_unbounded_real_spin_husimi_witness`

## Source correspondence

In `main.tex`:
- `\label{1tm}`, `\label{A6}`:
  `Papers.arxiv_2304_11369.existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered` (using
  Föllmer's strong-uniqueness argument
  `ProbabilityTheory.isCylinderGlobalMarkov_of_strong_uniqueness` and
  `Papers.arxiv_2304_11369.strongUniqueness_of_tempered_pathLogOscBound`).
- `\label{Gb1pn}` + `\label{1tm}`:
  `Papers.arxiv_2304_11369.existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul`.
- `\label{Aa24}`: `Papers.arxiv_2304_11369.husimi_const_unique_dlr_globalMarkov`.
- `\label{Aa25}`, `\label{Aa27}`:
  `Papers.arxiv_2304_11369.husimi_unbounded_log_unique_dlr_globalMarkov`.
- `\label{Aa28}`, `\label{Aa32}`:
  `Papers.arxiv_2304_11369.husimi_curieWeiss_unbounded_unique_dlr_globalMarkov`,
  `Papers.arxiv_2304_11369.exists_unbounded_curieWeiss_husimi_witness`,
  `Papers.arxiv_2304_11369.exists_unbounded_real_spin_husimi_witness`.

## Formalization Notes

1. **Erratum 6**: In `main.tex`,
   equation `(Ga9)` (line 363) literally quantifies over all events `A ∈ ℱ` (and lines 366–368 and
   `665–668` define the global Markov property via `(Ga9)`), which fails even for i.i.d. product
   measures (`Papers.arxiv_2304_11369.exists_dlr_failing_unrestricted_markov_Ga9` in
   `Papers/arxiv_2304_11369/ErrataWitnesses.lean`). Following Föllmer's formulation `(A4)` (line
   1441), `existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered` and its corollaries establish
   the sharp cylinder-event global Markov property `IsCylinderGlobalMarkov H μ` (`A ∈ ℱ_Δ`); the
   uniqueness part holds with zero extra hypotheses (not even needing `0 < a`).
2. **Erratum 5 (`\label{Aa25}`–`\label{Aa32}`)**: The Section 3.1 unbounded-clique Husimi
   applications (`husimi_unbounded_log_unique_dlr_globalMarkov` and
   `husimi_curieWeiss_unbounded_unique_dlr_globalMarkov`) incorporate the repaired sparse-hubs
   conditions from `Papers/arxiv_2304_11369/HusimiCliques.lean` (`n d = 2` off hub depths
   `hubDepths l` and `φ (n (hubDepths l (s + 1))) ≤ l s`), the low-degree threshold term
   `g (max 3 (t 0))` in `SimpleGraph.isTempered_of_sparseHubs_repaired`, and the repaired explicit
   constant `κ ≤ Real.exp (-(7 * a_bar + ε))` (`pathLogOscAvg_le_of_le_kappa_mul`), yielding
   `a_bar = 7` and `K ≤ 2 * Real.exp (-50)` for the quadratic Curie–Weiss Husimi model in place of
   `2 * Real.exp (-14)`; see `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Section 1: Main uniqueness and global Markov theorem -/

section MainTheorem

private def univDomRestrictEquiv (V S : Type*) [MeasurableSpace S] :
    (V → S) ≃ᵐ (↥(Set.univ : Set V) → S) where
  toFun := (Set.univ : Set V).domRestrict
  invFun := fun σU v ↦ σU ⟨v, trivial⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.1
  measurable_invFun :=
    measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (⟨v, trivial⟩ : ↥(Set.univ : Set V))

private lemma spliceSet_univ_domRestrict {V S : Type*} (σ : V → S) (ω₀ : V → S) :
    spliceSet Set.univ ((Set.univ : Set V).domRestrict σ) ω₀ = σ := by
  ext v
  simp

private lemma spliceConfig_univ_domRestrict {V S : Type*} (Λ : Finset ↥(Set.univ : Set V))
    (τ σ : V → S) :
    spliceConfig Λ ((Set.univ : Set V).domRestrict τ) ((Set.univ : Set V).domRestrict σ) =
      (Set.univ : Set V).domRestrict
        (spliceConfig (Λ.map ⟨Subtype.val, Subtype.val_injective⟩) τ σ) := by
  ext d
  dsimp only [Set.domRestrict_apply]
  by_cases hd : d ∈ Λ
  · have hd' : d.1 ∈ Λ.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨d, hd, rfl⟩
    rw [spliceConfig_of_mem hd, spliceConfig_of_mem hd']
    rfl
  · have hd' : d.1 ∉ Λ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmem
      obtain ⟨d', hd', heq⟩ := Finset.mem_map.mp hmem
      exact hd ((Subtype.ext heq) ▸ hd')
    rw [spliceConfig_of_notMem hd, spliceConfig_of_notMem hd']
    rfl

private lemma isVolDLRCompatible_boundarySpecKernel_univ_map {V S : Type*} [MeasurableSpace S]
    {γ : Finset V → Kernel (V → S) (V → S)} (ω₀ : V → S) {ν : Measure (V → S)}
    (hν : IsVolDLRCompatible γ ν) :
    IsVolDLRCompatible (boundarySpecKernel γ Set.univ ω₀)
      (ν.map (univDomRestrictEquiv V S)) := by
  let Φ : (V → S) ≃ᵐ (↥(Set.univ : Set V) → S) := univDomRestrictEquiv V S
  rw [isVolDLRCompatible_iff]
  intro Λ f hf ⟨B, hB⟩
  let ΛV : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdlr := (isVolDLRCompatible_iff.mp hν) ΛV (f ∘ Φ) (hf.comp Φ.measurable)
    ⟨B, fun σ ↦ hB (Φ σ)⟩
  rw [integral_map_equiv Φ, integral_map_equiv Φ]
  refine hdlr.trans (integral_congr_ae (Eventually.of_forall fun σ ↦ ?_))
  have hΦ_eq : (Φ : (V → S) → ↥(Set.univ : Set V) → S) = (Set.univ : Set V).domRestrict := rfl
  have hker : boundarySpecKernel γ Set.univ ω₀ Λ (Φ σ) = (γ ΛV σ).map Φ := by
    rw [boundarySpecKernel_apply, ← hΦ_eq, hΦ_eq, spliceSet_univ_domRestrict σ ω₀]
  dsimp only
  rw [hker, integral_map_equiv Φ]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  exact congrArg f (spliceConfig_univ_domRestrict Λ τ σ).symm

/-- **Uniqueness and global Markov theorem for tempered pre-modification specifications**: on a
countable vertex set `V` and standard Borel single-spin space `S`, let `H` be a locally finite
hypergraph with finite edges and locally finite line graph, and let `h` be pre-modification weights
bounded by `m` and `M`. If `g n ≥ Real.log n` for `n ≥ 1`, `0 < ε`, each hyperedge `e` admits a
`(g, a)`-tempered sequence `N e` in `H.lineGraph`, and
`SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N a ε` holds, then
`preModKernel H hH h χ` admits a unique DLR-compatible probability measure `μ`, and `μ` satisfies
`IsCylinderGlobalMarkov H μ`. -/
theorem existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered
    {V S : Type*} [Countable V] [MeasurableSpace S] [StandardBorelSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    [H.lineGraph.LocallyFinite]
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ]
    {g : ℕ → ℝ} {a ε : ℝ} {N : ↥E(H) → ℕ → ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n) (hε : 0 < ε)
    (hN : ∀ e : ↥E(H), H.lineGraph.IsTemperedSequence g a e (N e))
    (hbound : SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N a ε) :
    ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ ∧ IsCylinderGlobalMarkov H μ ∧
      ∀ μ' : Measure (V → S), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  obtain ⟨μ, hμ_prob, hμ_dlr⟩ := exists_isVolDLRCompatible_preModKernel hH hfin hw χ
  have hcond : ∀ e : ↥E(H), ∃ N₀ : ℕ → ℕ, H.lineGraph.IsTemperedSequence g a e N₀ ∧
      ∀ k : ℕ, ∀ ϑ ∈ H.lineGraph.ballSimplePaths e (N₀ k),
        pathLogOscAvg H (fun f ↦ preModLogOsc (m f) (M f)) ϑ ≤ ((-(a + ε) : ℝ) : EReal) :=
    fun e ↦ ⟨N e, hN e, fun k ϑ hϑ ↦ hbound e k ϑ hϑ⟩
  have : ∀ Λ, IsMarkovKernel (preModKernel H hH h χ Λ) :=
    fun Λ ↦ isMarkovKernel_preModKernel hH hw χ Λ
  have hμ_gm : IsCylinderGlobalMarkov H μ :=
    isCylinderGlobalMarkov_of_strong_uniqueness
      (fun Λ _ _ heq ↦ preModKernel_map_domRestrict_eq_of_eqOn_vertexBoundary hH hw χ Λ heq)
      (fun Λ η ↦ preModKernel_map_spliceConfig_eq hH hw χ Λ η)
      (fun Δ ω _ _ _ _ hν₁ hν₂ ↦
        strongUniqueness_of_tempered_pathLogOscBound hH hfin hw χ hg hε hcond Δ ω hν₁ hν₂)
      hμ_dlr
  refine ⟨μ, hμ_prob, hμ_dlr, hμ_gm, fun μ' hμ'_prob hμ'_dlr ↦ ?_⟩
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure χ
  let ω₀ : V → S := fun _ ↦ s₀
  let Φ : (V → S) ≃ᵐ (↥(Set.univ : Set V) → S) := univDomRestrictEquiv V S
  have hprob₁ : IsProbabilityMeasure (μ'.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).mpr hμ'_prob
  have hprob₂ : IsProbabilityMeasure (μ.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).mpr hμ_prob
  have hmap_eq : μ'.map Φ = μ.map Φ :=
    strongUniqueness_of_tempered_pathLogOscBound hH hfin hw χ hg hε hcond Set.univ ω₀
      (isVolDLRCompatible_boundarySpecKernel_univ_map ω₀ hμ'_dlr)
      (isVolDLRCompatible_boundarySpecKernel_univ_map ω₀ hμ_dlr)
  calc μ' = μ'.map (Φ.symm ∘ Φ) := by simp
    _ = (μ'.map Φ).map Φ.symm := (Measure.map_map Φ.symm.measurable Φ.measurable).symm
    _ = (μ.map Φ).map Φ.symm := by rw [hmap_eq]
    _ = μ.map (Φ.symm ∘ Φ) := Measure.map_map Φ.symm.measurable Φ.measurable
    _ = μ := by simp

/-- **Explicit degree-controlled uniqueness and global Markov corollary**: on a countable vertex
set `V` and standard Borel single-spin space `S`, if `H.lineGraph` is `(g, a)`-tempered with
`0 < a`, `g n ≥ Real.log n` for `n ≥ 1`, `0 < ε`, `0 < κ ≤ Real.exp (-(7 * a + ε))`, and every
hyperedge satisfies `preModLogOsc (m e) (M e) ≤ κ * (a + g (H.lineGraph.degree e))`, then
`preModKernel H hH h χ` admits a unique DLR-compatible probability measure `μ`, and `μ` satisfies
`IsCylinderGlobalMarkov H μ`. -/
theorem existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul
    {V S : Type*} [Countable V] [MeasurableSpace S] [StandardBorelSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    [H.lineGraph.LocallyFinite]
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ]
    {g : ℕ → ℝ} {a ε κ : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hκ_pos : 0 < κ) (hκ_le : κ ≤ Real.exp (-(7 * a + ε)))
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (htemp : H.lineGraph.IsTempered g a)
    (hδ : ∀ e : ↥E(H), preModLogOsc (m e) (M e) ≤ κ * (a + g (H.lineGraph.degree e))) :
    ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ ∧ IsCylinderGlobalMarkov H μ ∧
      ∀ μ' : Measure (V → S), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure χ
  choose N hN using htemp
  refine existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered hH hfin hw χ hg hε hN ?_
  intro e k ϑ hϑ
  exact pathLogOscAvg_le_of_le_kappa_mul ha hε hκ_pos hκ_le hg (hN e)
    (fun f ↦ preModLogOsc_nonneg (hw.m_pos f) (hw.m_le_M f)) hδ k hϑ

end MainTheorem

/-! ### Section 2: Overlapping-cliques Husimi applications -/

section HusimiApplications

private lemma hasSparseHubs_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (iso : G ≃g G') {φ : ℕ → ℝ} {n₀ : ℕ}
    (hG' : G'.HasSparseHubs φ n₀) : G.HasSparseHubs φ n₀ := by
  rw [SimpleGraph.hasSparseHubs_iff] at hG' ⊢
  intro x y hxy hmin p
  rw [← iso.degree_eq x, ← iso.degree_eq y] at hmin ⊢
  simpa [SimpleGraph.Walk.length_map] using
    hG' (iso x) (iso y) (iso.injective.ne hxy) hmin (p.map iso.toHom)

private lemma card_edgeFinset_husimiHypergraph {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    (e : ↥E(husimiHypergraph n)) (u : HusimiNode n)
    (hu : e.1 = husimiHyperedge n u) :
    ((husimiHypergraph n).edgeVertexFinset
      (hasFiniteEdges_husimiHypergraph n) e).card = n u.1.length := by
  rw [← Set.ncard_coe_finset, (husimiHypergraph n).coe_edgeVertexFinset, hu]
  exact (card_husimiHyperedge hn u).2

private lemma lineGraph_degree_husimiHypergraph_of_eq {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    (e : ↥E(husimiHypergraph n)) (u : HusimiNode n)
    (hu : e.1 = husimiHyperedge n u) :
    (husimiHypergraph n).lineGraph.degree e = n u.1.length := by
  have he : e = ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩ := Subtype.ext hu
  rw [he]
  exact lineGraph_degree_husimiHypergraph hn u

private lemma isTempered_husimiLineGraph_quadratic {n l : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    (hl : ∀ s, 1 ≤ l s) (hnonhub : ∀ d, d ∉ Set.range (hubDepths l) → n d = 2)
    (hgap : ∀ s, ((n (hubDepths l (s + 1)) : ℝ) ^ 2) ≤ (l s : ℝ)) :
    (husimiHypergraph n).lineGraph.IsTempered (fun k : ℕ ↦ (k : ℝ)) 7 := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ)
  let φ_hub : ℕ → ℝ := fun k ↦ max ((k : ℝ) ^ 2) 1
  let t : ℕ → ℕ := fun k ↦ 2 ^ (k + 1)
  have hg_mono : Monotone g := fun _ _ h ↦ Nat.cast_le.mpr h
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ Nat.cast_nonneg k
  have hφ_mono : Monotone φ_hub := fun a b hab ↦ by
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact max_le_max_right 1 (by nlinarith [Nat.cast_nonneg (α := ℝ) a])
  have hφ_pos : ∀ k : ℕ, 0 < φ_hub k := fun k ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht_mono : StrictMono t := fun a b hab ↦
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a + 1 < b + 1)
  have hgap' : ∀ s, φ_hub (n (hubDepths l (s + 1))) ≤ (l s : ℝ) := fun s ↦ by
    have h2 : (2 : ℝ) ≤ (n (hubDepths l (s + 1)) : ℝ) :=
      by exact_mod_cast hn (hubDepths l (s + 1))
    dsimp only [φ_hub]
    rw [max_eq_left (by nlinarith)]
    exact hgap s
  have hsparse_tree : (husimiTree n).HasSparseHubs φ_hub 3 :=
    hasSparseHubs_husimiTree_repaired hn hl hnonhub hφ_mono hgap'
  have hsparse_lg : (husimiHypergraph n).lineGraph.HasSparseHubs φ_hub 3 :=
    hasSparseHubs_of_iso (husimiLineGraphEquiv hn) hsparse_tree
  have hterm : ∀ k : ℕ, g (t (k + 1)) / φ_hub (t k) = (1 / 2 : ℝ) ^ k := fun k ↦ by
    have h1 : (1 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    dsimp only [g, φ_hub, t]
    rw [max_eq_left (by nlinarith)]
    push_cast
    have hpos1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hpos2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [one_div, inv_pow, show (2 : ℝ) ^ (k + 1 + 1) = (2 : ℝ) ^ (k + 1) * 2 by ring,
      show ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ k * 2) by ring]
    field_simp [hpos1, hpos2]
  have hsum : HasSum (fun k : ℕ ↦ g (t (k + 1)) / φ_hub (t k)) 2 := by
    simp_rw [hterm]
    have hgeom := hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [show ((1 - (1 / 2 : ℝ))⁻¹ : ℝ) = 2 by norm_num] at hgeom
  have htemp := isTempered_of_sparseHubs_repaired
    (husimiHypergraph n).lineGraph hsparse_lg hg_mono hg_nonneg hφ_mono hφ_pos ht_mono
    hsum
  have hval : g (max 3 (t 0)) + 2 * 2 = 7 := by
    dsimp only [g, t]
    norm_num
  simpa only [hval] using htemp

/-- **Constant-degree Husimi overlapping-cliques uniqueness and global Markov theorem**: for
constant clique size `n₀ ≥ 2`, constant oscillation `c₀ > 0`, coupling
`0 ≤ K < (1 / (2 * c₀)) * Real.log ((n₀ + 1) / n₀)`, standard Borel spin space `S`, reference
probability measure `χ`, and any exponential potential `φ` with `a ≤ φ ≤ b` and `b e - a e = c₀`,
the specification on `husimiHypergraph (fun _ ↦ n₀)` admits a unique DLR-compatible probability
measure `μ`, and `μ` satisfies `IsCylinderGlobalMarkov`. -/
theorem husimi_const_unique_dlr_globalMarkov
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {c₀ K : ℝ} (hc₀ : 0 < c₀) (hK0 : 0 ≤ K)
    (hK : K < (1 / (2 * c₀)) * Real.log (((n₀ : ℝ) + 1) / (n₀ : ℝ)))
    {φ : ↥E(husimiHypergraph (fun _ ↦ n₀)) →
      (HusimiVertex (fun _ ↦ n₀) → S) → ℝ}
    {a b : ↥E(husimiHypergraph (fun _ ↦ n₀)) → ℝ}
    (hφ : ∀ e : ↥E(husimiHypergraph (fun _ ↦ n₀)),
      Measurable[cylinderEvents (X := fun _ : HusimiVertex (fun _ ↦ n₀) ↦ S) e.1,
        inferInstance] (φ e))
    (hab : ∀ (e : ↥E(husimiHypergraph (fun _ ↦ n₀)))
      (σ : HusimiVertex (fun _ ↦ n₀) → S), a e ≤ φ e σ ∧ φ e σ ≤ b e)
    (hba : ∀ e : ↥E(husimiHypergraph (fun _ ↦ n₀)), b e - a e = c₀)
    (χ : Measure S) [IsProbabilityMeasure χ] :
    ∃ μ : Measure (HusimiVertex (fun _ ↦ n₀) → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible
        (preModKernel (husimiHypergraph (fun _ ↦ n₀))
          (isLocallyFinite_husimiHypergraph _) (expPotentialWeight K φ) χ) μ ∧
      IsCylinderGlobalMarkov (husimiHypergraph (fun _ ↦ n₀)) μ ∧
      ∀ μ' : Measure (HusimiVertex (fun _ ↦ n₀) → S), IsProbabilityMeasure μ' →
        IsVolDLRCompatible
          (preModKernel (husimiHypergraph (fun _ ↦ n₀))
            (isLocallyFinite_husimiHypergraph _) (expPotentialWeight K φ) χ) μ' →
        μ' = μ := by
  classical
  let H := husimiHypergraph (fun _ ↦ n₀)
  let hH := isLocallyFinite_husimiHypergraph (fun _ ↦ n₀)
  let hfin := hasFiniteEdges_husimiHypergraph (fun _ ↦ n₀)
  have hw := isPreModWeights_expPotentialWeight hK0 hφ hab
  have hdeg : ∀ e : ↥E(H), H.lineGraph.degree e = n₀ := fun e ↦ by
    obtain ⟨u, hu⟩ := e.2
    exact lineGraph_degree_husimiHypergraph_of_eq (fun _ ↦ hn₀) e u hu.symm
  have htemp : H.lineGraph.IsTempered (fun k : ℕ ↦ Real.log k) (Real.log (n₀ : ℝ)) :=
    H.lineGraph.isTempered_of_forall_degree_le fun e ↦ by rw [hdeg e]
  choose N hN using htemp
  have hosc : ∀ e : ↥E(H),
      preModLogOsc (expPotentialBound K a e) (expPotentialBound K b e) = K * c₀ := fun e ↦ by
    rw [preModLogOsc_expPotentialBound, hba e]
  rcases hK0.eq_or_lt with rfl | hK_pos
  · refine existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered hH hfin hw χ
      (g := fun k : ℕ ↦ Real.log k) (a := Real.log (n₀ : ℝ)) (ε := 1) (N := N)
      (fun _ _ ↦ le_rfl) zero_lt_one hN ?_
    intro e k ϑ _
    rw [pathLogOscAvg_eq_bot_of_exists_le_zero ⟨e, ϑ.2.start_mem_support, by simp [hosc]⟩]
    exact bot_le
  · have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 0 < n₀)
    have h2Kc_pos : 0 < 2 * K * c₀ := by positivity
    have h2Kc_lt : 2 * K * c₀ < Real.log (((n₀ : ℝ) + 1) / (n₀ : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left hK (by positivity : (0 : ℝ) < 2 * c₀)
      have h2c : (2 * c₀) ≠ 0 := by positivity
      calc 2 * K * c₀ = (2 * c₀) * K := by ring
        _ < (2 * c₀) * ((1 / (2 * c₀)) * Real.log (((n₀ : ℝ) + 1) / (n₀ : ℝ))) := hmul
        _ = Real.log (((n₀ : ℝ) + 1) / (n₀ : ℝ)) := by field_simp [h2c]
    have hexp_lt : Real.exp (2 * K * c₀) < ((n₀ : ℝ) + 1) / (n₀ : ℝ) := by
      have h1 := Real.exp_lt_exp.mpr h2Kc_lt
      rwa [Real.exp_log (by positivity : 0 < ((n₀ : ℝ) + 1) / (n₀ : ℝ))] at h1
    have hsub_pos : 0 < Real.exp (2 * K * c₀) - 1 := by
      have : (1 : ℝ) < Real.exp (2 * K * c₀) := Real.one_lt_exp_iff.mpr h2Kc_pos
      linarith
    have hsub_lt : Real.exp (2 * K * c₀) - 1 < (n₀ : ℝ)⁻¹ := by
      have hdiv : ((n₀ : ℝ) + 1) / (n₀ : ℝ) = 1 + (n₀ : ℝ)⁻¹ := by
        rw [add_div, div_self hn₀_pos.ne', one_div]
      linarith
    have hlog_lt : Real.log (Real.exp (2 * K * c₀) - 1) < -Real.log (n₀ : ℝ) := by
      have h1 := Real.log_lt_log hsub_pos hsub_lt
      rwa [Real.log_inv] at h1
    let ε : ℝ := -Real.log (n₀ : ℝ) - Real.log (Real.exp (2 * K * c₀) - 1)
    have hε : 0 < ε := by dsimp only [ε]; linarith
    refine existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered hH hfin hw χ
      (g := fun k : ℕ ↦ Real.log k) (a := Real.log (n₀ : ℝ)) (ε := ε) (N := N)
      (fun _ _ ↦ le_rfl) hε hN ?_
    intro e k ϑ _
    rw [pathLogOscAvg_le_coe_iff_prod_le (fun f _ ↦ by rw [hosc f]; positivity)]
    have hneg : -(Real.log (n₀ : ℝ) + ε) = Real.log (Real.exp (2 * K * c₀) - 1) := by
      dsimp only [ε]; ring
    rw [hneg]
    have hprod_eq :
        ∏ f ∈ ϑ.2.support.toFinset,
            (Real.exp (2 * preModLogOsc (expPotentialBound K a f) (expPotentialBound K b f)) - 1) =
          (Real.exp (2 * K * c₀) - 1) ^ ϑ.2.support.toFinset.card := by
      have hcongr :
          ∏ f ∈ ϑ.2.support.toFinset,
              (Real.exp (2 * preModLogOsc (expPotentialBound K a f)
                (expPotentialBound K b f)) - 1) =
            ∏ _f ∈ ϑ.2.support.toFinset, (Real.exp (2 * K * c₀) - 1) :=
        Finset.prod_congr rfl fun f _ ↦ by rw [hosc f, mul_assoc]
      rw [hcongr, Finset.prod_const]
    rw [hprod_eq, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hsub_pos]

/-- **Repaired unbounded-clique logarithmic Husimi uniqueness and global Markov theorem**:
for degree and spacing sequences `n, l` satisfying the repaired logarithmic sparse-hubs conditions
(`2 ≤ n d`, `1 ≤ l s`, `n d = 2` off `hubDepths l`, and
`(Real.log (n (hubDepths l (s + 1)))) ^ 2 ≤ l s`), any strictly increasing sequence `t` with
`2 ≤ t 0` and convergent series `HasSum (fun k ↦ Real.log (t (k + 1)) / (Real.log (t k)) ^ 2) b̄`,
letting `ā = Real.log (max 3 (t 0)) + 2 * b̄`, if `0 < ε`, `0 < κ ≤ Real.exp (-(7 * ā + ε))`,
`0 ≤ K`, and each exponential potential `φ e` bounded by `a e ≤ φ e σ ≤ b e` satisfies
`K * (b e - a e) ≤ κ * (ā + Real.log (n u.1.length))`, then the specification on
`husimiHypergraph n` admits a unique DLR-compatible probability measure `μ`, and `μ` satisfies
`IsCylinderGlobalMarkov`. -/
theorem husimi_unbounded_log_unique_dlr_globalMarkov
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {n l : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (hl : ∀ s, 1 ≤ l s)
    (hnonhub : ∀ d, d ∉ Set.range (hubDepths l) → n d = 2)
    (hgap : ∀ s, (Real.log (n (hubDepths l (s + 1)))) ^ 2 ≤ (l s : ℝ))
    {t : ℕ → ℕ} (ht : StrictMono t) (ht0 : 2 ≤ t 0) {b_bar : ℝ}
    (hb : HasSum (fun k : ℕ ↦ Real.log (t (k + 1)) / (Real.log (t k)) ^ 2) b_bar)
    {ε κ K : ℝ} (hε : 0 < ε) (hκ_pos : 0 < κ)
    (hκ_le : κ ≤ Real.exp (-(7 * (Real.log (max 3 (t 0) : ℕ) + 2 * b_bar) + ε)))
    (hK0 : 0 ≤ K)
    {φ : ↥E(husimiHypergraph n) → (HusimiVertex n → S) → ℝ}
    {a b : ↥E(husimiHypergraph n) → ℝ}
    (hφ : ∀ e : ↥E(husimiHypergraph n),
      Measurable[cylinderEvents (X := fun _ : HusimiVertex n ↦ S) e.1,
        inferInstance] (φ e))
    (hab : ∀ (e : ↥E(husimiHypergraph n)) (σ : HusimiVertex n → S),
      a e ≤ φ e σ ∧ φ e σ ≤ b e)
    (hosc : ∀ (e : ↥E(husimiHypergraph n)) (u : HusimiNode n),
      e.1 = husimiHyperedge n u →
        K * (b e - a e) ≤
          κ * ((Real.log (max 3 (t 0) : ℕ) + 2 * b_bar) + Real.log (n u.1.length)))
    (χ : Measure S) [IsProbabilityMeasure χ] :
    ∃ μ : Measure (HusimiVertex n → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible
        (preModKernel (husimiHypergraph n)
          (isLocallyFinite_husimiHypergraph n) (expPotentialWeight K φ) χ) μ ∧
      IsCylinderGlobalMarkov (husimiHypergraph n) μ ∧
      ∀ μ' : Measure (HusimiVertex n → S), IsProbabilityMeasure μ' →
        IsVolDLRCompatible
          (preModKernel (husimiHypergraph n)
            (isLocallyFinite_husimiHypergraph n) (expPotentialWeight K φ) χ) μ' →
        μ' = μ := by
  let H := husimiHypergraph n
  let hH := isLocallyFinite_husimiHypergraph n
  let hfin := hasFiniteEdges_husimiHypergraph n
  let g : ℕ → ℝ := fun k ↦ Real.log (k : ℝ)
  let φ_hub : ℕ → ℝ := fun k ↦ (Real.log ((max k 2 : ℕ) : ℝ)) ^ 2
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    cases k with
    | zero => simp [g]
    | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
  have hg_mono : Monotone g := fun m k hmk ↦ by
    cases m with
    | zero => simpa [g] using hg_nonneg k
    | succ m' => exact Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos m')) (Nat.cast_le.mpr hmk)
  have hφ_mono : Monotone φ_hub := fun m k hmk ↦ by
    have hlog_nn : 0 ≤ Real.log ((max m 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (le_max_right m 2)))
    have hlog_le : Real.log ((max m 2 : ℕ) : ℝ) ≤ Real.log ((max k 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (le_max_right m 2)))
        (by exact_mod_cast max_le_max_right 2 hmk)
    dsimp only [φ_hub]
    nlinarith
  have hφ_pos : ∀ k : ℕ, 0 < φ_hub k := fun k ↦ by
    have hgt : (1 : ℝ) < ((max k 2 : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right k 2))
    have hlog_pos : 0 < Real.log ((max k 2 : ℕ) : ℝ) := Real.log_pos hgt
    dsimp only [φ_hub]
    positivity
  have hgap' : ∀ s, φ_hub (n (hubDepths l (s + 1))) ≤ (l s : ℝ) := fun s ↦ by
    have hmax : max (n (hubDepths l (s + 1))) 2 = n (hubDepths l (s + 1)) :=
      max_eq_left (hn _)
    dsimp only [φ_hub]
    rw [hmax]
    exact hgap s
  have hsparse_lg : H.lineGraph.HasSparseHubs φ_hub 3 :=
    hasSparseHubs_of_iso (husimiLineGraphEquiv hn)
      (hasSparseHubs_husimiTree_repaired hn hl hnonhub hφ_mono hgap')
  have hb' : HasSum (fun k : ℕ ↦ g (t (k + 1)) / φ_hub (t k)) b_bar := by
    refine hb.congr_fun fun k ↦ ?_
    have htk : 2 ≤ t k := ht0.trans (ht.monotone (Nat.zero_le k))
    dsimp only [g, φ_hub]
    rw [max_eq_left htk]
  have htemp : H.lineGraph.IsTempered g (Real.log (max 3 (t 0) : ℕ) + 2 * b_bar) :=
    isTempered_of_sparseHubs_repaired H.lineGraph hsparse_lg hg_mono hg_nonneg
      hφ_mono hφ_pos ht hb'
  have ha_pos : 0 < Real.log (max 3 (t 0) : ℕ) + 2 * b_bar := by
    have hlog3 : 0 < Real.log (max 3 (t 0) : ℕ) :=
      Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) (le_max_left 3 (t 0))))
    have hb_nn : 0 ≤ b_bar :=
      hb'.nonneg fun k ↦ div_nonneg (hg_nonneg _) (hφ_pos _).le
    linarith
  have hw := isPreModWeights_expPotentialWeight hK0 hφ hab
  refine existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul hH hfin hw χ
    ha_pos hε hκ_pos hκ_le (fun _ _ ↦ le_rfl) htemp fun e ↦ ?_
  obtain ⟨u, hu⟩ := e.2
  rw [preModLogOsc_expPotentialBound,
    lineGraph_degree_husimiHypergraph_of_eq hn e u hu.symm]
  exact hosc e u hu.symm

/-- **Repaired unbounded-clique Curie–Weiss Ising Husimi uniqueness and global Markov theorem**:
for degree and spacing sequences `n, l` satisfying the repaired quadratic sparse-hubs conditions
(`2 ≤ n d`, `1 ≤ l s`, `n d = 2` off `hubDepths l`, and
`(n (hubDepths l (s + 1)) : ℝ) ^ 2 ≤ l s`), any probability measure `χ` on `Bool`, and any coupling
`0 ≤ K ≤ 2 * Real.exp (-50)`, the Curie–Weiss Ising interaction
`expPotentialWeight K (fun e σ ↦ curieWeissPotential (H.edgeVertexFinset hfin e) σ)` on
`husimiHypergraph n` admits a unique DLR-compatible probability measure `μ`, and `μ` satisfies
`IsCylinderGlobalMarkov`. -/
theorem husimi_curieWeiss_unbounded_unique_dlr_globalMarkov
    {n l : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (hl : ∀ s, 1 ≤ l s)
    (hnonhub : ∀ d, d ∉ Set.range (hubDepths l) → n d = 2)
    (hgap : ∀ s, ((n (hubDepths l (s + 1)) : ℝ) ^ 2) ≤ (l s : ℝ))
    {K : ℝ} (hK0 : 0 ≤ K) (hK_le : K ≤ 2 * Real.exp (-50))
    (χ : Measure Bool) [IsProbabilityMeasure χ] :
    let H := husimiHypergraph n
    let hH := isLocallyFinite_husimiHypergraph n
    let hfin := hasFiniteEdges_husimiHypergraph n
    let φ_CW : ↥E(H) → (HusimiVertex n → Bool) → ℝ :=
      fun e σ ↦ curieWeissPotential (H.edgeVertexFinset hfin e) σ
    ∃ μ : Measure (HusimiVertex n → Bool), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K φ_CW) χ) μ ∧
      IsCylinderGlobalMarkov H μ ∧
      ∀ μ' : Measure (HusimiVertex n → Bool), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K φ_CW) χ) μ' → μ' = μ := by
  intro H hH hfin φ_CW
  let a_CW : ↥E(H) → ℝ := fun e ↦
    -((((H.edgeVertexFinset hfin e).card / 2 : ℕ) : ℝ) / ((H.edgeVertexFinset hfin e).card : ℝ))
  let b_CW : ↥E(H) → ℝ := fun e ↦ (((H.edgeVertexFinset hfin e).card : ℝ) - 1) / 2
  have hne : ∀ e : ↥E(H), (H.edgeVertexFinset hfin e).Nonempty := fun e ↦ by
    obtain ⟨u, hu⟩ := e.2
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := card_edgeFinset_husimiHypergraph hn e u hu.symm
    rw [hemp, Finset.card_empty] at hcard
    have := hn u.1.length
    omega
  have hφ_meas : ∀ e : ↥E(H),
      Measurable[cylinderEvents (X := fun _ : HusimiVertex n ↦ Bool) e.1,
        inferInstance] (φ_CW e) := fun e ↦ by
    have hm := measurable_curieWeissPotential_cylinderEvents (H.edgeVertexFinset hfin e)
    rwa [H.coe_edgeVertexFinset hfin e] at hm
  have hab : ∀ (e : ↥E(H)) (σ : HusimiVertex n → Bool),
      a_CW e ≤ φ_CW e σ ∧ φ_CW e σ ≤ b_CW e := fun e σ ↦
    ⟨min_le_curieWeissPotential (hne e) σ, curieWeissPotential_le_max (hne e) σ⟩
  have hw := isPreModWeights_expPotentialWeight hK0 hφ_meas hab
  have htemp : H.lineGraph.IsTempered (fun k : ℕ ↦ (k : ℝ)) 7 :=
    isTempered_husimiLineGraph_quadratic hn hl hnonhub hgap
  have hg : ∀ k : ℕ, 1 ≤ k → Real.log k ≤ (k : ℝ) := fun k hk ↦ by
    have hpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hκ_le : Real.exp (-50) ≤ Real.exp (-(7 * (7 : ℝ) + 1)) := by norm_num
  refine existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul hH hfin hw χ
    (g := fun k : ℕ ↦ (k : ℝ)) (a := 7) (ε := 1) (κ := Real.exp (-50))
    (by norm_num) zero_lt_one (Real.exp_pos _) hκ_le hg htemp fun e ↦ ?_
  obtain ⟨u, hu⟩ := e.2
  have hcard : (H.edgeVertexFinset hfin e).card = n u.1.length :=
    card_edgeFinset_husimiHypergraph hn e u hu.symm
  have hdeg : H.lineGraph.degree e = n u.1.length :=
    lineGraph_degree_husimiHypergraph_of_eq hn e u hu.symm
  have hosc_le : b_CW e - a_CW e ≤ ((H.edgeVertexFinset hfin e).card : ℝ) / 2 := by
    have hcw := curieWeissOscillation_eq (hne e)
    dsimp only [a_CW, b_CW]
    linarith
  rw [preModLogOsc_expPotentialBound, hdeg]
  have hK_mul : K * (b_CW e - a_CW e) ≤ K * (((H.edgeVertexFinset hfin e).card : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hosc_le hK0
  have hcard_nn : (0 : ℝ) ≤ (n u.1.length : ℝ) := Nat.cast_nonneg _
  have hstep : K * ((n u.1.length : ℝ) / 2) ≤ Real.exp (-50) * (n u.1.length : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hK_le (div_nonneg hcard_nn (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  rw [hcard] at hK_mul
  have hexp_pos : 0 < Real.exp (-50) := Real.exp_pos _
  nlinarith

end HusimiApplications

/-! ### Section 3: Concrete intended-domain joint non-vacuity and strict extension witnesses -/

section IntendedDomainWitnesses

private def witnessL (s : ℕ) : ℕ := (2 ^ (s + 2)) ^ 2

private lemma one_le_witnessL (s : ℕ) : 1 ≤ witnessL s := by
  dsimp only [witnessL]
  have h1 : 1 ≤ 2 ^ (s + 2) := Nat.one_le_two_pow
  nlinarith

private noncomputable def witnessN (d : ℕ) : ℕ := by
  classical
  exact if h : ∃ s, d = hubDepths witnessL s then 2 ^ (Classical.choose h + 1) else 2

private lemma witnessN_hub (s : ℕ) : witnessN (hubDepths witnessL s) = 2 ^ (s + 1) := by
  classical
  have h : ∃ t, hubDepths witnessL s = hubDepths witnessL t := ⟨s, rfl⟩
  have hc : Classical.choose h = s :=
    (strictMono_hubDepths one_le_witnessL).injective (Classical.choose_spec h).symm
  simp only [witnessN, h, ↓reduceDIte, hc]

private lemma witnessN_not_hub {d : ℕ} (hd : d ∉ Set.range (hubDepths witnessL)) :
    witnessN d = 2 := by
  classical
  have h : ¬ ∃ s, d = hubDepths witnessL s := fun ⟨s, hs⟩ ↦ hd ⟨s, hs.symm⟩
  simp only [witnessN, h, ↓reduceDIte]

private lemma two_le_witnessN (d : ℕ) : 2 ≤ witnessN d := by
  classical
  by_cases h : ∃ s, d = hubDepths witnessL s
  · simp only [witnessN, h, ↓reduceDIte]
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ Classical.choose h + 1)
    omega
  · simp only [witnessN, h, ↓reduceDIte]
    omega

private lemma gap_witnessN (s : ℕ) :
    ((witnessN (hubDepths witnessL (s + 1)) : ℝ) ^ 2) ≤ (witnessL s : ℝ) := by
  rw [witnessN_hub (s + 1)]
  dsimp only [witnessL]
  rw [show s + 1 + 1 = s + 2 by omega]
  push_cast
  exact le_rfl

private lemma isHusimiNode_replicate_zero {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) :
    ∀ k : ℕ, IsHusimiNode n (List.replicate k 0)
  | 0 => trivial
  | k + 1 => by
    refine ⟨isHusimiNode_replicate_zero hn k, ?_⟩
    cases k with
    | zero =>
      have := hn 0
      simp only [List.replicate_zero, husimiChildCount_nil]
      omega
    | succ k' =>
      have := hn (k' + 1)
      simp only [List.replicate_succ, husimiChildCount_cons, List.length_replicate]
      omega

private def witnessNode (d : ℕ) : HusimiNode witnessN :=
  ⟨List.replicate d 0, isHusimiNode_replicate_zero two_le_witnessN d⟩

private lemma length_witnessNode (d : ℕ) : (witnessNode d).1.length = d :=
  List.length_replicate

private noncomputable def witnessEdge (d : ℕ) : ↥E(husimiHypergraph witnessN) :=
  ⟨husimiHyperedge witnessN (witnessNode d), ⟨witnessNode d, rfl⟩⟩

private lemma card_witnessEdge (d : ℕ) :
    ((husimiHypergraph witnessN).edgeVertexFinset
      (hasFiniteEdges_husimiHypergraph witnessN) (witnessEdge d)).card = witnessN d := by
  simpa only [length_witnessNode] using
    card_edgeFinset_husimiHypergraph two_le_witnessN (witnessEdge d) (witnessNode d) rfl

private lemma degree_witnessEdge (d : ℕ) :
    (husimiHypergraph witnessN).lineGraph.degree (witnessEdge d) = witnessN d := by
  simpa only [length_witnessNode] using
    lineGraph_degree_husimiHypergraph_of_eq two_le_witnessN (witnessEdge d) (witnessNode d) rfl

private lemma hubDepths_witnessL_pos (s : ℕ) : 0 < hubDepths witnessL (s + 1) := by
  have h1 := one_le_witnessL s
  simp only [hubDepths_succ]
  omega

private def witnessHubVertex (s : ℕ) : HusimiVertex witnessN :=
  ⟨witnessNode (hubDepths witnessL (s + 1)), by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_witnessNode, List.length_nil] at hlen
    have := hubDepths_witnessL_pos s
    omega⟩

private lemma unbounded_witness_geometry :
    let H := husimiHypergraph witnessN
    let hfin := hasFiniteEdges_husimiHypergraph witnessN
    (∀ B : ℕ, ∃ e : ↥E(H), B < (H.edgeVertexFinset hfin e).card) ∧
      (∀ B : ℕ, ∃ e : ↥E(H), B < H.lineGraph.degree e) := by
  intro H hfin
  refine ⟨fun B ↦ ⟨witnessEdge (hubDepths witnessL B), ?_⟩,
    fun B ↦ ⟨witnessEdge (hubDepths witnessL B), ?_⟩⟩
  · rw [card_witnessEdge, witnessN_hub]
    have := Nat.lt_two_pow_self (n := B + 1)
    omega
  · rw [degree_witnessEdge, witnessN_hub]
    have := Nat.lt_two_pow_self (n := B + 1)
    omega

private lemma dobrushin_unbounded_of_hub_osc_eq
    {m M : ↥E(husimiHypergraph witnessN) → ℝ≥0}
    (hmM : ∀ e : ↥E(husimiHypergraph witnessN), 0 < m e ∧ m e ≤ M e)
    {K : ℝ} (hK : 0 < K)
    (hosc_hub : ∀ s : ℕ,
      K * ((2 ^ (s + 1) : ℕ) : ℝ) ≤
        preModLogOsc (m (witnessEdge (hubDepths witnessL (s + 1))))
          (M (witnessEdge (hubDepths witnessL (s + 1))))) :
    ∀ B : ℝ, ∃ x : HusimiVertex witnessN,
      B < 2 * preModDobrushinBound (husimiHypergraph witnessN)
        (isLocallyFinite_husimiHypergraph witnessN)
        (hasFiniteEdges_husimiHypergraph witnessN) m M x := by
  let H := husimiHypergraph witnessN
  let hH := isLocallyFinite_husimiHypergraph witnessN
  let hfin := hasFiniteEdges_husimiHypergraph witnessN
  intro B
  obtain ⟨s, hs⟩ := exists_nat_gt (B / K)
  refine ⟨witnessHubVertex s, ?_⟩
  let e_s : ↥E(H) := witnessEdge (hubDepths witnessL (s + 1))
  have hmem : e_s ∈ H.incEdgesSubFinset hH (witnessHubVertex s) := by
    rw [H.mem_incEdgesSubFinset_iff]
    exact Or.inl rfl
  have hterm_nn : ∀ e ∈ H.incEdgesSubFinset hH (witnessHubVertex s),
      0 ≤ ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) :=
    fun e he ↦ by
      have hx : witnessHubVertex s ∈ H.edgeVertexFinset hfin e :=
        (H.mem_edgeVertexFinset_iff (hfin := hfin)).mpr ((H.mem_incEdgesSubFinset_iff).mp he)
      have hcard : (1 : ℝ) ≤ ((H.edgeVertexFinset hfin e).card : ℝ) :=
        by exact_mod_cast Finset.card_pos.mpr ⟨witnessHubVertex s, hx⟩
      exact mul_nonneg (by linarith) (preModLogOsc_nonneg (hmM e).1 (hmM e).2)
  have hsum_ge :
      ((H.edgeVertexFinset hfin e_s).card - 1 : ℝ) * preModLogOsc (m e_s) (M e_s) ≤
        2 * preModDobrushinBound H hH hfin m M (witnessHubVertex s) := by
    rw [preModDobrushinBound_def]
    have hcancel :
        2 * ((1 / 2 : ℝ) * ∑ e ∈ H.incEdgesSubFinset hH (witnessHubVertex s),
          ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e)) =
          ∑ e ∈ H.incEdgesSubFinset hH (witnessHubVertex s),
            ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) := by ring
    rw [hcancel]
    exact Finset.single_le_sum hterm_nn hmem
  have hcard_es : (H.edgeVertexFinset hfin e_s).card = 2 ^ (s + 2) := by
    dsimp only [e_s]
    rw [card_witnessEdge, witnessN_hub]
  have hcard_ge : (1 : ℝ) ≤ ((H.edgeVertexFinset hfin e_s).card - 1 : ℝ) := by
    rw [hcard_es]
    have h4 : 4 ≤ 2 ^ (s + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s + 2)
    have h4R : (4 : ℝ) ≤ ((2 ^ (s + 2) : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have hosc_es : K * ((2 ^ (s + 1) : ℕ) : ℝ) ≤ preModLogOsc (m e_s) (M e_s) := hosc_hub s
  have hK2_nn : 0 ≤ K * ((2 ^ (s + 1) : ℕ) : ℝ) := by positivity
  have hprod_ge :
      K * ((2 ^ (s + 1) : ℕ) : ℝ) ≤
        ((H.edgeVertexFinset hfin e_s).card - 1 : ℝ) * preModLogOsc (m e_s) (M e_s) := by
    calc K * ((2 ^ (s + 1) : ℕ) : ℝ)
        = 1 * (K * ((2 ^ (s + 1) : ℕ) : ℝ)) := (one_mul _).symm
      _ ≤ ((H.edgeVertexFinset hfin e_s).card - 1 : ℝ) * preModLogOsc (m e_s) (M e_s) :=
          mul_le_mul hcard_ge hosc_es hK2_nn (by linarith)
  have hs_lt_pow : (s : ℝ) < ((2 ^ (s + 1) : ℕ) : ℝ) := by
    have hlt : s < 2 ^ (s + 1) := by
      have := Nat.lt_two_pow_self (n := s + 1)
      omega
    exact_mod_cast hlt
  have hBK : B < K * (s : ℝ) := by
    have h1 := (div_lt_iff₀ hK).mp hs
    linarith
  have hKs : K * (s : ℝ) < K * ((2 ^ (s + 1) : ℕ) : ℝ) := mul_lt_mul_of_pos_left hs_lt_pow hK
  linarith

private noncomputable def fairBoolProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolProb : IsProbabilityMeasure fairBoolProb := ⟨by
  simp only [fairBoolProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

/-- **Concrete intended-domain joint non-vacuity and strict extension witness (Curie–Weiss Ising
on an unbounded Husimi hypergraph)**: there exists an explicit unbounded-degree Husimi hypergraph
`H = husimiHypergraph n` with `S = Bool`, fair coin reference measure `χ`, and strictly positive
Curie–Weiss coupling `K > 0` such that JOINTLY:
1. hyperedge cardinalities `(H.edgeVertexFinset hfin e).card`, line-graph degrees
   `H.lineGraph.degree e`, and logarithmic oscillations `preModLogOsc (m e) (M e)` are all
   unbounded;
2. the pre-modification weights `h` are non-constant;
3. Dobrushin's criterion fails (`2 * preModDobrushinBound` is unbounded);
4. all hypotheses of `existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered` hold jointly,
   yielding a unique DLR-compatible probability measure `μ` satisfying
   `IsCylinderGlobalMarkov H μ`. -/
theorem exists_unbounded_curieWeiss_husimi_witness :
    ∃ (n : ℕ → ℕ) (K : ℝ)
      (m M : ↥E(husimiHypergraph n) → ℝ≥0)
      (χ : Measure Bool) (_ : IsProbabilityMeasure χ)
      (g : ℕ → ℝ) (a ε : ℝ)
      (N : ↥E(husimiHypergraph n) → ℕ → ℕ)
      (μ : Measure (HusimiVertex n → Bool)) (_ : IsProbabilityMeasure μ),
      let H := husimiHypergraph n
      let hH := isLocallyFinite_husimiHypergraph n
      let hfin := hasFiniteEdges_husimiHypergraph n
      let h := expPotentialWeight K (fun e σ ↦ curieWeissPotential (H.edgeVertexFinset hfin e) σ)
      0 < K ∧
      (∀ B : ℕ, ∃ e : ↥E(H), B < (H.edgeVertexFinset hfin e).card) ∧
      (∀ B : ℕ, ∃ e : ↥E(H), B < H.lineGraph.degree e) ∧
      (∀ B : ℝ, ∃ e : ↥E(H), B < preModLogOsc (m e) (M e)) ∧
      (∃ e : ↥E(H), ∃ σ σ' : HusimiVertex n → Bool, h e σ ≠ h e σ') ∧
      (∀ B : ℝ, ∃ x : HusimiVertex n, B < 2 * preModDobrushinBound H hH hfin m M x) ∧
      IsPreModWeights H h m M ∧
      (∀ k : ℕ, 1 ≤ k → Real.log k ≤ g k) ∧
      0 < ε ∧
      (∀ e : ↥E(H), H.lineGraph.IsTemperedSequence g a e (N e)) ∧
      SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N a ε ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ ∧
      IsCylinderGlobalMarkov H μ ∧
      ∀ μ' : Measure (HusimiVertex n → Bool), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  let H := husimiHypergraph witnessN
  let hH := isLocallyFinite_husimiHypergraph witnessN
  let hfin := hasFiniteEdges_husimiHypergraph witnessN
  let K : ℝ := Real.exp (-50)
  have hK_pos : 0 < K := Real.exp_pos _
  let φ_CW : ↥E(H) → (HusimiVertex witnessN → Bool) → ℝ :=
    fun e σ ↦ curieWeissPotential (H.edgeVertexFinset hfin e) σ
  let a_CW : ↥E(H) → ℝ := fun e ↦
    -((((H.edgeVertexFinset hfin e).card / 2 : ℕ) : ℝ) / ((H.edgeVertexFinset hfin e).card : ℝ))
  let b_CW : ↥E(H) → ℝ := fun e ↦ (((H.edgeVertexFinset hfin e).card : ℝ) - 1) / 2
  let m : ↥E(H) → ℝ≥0 := expPotentialBound K a_CW
  let M : ↥E(H) → ℝ≥0 := expPotentialBound K b_CW
  have hne : ∀ e : ↥E(H), (H.edgeVertexFinset hfin e).Nonempty := fun e ↦ by
    obtain ⟨u, hu⟩ := e.2
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := card_edgeFinset_husimiHypergraph two_le_witnessN e u hu.symm
    rw [hemp, Finset.card_empty] at hcard
    have := two_le_witnessN u.1.length
    omega
  have hφ_meas : ∀ e : ↥E(H),
      Measurable[cylinderEvents (X := fun _ : HusimiVertex witnessN ↦ Bool) e.1,
        inferInstance] (φ_CW e) := fun e ↦ by
    have hm := measurable_curieWeissPotential_cylinderEvents (H.edgeVertexFinset hfin e)
    rwa [H.coe_edgeVertexFinset hfin e] at hm
  have hab : ∀ (e : ↥E(H)) (σ : HusimiVertex witnessN → Bool),
      a_CW e ≤ φ_CW e σ ∧ φ_CW e σ ≤ b_CW e := fun e σ ↦
    ⟨min_le_curieWeissPotential (hne e) σ, curieWeissPotential_le_max (hne e) σ⟩
  have hw : IsPreModWeights H (expPotentialWeight K φ_CW) m M :=
    isPreModWeights_expPotentialWeight hK_pos.le hφ_meas hab
  have htemp : H.lineGraph.IsTempered (fun k : ℕ ↦ (k : ℝ)) 7 :=
    isTempered_husimiLineGraph_quadratic two_le_witnessN one_le_witnessL
      (fun _ hd ↦ witnessN_not_hub hd) gap_witnessN
  choose N hN using htemp
  have hg : ∀ k : ℕ, 1 ≤ k → Real.log k ≤ (k : ℝ) := fun k hk ↦ by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (k : ℝ))]
  have hδ : ∀ e : ↥E(H),
      preModLogOsc (m e) (M e) ≤ K * ((7 : ℝ) + (H.lineGraph.degree e : ℝ)) := fun e ↦ by
    obtain ⟨u, hu⟩ := e.2
    have hcard := card_edgeFinset_husimiHypergraph two_le_witnessN e u hu.symm
    have hdeg := lineGraph_degree_husimiHypergraph_of_eq two_le_witnessN e u hu.symm
    have hcw := curieWeissOscillation_eq (hne e)
    have hosc_le : b_CW e - a_CW e ≤ ((H.edgeVertexFinset hfin e).card : ℝ) / 2 := by
      dsimp only [a_CW, b_CW]; linarith
    rw [preModLogOsc_expPotentialBound, hdeg]
    have h1 := mul_le_mul_of_nonneg_left hosc_le hK_pos.le
    rw [hcard] at h1
    have hnn : (0 : ℝ) ≤ (witnessN u.1.length : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hbound : SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N 7 1 :=
    fun e k ϑ hϑ ↦ pathLogOscAvg_le_of_le_kappa_mul (by norm_num) zero_lt_one hK_pos
      (by dsimp only [K]; norm_num) hg (hN e)
      (fun f ↦ preModLogOsc_nonneg (hw.m_pos f) (hw.m_le_M f)) hδ k hϑ
  have hχ : IsProbabilityMeasure fairBoolProb := isProbabilityMeasure_fairBoolProb
  obtain ⟨μ, hμ_prob, hμ_dlr, hμ_gm, hμ_uniq⟩ :=
    existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered hH hfin hw fairBoolProb
      hg zero_lt_one hN hbound
  have hosc_hub : ∀ s : ℕ,
      K * ((2 ^ (s + 1) : ℕ) : ℝ) ≤
        preModLogOsc (m (witnessEdge (hubDepths witnessL (s + 1))))
          (M (witnessEdge (hubDepths witnessL (s + 1)))) := fun s ↦ by
    let e_s := witnessEdge (hubDepths witnessL (s + 1))
    have hcard : (H.edgeVertexFinset hfin e_s).card = 2 ^ (s + 2) := by
      dsimp only [e_s]
      rw [card_witnessEdge, witnessN_hub]
    have hdiv : (H.edgeVertexFinset hfin e_s).card / 2 = 2 ^ (s + 1) := by
      rw [hcard, show 2 ^ (s + 2) = 2 * 2 ^ (s + 1) by ring, Nat.mul_div_right _ (by decide)]
    rw [preModLogOsc_expPotentialBound]
    have hdiff : b_CW e_s - a_CW e_s = ((2 ^ (s + 1) : ℕ) : ℝ) := by
      dsimp only [a_CW, b_CW]
      rw [hdiv, hcard]
      push_cast
      have hpos : (2 : ℝ) ^ (s + 2) ≠ 0 := by positivity
      rw [show (2 : ℝ) ^ (s + 2) = 2 * (2 : ℝ) ^ (s + 1) by ring] at hpos ⊢
      field_simp [hpos]
      ring
    rw [hdiff]
  have hunb_osc : ∀ B : ℝ, ∃ e : ↥E(H), B < preModLogOsc (m e) (M e) := fun B ↦ by
    obtain ⟨s, hs⟩ := exists_nat_gt (B / K)
    refine ⟨witnessEdge (hubDepths witnessL (s + 1)), ?_⟩
    have hs_lt : (s : ℝ) < ((2 ^ (s + 1) : ℕ) : ℝ) := by
      have := Nat.lt_two_pow_self (n := s + 1)
      exact_mod_cast (by omega : s < 2 ^ (s + 1))
    have hBK : B < K * (s : ℝ) := by linarith [(div_lt_iff₀ hK_pos).mp hs]
    have hKs : K * (s : ℝ) < K * ((2 ^ (s + 1) : ℕ) : ℝ) := mul_lt_mul_of_pos_left hs_lt hK_pos
    linarith [hosc_hub s]
  have hnc : ∃ e : ↥E(H), ∃ σ σ' : HusimiVertex witnessN → Bool,
      expPotentialWeight K φ_CW e σ ≠ expPotentialWeight K φ_CW e σ' := by
    let e₀ := witnessEdge 0
    obtain ⟨σ₁, hσ₁⟩ := exists_curieWeissPotential_eq_min (hne e₀)
    refine ⟨e₀, fun _ ↦ true, σ₁, fun heq ↦ ?_⟩
    have hval := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) heq
    simp only [coe_expPotentialWeight] at hval
    have harg := Real.exp_injective hval
    have hφ_eq : φ_CW e₀ (fun _ ↦ true) = φ_CW e₀ σ₁ := mul_left_cancel₀ hK_pos.ne' harg
    have hmax := curieWeissPotential_const_true (hne e₀)
    have hcard0 : (H.edgeVertexFinset hfin e₀).card = 2 := by
      dsimp only [e₀]
      rw [card_witnessEdge]
      simpa using witnessN_hub 0
    dsimp only [φ_CW] at hφ_eq
    rw [hmax, hσ₁, hcard0] at hφ_eq
    norm_num at hφ_eq
  have hdob_fail := dobrushin_unbounded_of_hub_osc_eq
    (fun e ↦ ⟨hw.m_pos e, hw.m_le_M e⟩) hK_pos hosc_hub
  have hgeom := unbounded_witness_geometry
  exact ⟨witnessN, K, m, M, fairBoolProb, hχ, fun k : ℕ ↦ (k : ℝ), 7, 1, N, μ, hμ_prob,
    hK_pos, hgeom.1, hgeom.2, hunb_osc, hnc, hdob_fail, hw, hg, zero_lt_one, hN, hbound,
    hμ_dlr, hμ_gm, hμ_uniq⟩

/-- **Concrete uncountable real-spin joint non-vacuity and strict extension witness**: on the
uncountable real spin space `ℝ` (`¬ (Set.univ : Set ℝ).Countable`) with Lebesgue reference measure
restricted to `[0, 1]`, there exists an explicit unbounded-degree Husimi hypergraph
`H = husimiHypergraph n` and continuous non-constant exponential weights `h` such that JOINTLY:
1. hyperedge cardinalities, line-graph degrees, and logarithmic oscillations are all unbounded;
2. Dobrushin's criterion fails (`2 * preModDobrushinBound` is unbounded);
3. all hypotheses of `existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered` hold jointly,
   yielding a unique DLR-compatible probability measure `μ` satisfying
   `IsCylinderGlobalMarkov H μ`. -/
theorem exists_unbounded_real_spin_husimi_witness :
    ¬ (Set.univ : Set ℝ).Countable ∧
      ∃ (n : ℕ → ℕ)
        (h : ↥E(husimiHypergraph n) → (HusimiVertex n → ℝ) → ℝ≥0)
        (m M : ↥E(husimiHypergraph n) → ℝ≥0)
        (χ : Measure ℝ) (_ : IsProbabilityMeasure χ)
        (g : ℕ → ℝ) (a ε : ℝ)
        (N : ↥E(husimiHypergraph n) → ℕ → ℕ)
        (μ : Measure (HusimiVertex n → ℝ)) (_ : IsProbabilityMeasure μ),
        let H := husimiHypergraph n
        let hH := isLocallyFinite_husimiHypergraph n
        let hfin := hasFiniteEdges_husimiHypergraph n
        (∀ B : ℕ, ∃ e : ↥E(H), B < (H.edgeVertexFinset hfin e).card) ∧
        (∀ B : ℕ, ∃ e : ↥E(H), B < H.lineGraph.degree e) ∧
        (∀ B : ℝ, ∃ e : ↥E(H), B < preModLogOsc (m e) (M e)) ∧
        (∃ e : ↥E(H), ∃ σ σ' : HusimiVertex n → ℝ, h e σ ≠ h e σ') ∧
        (∀ B : ℝ, ∃ x : HusimiVertex n,
          B < 2 * preModDobrushinBound H hH hfin m M x) ∧
        IsPreModWeights H h m M ∧
        (∀ k : ℕ, 1 ≤ k → Real.log k ≤ g k) ∧
        0 < ε ∧
        (∀ e : ↥E(H), H.lineGraph.IsTemperedSequence g a e (N e)) ∧
        SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N a ε ∧
        IsVolDLRCompatible (preModKernel H hH h χ) μ ∧
        IsCylinderGlobalMarkov H μ ∧
        ∀ μ' : Measure (HusimiVertex n → ℝ), IsProbabilityMeasure μ' →
          IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  let H := husimiHypergraph witnessN
  let hH := isLocallyFinite_husimiHypergraph witnessN
  let hfin := hasFiniteEdges_husimiHypergraph witnessN
  let χ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hχ : IsProbabilityMeasure χ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]⟩
  let K : ℝ := Real.exp (-50)
  have hK_pos : 0 < K := Real.exp_pos _
  let clamp : ℝ → ℝ := fun r ↦ max 0 (min 1 r)
  have hclamp_meas : Measurable clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  let φ_R : ↥E(H) → (HusimiVertex witnessN → ℝ) → ℝ := fun e σ ↦
    (1 / 2 : ℝ) * ∑ v ∈ H.edgeVertexFinset hfin e, clamp (σ v)
  let a_R : ↥E(H) → ℝ := fun _ ↦ 0
  let b_R : ↥E(H) → ℝ := fun e ↦ ((H.edgeVertexFinset hfin e).card : ℝ) / 2
  let h := expPotentialWeight K φ_R
  let m := expPotentialBound K a_R
  let M := expPotentialBound K b_R
  have hφ_meas : ∀ e : ↥E(H),
      Measurable[cylinderEvents (X := fun _ : HusimiVertex witnessN ↦ ℝ) e.1,
        inferInstance] (φ_R e) := fun e ↦ by
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun v hv ↦ ?_) _
    have hve : v ∈ e.1 := (H.mem_edgeVertexFinset_iff (hfin := hfin)).mp hv
    exact hclamp_meas.comp (Measurable.of_comap_le (le_iSup₂
      (f := fun (j : HusimiVertex witnessN) (_ : j ∈ e.1) ↦
        MeasurableSpace.comap (fun σ : HusimiVertex witnessN → ℝ ↦ σ j) inferInstance)
      v hve))
  have hab : ∀ (e : ↥E(H)) (σ : HusimiVertex witnessN → ℝ),
      a_R e ≤ φ_R e σ ∧ φ_R e σ ≤ b_R e := fun e σ ↦ by
    dsimp only [a_R, b_R, φ_R]
    refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ ↦ le_max_left 0 _), ?_⟩
    have hsum : ∑ v ∈ H.edgeVertexFinset hfin e, clamp (σ v) ≤
        ((H.edgeVertexFinset hfin e).card : ℝ) := by
      calc ∑ v ∈ H.edgeVertexFinset hfin e, clamp (σ v)
          ≤ ∑ _v ∈ H.edgeVertexFinset hfin e, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ max_le (by norm_num) (min_le_left 1 _)
        _ = ((H.edgeVertexFinset hfin e).card : ℝ) := by simp
    linarith
  have hw : IsPreModWeights H h m M := isPreModWeights_expPotentialWeight hK_pos.le hφ_meas hab
  have htemp : H.lineGraph.IsTempered (fun k : ℕ ↦ (k : ℝ)) 7 :=
    isTempered_husimiLineGraph_quadratic two_le_witnessN one_le_witnessL
      (fun _ hd ↦ witnessN_not_hub hd) gap_witnessN
  choose N hN using htemp
  have hg : ∀ k : ℕ, 1 ≤ k → Real.log k ≤ (k : ℝ) := fun k hk ↦ by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (k : ℝ))]
  have hδ : ∀ e : ↥E(H),
      preModLogOsc (m e) (M e) ≤ K * ((7 : ℝ) + (H.lineGraph.degree e : ℝ)) := fun e ↦ by
    obtain ⟨u, hu⟩ := e.2
    have hcard := card_edgeFinset_husimiHypergraph two_le_witnessN e u hu.symm
    have hdeg := lineGraph_degree_husimiHypergraph_of_eq two_le_witnessN e u hu.symm
    rw [preModLogOsc_expPotentialBound, hdeg]
    dsimp only [a_R, b_R]
    rw [sub_zero, hcard]
    have hnn : (0 : ℝ) ≤ (witnessN u.1.length : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hbound : SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N 7 1 :=
    fun e k ϑ hϑ ↦ pathLogOscAvg_le_of_le_kappa_mul (by norm_num) zero_lt_one hK_pos
      (by dsimp only [K]; norm_num) hg (hN e)
      (fun f ↦ preModLogOsc_nonneg (hw.m_pos f) (hw.m_le_M f)) hδ k hϑ
  obtain ⟨μ, hμ_prob, hμ_dlr, hμ_gm, hμ_uniq⟩ :=
    existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered hH hfin hw χ
      hg zero_lt_one hN hbound
  have hosc_hub : ∀ s : ℕ,
      K * ((2 ^ (s + 1) : ℕ) : ℝ) ≤
        preModLogOsc (m (witnessEdge (hubDepths witnessL (s + 1))))
          (M (witnessEdge (hubDepths witnessL (s + 1)))) := fun s ↦ by
    let e_s := witnessEdge (hubDepths witnessL (s + 1))
    rw [preModLogOsc_expPotentialBound]
    dsimp only [a_R, b_R]
    rw [sub_zero, card_witnessEdge, witnessN_hub]
    push_cast
    rw [show (2 : ℝ) ^ (s + 2) / 2 = (2 : ℝ) ^ (s + 1) by ring]
  have hunb_osc : ∀ B : ℝ, ∃ e : ↥E(H), B < preModLogOsc (m e) (M e) := fun B ↦ by
    obtain ⟨s, hs⟩ := exists_nat_gt (B / K)
    refine ⟨witnessEdge (hubDepths witnessL (s + 1)), ?_⟩
    have hs_lt : (s : ℝ) < ((2 ^ (s + 1) : ℕ) : ℝ) := by
      have := Nat.lt_two_pow_self (n := s + 1)
      exact_mod_cast (by omega : s < 2 ^ (s + 1))
    have hBK : B < K * (s : ℝ) := by linarith [(div_lt_iff₀ hK_pos).mp hs]
    have hKs : K * (s : ℝ) < K * ((2 ^ (s + 1) : ℕ) : ℝ) := mul_lt_mul_of_pos_left hs_lt hK_pos
    linarith [hosc_hub s]
  have hnc : ∃ e : ↥E(H), ∃ σ σ' : HusimiVertex witnessN → ℝ, h e σ ≠ h e σ' := by
    let e₀ := witnessEdge 0
    refine ⟨e₀, fun _ ↦ 0, fun _ ↦ 1, fun heq ↦ ?_⟩
    have hval := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) heq
    simp only [h, coe_expPotentialWeight] at hval
    have hφ_eq : φ_R e₀ (fun _ ↦ 0) = φ_R e₀ (fun _ ↦ 1) :=
      mul_left_cancel₀ hK_pos.ne' (Real.exp_injective hval)
    have hcard0 : (H.edgeVertexFinset hfin e₀).card = 2 := by
      dsimp only [e₀]
      rw [card_witnessEdge]
      simpa using witnessN_hub 0
    dsimp only [φ_R, clamp] at hφ_eq
    norm_num [hcard0] at hφ_eq
  have hdob_fail := dobrushin_unbounded_of_hub_osc_eq
    (fun e ↦ ⟨hw.m_pos e, hw.m_le_M e⟩) hK_pos hosc_hub
  have hgeom := unbounded_witness_geometry
  exact ⟨Cardinal.not_countable_real, witnessN, h, m, M, χ, hχ, fun k : ℕ ↦ (k : ℝ), 7, 1, N,
    μ, hμ_prob, hgeom.1, hgeom.2, hunb_osc, hnc, hdob_fail, hw, hg, zero_lt_one, hN, hbound,
    hμ_dlr, hμ_gm, hμ_uniq⟩

end IntendedDomainWitnesses

end Papers.arxiv_2304_11369
