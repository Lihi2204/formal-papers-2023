module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Anoop Thomas, Birenjith
   Sasidharan, "Hierarchical Coded Gradient Aggregation Based on Layered MDS Codes",
   arXiv:2311.14116 (v1), https://arxiv.org/abs/2311.14116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14116.LayeredCode
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layerwise Helper Aggregation Strategy and Master Decodability

This module formalizes the helper aggregation strategy `𝒜_ν = (𝒜_{ν,1}, …, 𝒜_{ν,n_h})` from
Section II-B and Algorithm 2 of `arXiv:2311.14116v1`,
including the edge equivalence partition `ℐ^{(ℓ)}`, the lexicographic candidate map
`φ : ℐ^{(ℓ)} → 𝒮^{(ℓ)}`, the image cardinality bound `β^{(ℓ)} ≤ min {n_e, choose (ν + s) s}`,
the worst-case saturation construction for `n_e ≥ choose n_h s`, the total helper-to-master
symbol count `∑_j m_j(ε) = ∑_ℓ ν β^{(ℓ)}`, and master gradient decodability (`IsValidScheme`).

## Main declarations

- `Papers.arxiv_2311_14116.layerCandidateSets`,
  `Papers.arxiv_2311_14116.layerErasure`,
  `Papers.arxiv_2311_14116.edgeEquivClass`,
  `Papers.arxiv_2311_14116.edgePartition`: candidate `s`-subsets `𝒮^{(ℓ)}` of `ℋ_ℓ` and the
  layer erasure equivalence partition `ℐ^{(ℓ)}` of edge nodes.
- `Papers.arxiv_2311_14116.coveringCandidates`,
  `Papers.arxiv_2311_14116.edgeCandidate`,
  `Papers.arxiv_2311_14116.classCandidate`,
  `Papers.arxiv_2311_14116.activeCandidateSets`,
  `Papers.arxiv_2311_14116.layerBeta`: lexicographic assignment `φ` and active candidate count
  `β^{(ℓ)} = |φ(ℐ^{(ℓ)})|`.
- `Papers.arxiv_2311_14116.layerBeta_le`,
  `Papers.arxiv_2311_14116.worstCaseErasureMatrix`,
  `Papers.arxiv_2311_14116.layerBeta_worstCaseErasureMatrix`: upper bound
  `β^{(ℓ)} ≤ min {n_e, choose (ν + s) s}` and saturation `β^{(ℓ)} = choose (ν + s) s` when
  `n_e ≥ choose n_h s`.
- `Papers.arxiv_2311_14116.layeredAggregationStrategy`,
  `Papers.arxiv_2311_14116.sum_layeredAggregationStrategy_msgLen`,
  `Papers.arxiv_2311_14116.layeredScheme_isValid`: helper aggregation strategy `𝒜_ν`, exact
  symbol count `∑_j m_j(ε) = ∑_ℓ ν β^{(ℓ)}`, and master recovery of the global gradient.

## Source correspondence

- `arXiv:2311.14116v1`, Section II-B and Algorithm 2.
- `arXiv:2311.14116v1`, Section III-B (`\eqref{eq:chmscheme}`, Lemma 1, and Theorem 2).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_14116

/-- Collection `𝒮^{(ℓ)}` of all `s`-element subsets of the layer helper set `ℋ_ℓ`. -/
noncomputable def layerCandidateSets (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) :
    Finset (Finset (Fin n_h)) :=
  (layerSet n_h s ν ℓ).powersetCard s

/-- Membership characterization for `layerCandidateSets`. -/
@[simp]
theorem mem_layerCandidateSets {n_h s ν : ℕ} {ℓ : Fin (numLayers n_h s ν)}
    {S : Finset (Fin n_h)} :
    S ∈ layerCandidateSets n_h s ν ℓ ↔ S ⊆ layerSet n_h s ν ℓ ∧ S.card = s := by
  simp [layerCandidateSets, Finset.mem_powersetCard]

/-- Cardinality of `layerCandidateSets n_h s ν ℓ` is `choose (ν + s) s`. -/
theorem card_layerCandidateSets (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) :
    (layerCandidateSets n_h s ν ℓ).card = Nat.choose (ν + s) s := by
  rw [layerCandidateSets, Finset.card_powersetCard, card_layerSet]

/-- Erased helpers `ℰ_i ∩ ℋ_ℓ` for edge `i` within layer `ℓ`. -/
noncomputable def layerErasure {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e) :
    Finset (Fin n_h) :=
  erasureSet ε i ∩ layerSet n_h s ν ℓ

/-- Membership characterization for `layerErasure`. -/
@[simp]
theorem mem_layerErasure {n_e n_h s ν : ℕ} {ε : Matrix (Fin n_e) (Fin n_h) Bool}
    {ℓ : Fin (numLayers n_h s ν)} {i : Fin n_e} {j : Fin n_h} :
    j ∈ layerErasure s ν ε ℓ i ↔ j ∈ erasureSet ε i ∧ j ∈ layerSet n_h s ν ℓ := by
  simp [layerErasure]

/-- Equivalence class `ℐ^{(ℓ)}_δ` of edges sharing the same erased helper subset in layer `ℓ`. -/
noncomputable def edgeEquivClass {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e) :
    Finset (Fin n_e) :=
  Finset.univ.filter fun k ↦ layerErasure s ν ε ℓ k = layerErasure s ν ε ℓ i

/-- Partition `ℐ^{(ℓ)}` of `[n_e]` into erasure-footprint equivalence classes at layer `ℓ`. -/
noncomputable def edgePartition {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) :
    Finset (Finset (Fin n_e)) :=
  Finset.univ.image (edgeEquivClass s ν ε ℓ)

/-- The number of equivalence classes in `edgePartition` is at most `n_e`. -/
theorem card_edgePartition_le {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) :
    (edgePartition s ν ε ℓ).card ≤ n_e := by
  calc
    (edgePartition s ν ε ℓ).card ≤ (Finset.univ : Finset (Fin n_e)).card :=
      Finset.card_image_le
    _ = n_e := Fintype.card_fin n_e

/-- Candidate `s`-subsets `Ψ(E) = {S ∈ 𝒮^{(ℓ)} | E ⊆ S}` covering an erasure footprint `E`. -/
noncomputable def coveringCandidates (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν))
    (E : Finset (Fin n_h)) : Finset (Finset (Fin n_h)) :=
  (layerCandidateSets n_h s ν ℓ).filter fun S ↦ E ⊆ S

/-- Membership characterization for `coveringCandidates`. -/
@[simp]
theorem mem_coveringCandidates {n_h s ν : ℕ} {ℓ : Fin (numLayers n_h s ν)}
    {E S : Finset (Fin n_h)} :
    S ∈ coveringCandidates n_h s ν ℓ E ↔
      (S ⊆ layerSet n_h s ν ℓ ∧ S.card = s) ∧ E ⊆ S := by
  simp [coveringCandidates]

/-- Whenever `E ⊆ ℋ_ℓ` and `|E| ≤ s`, there is an `s`-subset of `ℋ_ℓ` containing `E`. -/
theorem coveringCandidates_nonempty {n_h s ν : ℕ} (ℓ : Fin (numLayers n_h s ν))
    {E : Finset (Fin n_h)} (hEsub : E ⊆ layerSet n_h s ν ℓ) (hEcard : E.card ≤ s) :
    (coveringCandidates n_h s ν ℓ E).Nonempty := by
  have hdiff_card : (layerSet n_h s ν ℓ \ E).card = (ν + s) - E.card := by
    rw [Finset.card_sdiff_of_subset hEsub, card_layerSet]
  have hle : s - E.card ≤ (layerSet n_h s ν ℓ \ E).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨E ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxE | hxT
    · exact hEsub hxE
    · exact (Finset.mem_sdiff.mp (hTsub hxT)).1
  · have hdisj : Disjoint E T := by
      rw [Finset.disjoint_left]
      intro x hxE hxT
      exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxE
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  · exact Finset.subset_union_left

/-- Lexicographically smallest `s`-subset in `coveringCandidates n_h s ν ℓ E`. -/
noncomputable def minCoveringCandidate (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν))
    (E : Finset (Fin n_h)) (hE : (coveringCandidates n_h s ν ℓ E).Nonempty) :
    Finset (Fin n_h) :=
  @Finset.min' (Finset (Fin n_h)) (finsetLexLinearOrder n_h) (coveringCandidates n_h s ν ℓ E) hE

/-- `minCoveringCandidate` belongs to `coveringCandidates`. -/
theorem minCoveringCandidate_mem (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν))
    (E : Finset (Fin n_h)) (hE : (coveringCandidates n_h s ν ℓ E).Nonempty) :
    minCoveringCandidate n_h s ν ℓ E hE ∈ coveringCandidates n_h s ν ℓ E :=
  @Finset.min'_mem _ (finsetLexLinearOrder n_h) _ hE

/-- `minCoveringCandidate` is lexicographically minimal among `coveringCandidates`. -/
theorem minCoveringCandidate_le (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν))
    (E : Finset (Fin n_h)) (hE : (coveringCandidates n_h s ν ℓ E).Nonempty)
    {S : Finset (Fin n_h)} (hS : S ∈ coveringCandidates n_h s ν ℓ E) :
    @LE.le _ (finsetLexLinearOrder n_h).toLE (minCoveringCandidate n_h s ν ℓ E hE) S :=
  @Finset.min'_le _ (finsetLexLinearOrder n_h) _ S hS

/-- Candidate `s`-subset `φ([i])` assigned to edge `i` in layer `ℓ` (defaulting to `Finset.univ`
outside the valid erasure regime so channel causality holds unconditionally). -/
noncomputable def edgeCandidate {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e) :
    Finset (Fin n_h) :=
  if hE : (coveringCandidates n_h s ν ℓ (layerErasure s ν ε ℓ i)).Nonempty then
    minCoveringCandidate n_h s ν ℓ (layerErasure s ν ε ℓ i) hE
  else
    Finset.univ

/-- Evaluation of `edgeCandidate` when `coveringCandidates` is nonempty. -/
theorem edgeCandidate_of_nonempty {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e)
    (hE : (coveringCandidates n_h s ν ℓ (layerErasure s ν ε ℓ i)).Nonempty) :
    edgeCandidate s ν ε ℓ i =
      minCoveringCandidate n_h s ν ℓ (layerErasure s ν ε ℓ i) hE := by
  simp [edgeCandidate, hE]

/-- `edgeCandidate` depends only on the layer erasure footprint `layerErasure s ν ε ℓ i`. -/
theorem edgeCandidate_congr_layerErasure {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) {i k : Fin n_e}
    (h : layerErasure s ν ε ℓ i = layerErasure s ν ε ℓ k) :
    edgeCandidate s ν ε ℓ i = edgeCandidate s ν ε ℓ k := by
  simp [edgeCandidate, h]

/-- Every edge's layer erasure footprint is contained in its assigned `edgeCandidate`. -/
theorem layerErasure_subset_edgeCandidate {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e) :
    layerErasure s ν ε ℓ i ⊆ edgeCandidate s ν ε ℓ i := by
  unfold edgeCandidate
  split_ifs with hE
  · have hmem : minCoveringCandidate n_h s ν ℓ (layerErasure s ν ε ℓ i) hE ∈
        coveringCandidates n_h s ν ℓ (layerErasure s ν ε ℓ i) :=
      @Finset.min'_mem _ (finsetLexLinearOrder n_h) _ hE
    exact (Finset.mem_filter.mp hmem).2
  · exact Finset.subset_univ _

/-- For `ε ∈ erasureMatrices n_e n_h s`, `edgeCandidate s ν ε ℓ i` belongs to
`layerCandidateSets n_h s ν ℓ`. -/
theorem edgeCandidate_mem_layerCandidateSets {n_e n_h s ν : ℕ}
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s)
    (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e) :
    edgeCandidate s ν ε ℓ i ∈ layerCandidateSets n_h s ν ℓ := by
  have hsub : layerErasure s ν ε ℓ i ⊆ layerSet n_h s ν ℓ := Finset.inter_subset_right
  have hcard : (layerErasure s ν ε ℓ i).card ≤ s :=
    (Finset.card_le_card Finset.inter_subset_left).trans (mem_erasureMatrices.mp hε i)
  have hE : (coveringCandidates n_h s ν ℓ (layerErasure s ν ε ℓ i)).Nonempty :=
    coveringCandidates_nonempty ℓ hsub hcard
  unfold edgeCandidate
  simp only [hE, ↓reduceDIte]
  have hmem : minCoveringCandidate n_h s ν ℓ (layerErasure s ν ε ℓ i) hE ∈
      coveringCandidates n_h s ν ℓ (layerErasure s ν ε ℓ i) :=
    @Finset.min'_mem _ (finsetLexLinearOrder n_h) _ hE
  exact (Finset.mem_filter.mp hmem).1

/-- When an edge's layer erasure footprint already has cardinality `s`, `edgeCandidate` equals
that exact footprint. -/
theorem edgeCandidate_eq_of_card_layerErasure_eq {n_e n_h s ν : ℕ}
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s)
    (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e)
    (hcard : (layerErasure s ν ε ℓ i).card = s) :
    edgeCandidate s ν ε ℓ i = layerErasure s ν ε ℓ i := by
  have hmem := edgeCandidate_mem_layerCandidateSets hε ℓ i
  have hcand_card : (edgeCandidate s ν ε ℓ i).card = s :=
    (Finset.mem_powersetCard.mp hmem).2
  have hsub := layerErasure_subset_edgeCandidate s ν ε ℓ i
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Mapping `φ : ℐ^{(ℓ)} → 𝒮^{(ℓ)}` defined on equivalence classes `I ∈ edgePartition`. -/
noncomputable def classCandidate {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν))
    (I : Finset (Fin n_e)) : Finset (Fin n_h) :=
  if hI : I.Nonempty then edgeCandidate s ν ε ℓ hI.choose else Finset.univ

/-- On `edgeEquivClass s ν ε ℓ i`, `classCandidate` evaluates to `edgeCandidate s ν ε ℓ i`. -/
theorem classCandidate_edgeEquivClass {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (i : Fin n_e) :
    classCandidate s ν ε ℓ (edgeEquivClass s ν ε ℓ i) = edgeCandidate s ν ε ℓ i := by
  have hne : (edgeEquivClass s ν ε ℓ i).Nonempty := ⟨i, by simp [edgeEquivClass]⟩
  unfold classCandidate
  simp only [hne, ↓reduceDIte]
  have hmem : hne.choose ∈ edgeEquivClass s ν ε ℓ i := hne.choose_spec
  have hfoot : layerErasure s ν ε ℓ hne.choose = layerErasure s ν ε ℓ i :=
    (Finset.mem_filter.mp hmem).2
  exact edgeCandidate_congr_layerErasure s ν ε ℓ hfoot

/-- Image `φ(ℐ^{(ℓ)})` of active candidate `s`-subsets at layer `ℓ`. -/
noncomputable def activeCandidateSets {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) :
    Finset (Finset (Fin n_h)) :=
  (edgePartition s ν ε ℓ).image (classCandidate s ν ε ℓ)

/-- `activeCandidateSets s ν ε ℓ` coincides with the image of `edgeCandidate s ν ε ℓ` over
`Fin n_e`. -/
theorem activeCandidateSets_eq_image_edgeCandidate {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) :
    activeCandidateSets s ν ε ℓ = Finset.univ.image (edgeCandidate s ν ε ℓ) := by
  ext S
  simp only [activeCandidateSets, edgePartition, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (classCandidate_edgeEquivClass s ν ε ℓ i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨edgeEquivClass s ν ε ℓ i, ⟨i, rfl⟩, classCandidate_edgeEquivClass s ν ε ℓ i⟩

/-- Number of active candidate subsets `β^{(ℓ)} = |φ(ℐ^{(ℓ)})|` at layer `ℓ`. -/
noncomputable def layerBeta {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) : ℕ :=
  (activeCandidateSets s ν ε ℓ).card

/-- Unfolding lemma for `layerBeta`. -/
theorem layerBeta_def {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) :
    layerBeta s ν ε ℓ = (activeCandidateSets s ν ε ℓ).card := by rfl

/-- Uniform upper bound `β^{(ℓ)} ≤ min {n_e, choose (ν + s) s}` (Section II-B & Lemma 1). -/
theorem layerBeta_le {n_e n_h s ν : ℕ}
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s)
    (ℓ : Fin (numLayers n_h s ν)) :
    layerBeta s ν ε ℓ ≤ min n_e (Nat.choose (ν + s) s) := by
  refine le_min ?_ ?_
  · calc
      layerBeta s ν ε ℓ ≤ (edgePartition s ν ε ℓ).card := Finset.card_image_le
      _ ≤ n_e := card_edgePartition_le s ν ε ℓ
  · have hsub : activeCandidateSets s ν ε ℓ ⊆ layerCandidateSets n_h s ν ℓ := by
      rw [activeCandidateSets_eq_image_edgeCandidate]
      intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact edgeCandidate_mem_layerCandidateSets hε ℓ i
    calc
      layerBeta s ν ε ℓ ≤ (layerCandidateSets n_h s ν ℓ).card := Finset.card_le_card hsub
      _ = Nat.choose (ν + s) s := card_layerCandidateSets n_h s ν ℓ

/-- Union of equivalence classes `ℐ = ⋃_{I ∈ φ⁻¹(S)} I` mapped to `S` at layer `ℓ`. -/
noncomputable def candidateFiber {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν))
    (S : Finset (Fin n_h)) : Finset (Fin n_e) :=
  Finset.univ.filter fun i ↦ edgeCandidate s ν ε ℓ i = S

/-- Membership characterization for `candidateFiber`. -/
@[simp]
theorem mem_candidateFiber {n_e n_h s ν : ℕ} {ε : Matrix (Fin n_e) (Fin n_h) Bool}
    {ℓ : Fin (numLayers n_h s ν)} {S : Finset (Fin n_h)} {i : Fin n_e} :
    i ∈ candidateFiber s ν ε ℓ S ↔ edgeCandidate s ν ε ℓ i = S := by
  simp [candidateFiber]

/-- `candidateFiber` equals the disjoint union of preimage equivalence classes in `ℐ^{(ℓ)}`. -/
theorem candidateFiber_eq_biUnion {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν))
    (S : Finset (Fin n_h)) :
    candidateFiber s ν ε ℓ S =
      ((edgePartition s ν ε ℓ).filter fun I ↦ classCandidate s ν ε ℓ I = S).biUnion id := by
  ext i
  simp only [candidateFiber, edgePartition, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · intro hi
    refine ⟨edgeEquivClass s ν ε ℓ i, ⟨⟨i, rfl⟩, ?_⟩, ?_⟩
    · rw [classCandidate_edgeEquivClass, hi]
    · simp [edgeEquivClass]
  · rintro ⟨_, ⟨⟨k, rfl⟩, hkS⟩, hik⟩
    rw [classCandidate_edgeEquivClass] at hkS
    have hfoot : layerErasure s ν ε ℓ i = layerErasure s ν ε ℓ k :=
      (Finset.mem_filter.mp hik).2
    rw [edgeCandidate_congr_layerErasure s ν ε ℓ hfoot, hkS]

/-- Summing over `activeCandidateSets s ν ε ℓ` and their fibers partitions `Fin n_e`. -/
theorem sum_candidateFiber_eq {M : Type*} [AddCommMonoid M] {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (ℓ : Fin (numLayers n_h s ν)) (f : Fin n_e → M) :
    ∑ S ∈ activeCandidateSets s ν ε ℓ, ∑ i ∈ candidateFiber s ν ε ℓ S, f i =
      ∑ i : Fin n_e, f i := by
  rw [activeCandidateSets_eq_image_edgeCandidate]
  exact Finset.sum_fiberwise_of_maps_to (g := edgeCandidate s ν ε ℓ)
    (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) f

/-- Lexicographic order indicator on `(ℓ, S)` task pairs for Algorithm 2. -/
def taskLexIndicator (n_h s ν : ℕ) (p : Fin (numLayers n_h s ν) × Finset (Fin n_h)) :
    Lex (Fin (numLayers n_h s ν) × Lex (Fin n_h → OrderDual Bool)) :=
  toLex (p.1, finsetLexIndicator n_h p.2)

/-- Injectivity of `taskLexIndicator`. -/
theorem taskLexIndicator_injective (n_h s ν : ℕ) :
    Function.Injective (taskLexIndicator n_h s ν) := by
  intro p q h
  have hpq := ofLex.injective h
  have h1 : p.1 = q.1 := (Prod.mk.inj hpq).1
  have h2 : p.2 = q.2 := finsetLexIndicator_injective n_h (Prod.mk.inj hpq).2
  exact Prod.ext h1 h2

/-- Lexicographic linear order on `(ℓ, S)` task pairs matching Algorithm 2's loop order. -/
@[instance_reducible]
noncomputable def taskLexLinearOrder (n_h s ν : ℕ) :
    LinearOrder (Fin (numLayers n_h s ν) × Finset (Fin n_h)) :=
  LinearOrder.lift' (taskLexIndicator n_h s ν) (taskLexIndicator_injective n_h s ν)

/-- Set of `(ℓ, S)` aggregation tasks assigned to helper `j` on erasure matrix `ε`. -/
noncomputable def helperTasks {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h) :
    Finset (Fin (numLayers n_h s ν) × Finset (Fin n_h)) :=
  ((Finset.univ : Finset (Fin (numLayers n_h s ν))).biUnion fun ℓ ↦
    (activeCandidateSets s ν ε ℓ).image fun S ↦ (ℓ, S)).filter fun p ↦
      j ∈ layerSet n_h s ν p.1 \ p.2

/-- Membership characterization for `helperTasks`. -/
@[simp]
theorem mem_helperTasks {n_e n_h s ν : ℕ} {ε : Matrix (Fin n_e) (Fin n_h) Bool}
    {j : Fin n_h} {p : Fin (numLayers n_h s ν) × Finset (Fin n_h)} :
    p ∈ helperTasks s ν ε j ↔
      p.2 ∈ activeCandidateSets s ν ε p.1 ∧ j ∈ layerSet n_h s ν p.1 \ p.2 := by
  simp only [helperTasks, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨ℓ, S, hS, rfl⟩, hj⟩
    exact ⟨hS, hj⟩
  · rintro ⟨hS, hj⟩
    exact ⟨⟨p.1, p.2, hS, Prod.mk.eta⟩, hj⟩

/-- Ordered enumeration of helper `j`'s aggregation tasks in Algorithm 2. -/
noncomputable def helperTaskEmb {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h) :
    Fin (helperTasks s ν ε j).card → (Fin (numLayers n_h s ν) × Finset (Fin n_h)) :=
  fun idx ↦
    (@Finset.orderEmbOfFin (Fin (numLayers n_h s ν) × Finset (Fin n_h))
      (taskLexLinearOrder n_h s ν) (helperTasks s ν ε j) (helperTasks s ν ε j).card rfl) idx

/-- Every task enumerated by `helperTaskEmb` lies in `helperTasks`. -/
theorem helperTaskEmb_mem {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h)
    (idx : Fin (helperTasks s ν ε j).card) :
    helperTaskEmb s ν ε j idx ∈ helperTasks s ν ε j :=
  @Finset.orderEmbOfFin_mem (Fin (numLayers n_h s ν) × Finset (Fin n_h))
    (taskLexLinearOrder n_h s ν) (helperTasks s ν ε j) (helperTasks s ν ε j).card rfl idx

/-- The range of `helperTaskEmb` coincides with `helperTasks`. -/
theorem range_helperTaskEmb {n_e n_h : ℕ} (s ν : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h) :
    Set.range (helperTaskEmb s ν ε j) =
      (helperTasks s ν ε j : Set (Fin (numLayers n_h s ν) × Finset (Fin n_h))) :=
  @Finset.range_orderEmbOfFin (Fin (numLayers n_h s ν) × Finset (Fin n_h))
    (taskLexLinearOrder n_h s ν) (helperTasks s ν ε j) (helperTasks s ν ε j).card rfl

/-- Helper aggregation strategy `𝒜_ν = (𝒜_{ν,1}, …, 𝒜_{ν,n_h})` from Section II-B and
Algorithm 2. -/
noncomputable def layeredAggregationStrategy {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d : ℕ} (h1 : 1 ≤ ν + s) :
    AggregationStrategy F n_e n_h d (subpacketization n_h s ν) where
  msgLen ε j := (helperTasks s ν ε j).card
  aggregate ε j c idx :=
    let p := helperTaskEmb s ν ε j idx
    have hp : p ∈ helperTasks s ν ε j := helperTaskEmb_mem s ν ε j idx
    have hj : j ∈ layerSet n_h s ν p.1 :=
      (Finset.mem_sdiff.mp (mem_helperTasks.mp hp).2).1
    ∑ i ∈ candidateFiber s ν ε p.1 p.2, c i j (columnSlot n_h s ν h1 p.1 j hj)
  respectsErasure ε j c₁ c₂ hunerased := by
    funext idx a
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hp : helperTaskEmb s ν ε j idx ∈ helperTasks s ν ε j :=
      helperTaskEmb_mem s ν ε j idx
    have hsdiff := (mem_helperTasks.mp hp).2
    have hj_layer : j ∈ layerSet n_h s ν (helperTaskEmb s ν ε j idx).1 :=
      (Finset.mem_sdiff.mp hsdiff).1
    have hj_notS : j ∉ (helperTaskEmb s ν ε j idx).2 :=
      (Finset.mem_sdiff.mp hsdiff).2
    have hiS : edgeCandidate s ν ε (helperTaskEmb s ν ε j idx).1 i =
        (helperTaskEmb s ν ε j idx).2 :=
      (Finset.mem_filter.mp hi).2
    have hnot_erased : ε i j = false := by
      by_cases hij : ε i j = true
      · exfalso
        have hj_er : j ∈ layerErasure s ν ε (helperTaskEmb s ν ε j idx).1 i :=
          Finset.mem_inter.mpr ⟨mem_erasureSet.mpr hij, hj_layer⟩
        have hj_S : j ∈ (helperTaskEmb s ν ε j idx).2 := by
          rw [← hiS]
          exact layerErasure_subset_edgeCandidate s ν ε _ i hj_er
        exact hj_notS hj_S
      · exact Bool.eq_false_iff.mpr hij
    rw [hunerased i hnot_erased]

/-- Double-counting formula `\eqref{eq:chmscheme}`: the total number of alphabet symbols sent by
all `n_h` helpers to the master equals `∑_{ℓ ∈ [L]} ν * β^{(ℓ)}`. -/
theorem sum_layeredAggregationStrategy_msgLen {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d : ℕ} (h1 : 1 ≤ ν + s)
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s) :
    ∑ j : Fin n_h, (layeredAggregationStrategy (F := F) (d := d) h1).msgLen ε j =
      ∑ ℓ : Fin (numLayers n_h s ν), ν * layerBeta s ν ε ℓ := by
  dsimp [layeredAggregationStrategy, helperTasks]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hbiUnion :
      ∑ p ∈ ((Finset.univ : Finset (Fin (numLayers n_h s ν))).biUnion fun ℓ ↦
          (activeCandidateSets s ν ε ℓ).image fun S ↦ (ℓ, S)),
        ∑ j : Fin n_h, (if j ∈ layerSet n_h s ν p.1 \ p.2 then 1 else 0) =
      ∑ ℓ : Fin (numLayers n_h s ν),
        ∑ S ∈ activeCandidateSets s ν ε ℓ,
          ∑ j : Fin n_h, (if j ∈ layerSet n_h s ν ℓ \ S then 1 else 0) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_image]
      intro S₁ _ S₂ _ h
      exact (Prod.mk.inj h).2
    · intro ℓ₁ _ ℓ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨S₂, _, h2⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj h2).1.symm
  rw [hbiUnion]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hterm :
      ∀ S ∈ activeCandidateSets s ν ε ℓ,
        (∑ j : Fin n_h, if j ∈ layerSet n_h s ν ℓ \ S then (1 : ℕ) else 0) = ν := by
    intro S hS
    rw [← Finset.card_filter]
    have hfilter :
        (Finset.univ.filter fun j : Fin n_h ↦ j ∈ layerSet n_h s ν ℓ \ S) =
          layerSet n_h s ν ℓ \ S := by
      ext j
      simp
    rw [hfilter]
    rw [activeCandidateSets_eq_image_edgeCandidate] at hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    have hcand := edgeCandidate_mem_layerCandidateSets hε ℓ i
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hcand
    rw [Finset.card_sdiff_of_subset hSsub, card_layerSet, hScard]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, layerBeta]

/-- Lexicographically ordered enumeration of all `s`-element subsets of `Fin n_h`. -/
noncomputable def allSSubsetsEmb (n_h s : ℕ) : Fin (Nat.choose n_h s) → Finset (Fin n_h) :=
  fun idx ↦
    (@Finset.orderEmbOfFin (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
      ((Finset.univ : Finset (Fin n_h)).powersetCard s) (Nat.choose n_h s) (by simp)) idx

/-- Worst-case erasure matrix `ε*` used in Section III-B (`\eqref{eq:chmeq}`) when
`n_e ≥ choose n_h s`: the first `choose n_h s` edges enumerate all `s`-element subsets of
`Fin n_h`, and any remaining edges repeat the first `s`-subset. -/
noncomputable def worstCaseErasureMatrix (n_e n_h s : ℕ) (hs : s ≤ n_h) :
    Matrix (Fin n_e) (Fin n_h) Bool :=
  have hpos : 0 < Nat.choose n_h s := Nat.choose_pos hs
  Matrix.of fun i j ↦
    if hi : i.1 < Nat.choose n_h s then
      decide (j ∈ allSSubsetsEmb n_h s ⟨i.1, hi⟩)
    else
      decide (j ∈ allSSubsetsEmb n_h s ⟨0, hpos⟩)

/-- Every row of `worstCaseErasureMatrix` has erasure cardinality exactly `s`. -/
theorem worstCaseErasureMatrix_mem_exactErasureMatrices (n_e n_h s : ℕ) (hs : s ≤ n_h) :
    worstCaseErasureMatrix n_e n_h s hs ∈ exactErasureMatrices n_e n_h s := by
  rw [mem_exactErasureMatrices]
  intro i
  have hpos : 0 < Nat.choose n_h s := Nat.choose_pos hs
  by_cases hi : i.1 < Nat.choose n_h s
  · have hset : erasureSet (worstCaseErasureMatrix n_e n_h s hs) i =
        allSSubsetsEmb n_h s ⟨i.1, hi⟩ := by
      ext j
      rw [mem_erasureSet]
      simp [worstCaseErasureMatrix, hi]
    rw [hset]
    have hmem : allSSubsetsEmb n_h s ⟨i.1, hi⟩ ∈
        (Finset.univ : Finset (Fin n_h)).powersetCard s :=
      @Finset.orderEmbOfFin_mem (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
        ((Finset.univ : Finset (Fin n_h)).powersetCard s) (Nat.choose n_h s) (by simp) ⟨i.1, hi⟩
    exact (Finset.mem_powersetCard.mp hmem).2
  · have hset : erasureSet (worstCaseErasureMatrix n_e n_h s hs) i =
        allSSubsetsEmb n_h s ⟨0, hpos⟩ := by
      ext j
      rw [mem_erasureSet]
      simp [worstCaseErasureMatrix, hi]
    rw [hset]
    have hmem : allSSubsetsEmb n_h s ⟨0, hpos⟩ ∈
        (Finset.univ : Finset (Fin n_h)).powersetCard s :=
      @Finset.orderEmbOfFin_mem (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
        ((Finset.univ : Finset (Fin n_h)).powersetCard s) (Nat.choose n_h s) (by simp) ⟨0, hpos⟩
    exact (Finset.mem_powersetCard.mp hmem).2

/-- `worstCaseErasureMatrix` also lies in `erasureMatrices n_e n_h s`. -/
theorem worstCaseErasureMatrix_mem_erasureMatrices (n_e n_h s : ℕ) (hs : s ≤ n_h) :
    worstCaseErasureMatrix n_e n_h s hs ∈ erasureMatrices n_e n_h s :=
  exactErasureMatrices_subset_erasureMatrices n_e n_h s
    (worstCaseErasureMatrix_mem_exactErasureMatrices n_e n_h s hs)

/-- Under `worstCaseErasureMatrix`, `φ` is surjective onto `𝒮^{(ℓ)}` at every layer `ℓ`, so
`β^{(ℓ)}(ε*) = choose (ν + s) s` (Section III-B, `\eqref{eq:chmeq}`). -/
theorem layerBeta_worstCaseErasureMatrix {n_e n_h s ν : ℕ} (h2 : ν + s ≤ n_h)
    (hne : Nat.choose n_h s ≤ n_e) (ℓ : Fin (numLayers n_h s ν)) :
    layerBeta s ν (worstCaseErasureMatrix n_e n_h s (by omega)) ℓ =
      Nat.choose (ν + s) s := by
  have hs : s ≤ n_h := by omega
  have hε := worstCaseErasureMatrix_mem_erasureMatrices n_e n_h s hs
  have hsub : activeCandidateSets s ν (worstCaseErasureMatrix n_e n_h s hs) ℓ ⊆
      layerCandidateSets n_h s ν ℓ := by
    rw [activeCandidateSets_eq_image_edgeCandidate]
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact edgeCandidate_mem_layerCandidateSets hε ℓ i
  have hsup : layerCandidateSets n_h s ν ℓ ⊆
      activeCandidateSets s ν (worstCaseErasureMatrix n_e n_h s hs) ℓ := by
    intro S hS
    obtain ⟨hSsub_layer, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hSin : S ∈ (Finset.univ : Finset (Fin n_h)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    have hrange : Set.range (allSSubsetsEmb n_h s) =
        (((Finset.univ : Finset (Fin n_h)).powersetCard s : Finset _) : Set _) :=
      @Finset.range_orderEmbOfFin (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
        ((Finset.univ : Finset (Fin n_h)).powersetCard s) (Nat.choose n_h s) (by simp)
    have hSrange : S ∈ Set.range (allSSubsetsEmb n_h s) := by
      rw [hrange]
      exact hSin
    obtain ⟨idx, hidx⟩ := hSrange
    let i : Fin n_e := ⟨idx.1, lt_of_lt_of_le idx.2 hne⟩
    have her : erasureSet (worstCaseErasureMatrix n_e n_h s hs) i = S := by
      ext j
      rw [mem_erasureSet]
      simp [worstCaseErasureMatrix, i, idx.2, hidx]
    have hlayer_er : layerErasure s ν (worstCaseErasureMatrix n_e n_h s hs) ℓ i = S := by
      unfold layerErasure
      rw [her, Finset.inter_eq_left.mpr hSsub_layer]
    have hcand_eq : edgeCandidate s ν (worstCaseErasureMatrix n_e n_h s hs) ℓ i = S := by
      rw [edgeCandidate_eq_of_card_layerErasure_eq hε ℓ i (by rw [hlayer_er, hScard]), hlayer_er]
    rw [activeCandidateSets_eq_image_edgeCandidate]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hcand_eq⟩
  have heq : activeCandidateSets s ν (worstCaseErasureMatrix n_e n_h s hs) ℓ =
      layerCandidateSets n_h s ν ℓ :=
    Finset.Subset.antisymm hsub hsup
  rw [layerBeta, heq, card_layerCandidateSets]

/-- Master recovery of a single `(ℓ, S)` candidate fiber's aggregated gradient subvectors from
the `ν` helpers in `ℋ_ℓ \ S`. -/
noncomputable def decodeLayerCandidate {F : Type*} [Field F] [DecidableEq F] {n_e n_h s ν d : ℕ}
    (h1 : 1 ≤ ν + s)
    {C_MDS : TauCeti.LinearCode F (Fin (ν + s))} (hMDS : TauCeti.IsMDS C_MDS)
    {G : Matrix (Fin ν) (Fin (ν + s)) F} (hG : C_MDS.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row)
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s)
    (ℓ : Fin (numLayers n_h s ν)) (S : Finset (Fin n_h))
    (hS : S ∈ activeCandidateSets s ν ε ℓ)
    (v : ∀ j : Fin n_h, Fin ((layeredAggregationStrategy (F := F) (d := d) h1).msgLen ε j) →
      Alphabet F d)
    (a : Fin d) : Fin ν → F :=
  let R : Finset (Fin (ν + s)) :=
    (layerSet n_h s ν ℓ \ S).attach.image fun j ↦
      layerPos n_h s ν ℓ j.1 (Finset.mem_sdiff.mp j.2).1
  have hRcard : R.card = ν := by
    have hinj : Function.Injective (fun j : ↥(layerSet n_h s ν ℓ \ S) ↦
        layerPos n_h s ν ℓ j.1 (Finset.mem_sdiff.mp j.2).1) := by
      intro j₁ j₂ heq
      have h1' := congrArg (layerElem n_h s ν ℓ) heq
      simp only [layerElem_layerPos] at h1'
      exact Subtype.ext h1'
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hS' := hS
    rw [activeCandidateSets_eq_image_edgeCandidate] at hS'
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hS'
    obtain ⟨hSsub, hScard⟩ :=
      Finset.mem_powersetCard.mp (edgeCandidate_mem_layerCandidateSets hε ℓ i₀)
    rw [Finset.card_sdiff_of_subset hSsub, card_layerSet, hScard]
    omega
  let e := Equiv.ofBijective _ (mds_submatrix_bijective hMDS hG hli hRcard)
  e.symm fun r : R ↦
    let jSub : ↥(layerSet n_h s ν ℓ \ S) := (Finset.mem_image.mp r.2).choose
    have htask : (ℓ, S) ∈ helperTasks s ν ε jSub.1 :=
      mem_helperTasks.mpr ⟨hS, jSub.2⟩
    have hrange : (ℓ, S) ∈ Set.range (helperTaskEmb s ν ε jSub.1) := by
      rw [range_helperTaskEmb]
      exact htask
    let idx := Classical.choose hrange
    v jSub.1 idx a

private theorem layeredAggregationStrategy_aggregate_eq_of_task {F : Type*} [AddCommMonoid F]
    {n_e n_h s ν d : ℕ} (h1 : 1 ≤ ν + s)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h)
    (c : Fin n_e → Fin n_h → Fin (subpacketization n_h s ν) → Alphabet F d)
    (idx : Fin (helperTasks s ν ε j).card) (ℓ : Fin (numLayers n_h s ν)) (S : Finset (Fin n_h))
    (hidx : helperTaskEmb s ν ε j idx = (ℓ, S)) (hj : j ∈ layerSet n_h s ν ℓ) :
    (layeredAggregationStrategy (F := F) (d := d) h1).aggregate ε j c idx =
      ∑ i ∈ candidateFiber s ν ε ℓ S, c i j (columnSlot n_h s ν h1 ℓ j hj) := by
  have hp : helperTaskEmb s ν ε j idx ∈ helperTasks s ν ε j := helperTaskEmb_mem s ν ε j idx
  have hj' : j ∈ layerSet n_h s ν (helperTaskEmb s ν ε j idx).1 :=
    (Finset.mem_sdiff.mp (mem_helperTasks.mp hp).2).1
  change ∑ i ∈ candidateFiber s ν ε (helperTaskEmb s ν ε j idx).1 (helperTaskEmb s ν ε j idx).2,
      c i j (columnSlot n_h s ν h1 (helperTaskEmb s ν ε j idx).1 j hj') = _
  have h1' : (helperTaskEmb s ν ε j idx).1 = ℓ := congrArg Prod.fst hidx
  have h2' : (helperTaskEmb s ν ε j idx).2 = S := congrArg Prod.snd hidx
  revert h1' h2' hj'
  generalize helperTaskEmb s ν ε j idx = p
  cases p with
  | mk ℓ' S' =>
    dsimp only
    intro hℓ hj' hS
    subst ℓ'
    subst S'
    rfl

/-- Correctness of `decodeLayerCandidate`: given aggregated outputs of `𝒜_ν` on codewords of
`𝒞_ν`, it recovers the exact sum of gradient fragments over `candidateFiber s ν ε ℓ S`. -/
theorem decodeLayerCandidate_eq_sum {F : Type*} [Field F] [DecidableEq F] {p n_e n_h s ν d : ℕ}
    (h1 : 1 ≤ ν + s) (hp : p = numPartitions n_h s ν * d)
    {C_MDS : TauCeti.LinearCode F (Fin (ν + s))} (hMDS : TauCeti.IsMDS C_MDS)
    {G : Matrix (Fin ν) (Fin (ν + s)) F} (hG : C_MDS.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row)
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ erasureMatrices n_e n_h s)
    (ℓ : Fin (numLayers n_h s ν)) (S : Finset (Fin n_h))
    (hS : S ∈ activeCandidateSets s ν ε ℓ)
    (g : Fin n_e → (Fin p → F)) (a : Fin d) :
    decodeLayerCandidate h1 hMDS hG hli hε ℓ S hS
        (fun j ↦ (layeredAggregationStrategy (F := F) (d := d) h1).aggregate ε j
          (fun i ↦ layeredClientCode h1 hp G (g i))) a =
      fun m ↦ ∑ i ∈ candidateFiber s ν ε ℓ S, gradientEquiv hp (g i) ℓ m a := by
  unfold decodeLayerCandidate
  dsimp only
  set R : Finset (Fin (ν + s)) :=
    (layerSet n_h s ν ℓ \ S).attach.image fun j ↦
      layerPos n_h s ν ℓ j.1 (Finset.mem_sdiff.mp j.2).1
  have hRcard : R.card = ν := by
    have hinj : Function.Injective (fun j : ↥(layerSet n_h s ν ℓ \ S) ↦
        layerPos n_h s ν ℓ j.1 (Finset.mem_sdiff.mp j.2).1) := by
      intro j₁ j₂ heq
      have h1' := congrArg (layerElem n_h s ν ℓ) heq
      simp only [layerElem_layerPos] at h1'
      exact Subtype.ext h1'
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hS' := hS
    rw [activeCandidateSets_eq_image_edgeCandidate] at hS'
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hS'
    obtain ⟨hSsub, hScard⟩ :=
      Finset.mem_powersetCard.mp (edgeCandidate_mem_layerCandidateSets hε ℓ i₀)
    rw [Finset.card_sdiff_of_subset hSsub, card_layerSet, hScard]
    omega
  let e := Equiv.ofBijective _ (mds_submatrix_bijective hMDS hG hli hRcard)
  apply e.injective
  rw [Equiv.apply_symm_apply]
  ext r
  dsimp only [e, Equiv.ofBijective_apply]
  set jSub : ↥(layerSet n_h s ν ℓ \ S) := (Finset.mem_image.mp r.2).choose
  have hjSub_pos : layerPos n_h s ν ℓ jSub.1 (Finset.mem_sdiff.mp jSub.2).1 = r.1 :=
    (Finset.mem_image.mp r.2).choose_spec.2
  have htask : (ℓ, S) ∈ helperTasks s ν ε jSub.1 :=
    mem_helperTasks.mpr ⟨hS, jSub.2⟩
  have hrange : (ℓ, S) ∈ Set.range (helperTaskEmb s ν ε jSub.1) := by
    rw [range_helperTaskEmb]
    exact htask
  set idx := Classical.choose hrange
  have hidx_spec : helperTaskEmb s ν ε jSub.1 idx = (ℓ, S) := Classical.choose_spec hrange
  rw [layeredAggregationStrategy_aggregate_eq_of_task h1 ε jSub.1 _ idx ℓ S hidx_spec
    (Finset.mem_sdiff.mp jSub.2).1]
  simp only [Finset.sum_apply, layeredClientCode_apply_columnSlot, encodeLayer_apply, hjSub_pos]
  rw [Finset.sum_comm]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]

/-- **Master gradient recovery (Scheme Validity)**: for `1 ≤ ν`, `p = λ * d`, and any
full-row-rank generator matrix `G` of a `[ν + s, ν]`-MDS code `C_MDS`, the layered coding scheme
`(𝒞_ν, 𝒜_ν)` enables the master to recover `∑_i g_i` under every erasure pattern
`ε ∈ erasureMatrices n_e n_h s`. -/
theorem layeredScheme_isValid {F : Type*} [Field F] [DecidableEq F] {p n_e n_h s ν d : ℕ}
    (hν : 1 ≤ ν) (hp : p = numPartitions n_h s ν * d)
    {C_MDS : TauCeti.LinearCode F (Fin (ν + s))} (hMDS : TauCeti.IsMDS C_MDS)
    {G : Matrix (Fin ν) (Fin (ν + s)) F} (hG : C_MDS.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    IsValidScheme
      (layeredClientCode (by omega : 1 ≤ ν + s) hp G)
      (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s))
      (erasureMatrices n_e n_h s) := by
  have h1 : 1 ≤ ν + s := by omega
  rw [isValidScheme_iff]
  refine ⟨fun ε hε v ↦ (gradientEquiv hp).symm fun ℓ m a ↦
    ∑ S ∈ (activeCandidateSets s ν ε ℓ).attach,
      decodeLayerCandidate h1 hMDS hG hli hε ℓ S.1 S.2 v a m, ?_⟩
  intro ε hε g
  apply (gradientEquiv hp).injective
  rw [LinearEquiv.apply_symm_apply]
  ext ℓ m a
  simp_rw [decodeLayerCandidate_eq_sum h1 hp hMDS hG hli hε ℓ _ _ g a]
  rw [Finset.sum_attach (activeCandidateSets s ν ε ℓ)
    (fun S ↦ ∑ i ∈ candidateFiber s ν ε ℓ S, gradientEquiv hp (g i) ℓ m a)]
  rw [sum_candidateFiber_eq]
  rw [globalGradient_def, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]

/-- Master gradient recovery specialized to the fixed-straggler ensemble
`exactErasureMatrices n_e n_h s`. -/
theorem layeredScheme_isValid_exact {F : Type*} [Field F] [DecidableEq F] {p n_e n_h s ν d : ℕ}
    (hν : 1 ≤ ν) (hp : p = numPartitions n_h s ν * d)
    {C_MDS : TauCeti.LinearCode F (Fin (ν + s))} (hMDS : TauCeti.IsMDS C_MDS)
    {G : Matrix (Fin ν) (Fin (ν + s)) F} (hG : C_MDS.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    IsValidScheme
      (layeredClientCode (by omega : 1 ≤ ν + s) hp G)
      (layeredAggregationStrategy (F := F) (d := d) (by omega : 1 ≤ ν + s))
      (exactErasureMatrices n_e n_h s) := by
  have hvalid := layeredScheme_isValid (n_e := n_e) hν hp hMDS hG hli
  rw [isValidScheme_iff] at hvalid ⊢
  obtain ⟨decode, hdec⟩ := hvalid
  refine ⟨fun ε hε ↦ decode ε (exactErasureMatrices_subset_erasureMatrices n_e n_h s hε), ?_⟩
  intro ε hε g
  exact hdec ε (exactErasureMatrices_subset_erasureMatrices n_e n_h s hε) g

end Papers.arxiv_2311_14116
