module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dodongeh, A. Moussavi, R. Nikandish,
   "Strong resolving graph of the intersection graph in commutative rings", arXiv:2309.13284 (v1),
   https://arxiv.org/abs/2309.13284. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongResolving
public import PaperLib.RingTheory.Ideal.IntersectionGraph
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Mixed-Product Factor Support and General Local PIR Product Infrastructure

This module provides the factor-component, zero-component-count, support-equivalence, and
induced-subgraph infrastructure supporting Section 3 (Part 2) of Dodongeh, Moussavi, and Nikandish,
*"Strong resolving graph of the intersection graph in commutative rings"* (`arXiv:2309.13284v1`),
proved under standard Lean axioms:

1. **Mixed-product factor projections and support API**: `mixedLeftComp`, `mixedRightComp`,
   `mixedZeroCompCount`, `mixedSameSupport`, and `mixedNonZeroCompSubgraph`, together with their
   `_def` and `@[simp, grind =]` characterizations.
2. **General strong resolving graph theory for finite products of local Artinian PIRs**:
   `piComp`, `piSameSupport`, `piZeroCount`, `pi_mutuallyMaximallyDistant_of_sameSupport`,
   `pi_mutuallyMaximallyDistant_iff`, `pi_not_mutuallyMaximallyDistant_of_zero_of_pos`,
   `pi_mem_strongResolvingVertex_of_pos`, `piNonZeroCompSubgraph`,
   `piNonZeroCompSubgraph_connected`, and `piNonZeroCompSubgraph_indepNum`.

## Main declarations

* `Papers.arxiv_2309_13284.mixedLeftComp`, `Papers.arxiv_2309_13284.mixedLeftComp_def`,
  `Papers.arxiv_2309_13284.mixedRightComp`, `Papers.arxiv_2309_13284.mixedRightComp_def`.
* `Papers.arxiv_2309_13284.mixedZeroCompCount`,
  `Papers.arxiv_2309_13284.mixedZeroCompCount_def`,
  `Papers.arxiv_2309_13284.mixedZeroCompCount_pos_iff`,
  `Papers.arxiv_2309_13284.mixedZeroCompCount_eq_zero_iff`.
* `Papers.arxiv_2309_13284.mixedSameSupport`, `Papers.arxiv_2309_13284.mixedSameSupport_def`,
  `Papers.arxiv_2309_13284.mixedSameSupport_iff`.
* `Papers.arxiv_2309_13284.mixedNonZeroCompSubgraph`,
  `Papers.arxiv_2309_13284.mixedNonZeroCompSubgraph_def`,
  `Papers.arxiv_2309_13284.mixedNonZeroCompSubgraph_verts`,
  `Papers.arxiv_2309_13284.mixedNonZeroCompSubgraph_adj`,
  `Papers.arxiv_2309_13284.mixedNonZeroCompSubgraph_coe_adj`.
* `Papers.arxiv_2309_13284.piComp`, `Papers.arxiv_2309_13284.piComp_def`,
  `Papers.arxiv_2309_13284.pi_piComp`, `Papers.arxiv_2309_13284.piSameSupport`,
  `Papers.arxiv_2309_13284.piSameSupport_def`, `Papers.arxiv_2309_13284.piZeroCount`,
  `Papers.arxiv_2309_13284.piZeroCount_def`, `Papers.arxiv_2309_13284.piZeroCount_pos_iff`,
  `Papers.arxiv_2309_13284.piZeroCount_eq_zero_iff`.
* `Papers.arxiv_2309_13284.pi_mutuallyMaximallyDistant_of_sameSupport`,
  `Papers.arxiv_2309_13284.pi_mutuallyMaximallyDistant_iff`,
  `Papers.arxiv_2309_13284.pi_not_mutuallyMaximallyDistant_of_zero_of_pos`,
  `Papers.arxiv_2309_13284.pi_mem_strongResolvingVertex_of_pos`.
* `Papers.arxiv_2309_13284.piNonZeroCompSubgraph`,
  `Papers.arxiv_2309_13284.piNonZeroCompSubgraph_def`,
  `Papers.arxiv_2309_13284.piNonZeroCompSubgraph_verts`,
  `Papers.arxiv_2309_13284.piNonZeroCompSubgraph_adj`,
  `Papers.arxiv_2309_13284.piNonZeroCompSubgraph_coe_adj`,
  `Papers.arxiv_2309_13284.piNonZeroCompSubgraph_connected`,
  `Papers.arxiv_2309_13284.piNonZeroCompSubgraph_indepNum`.

## Source correspondence

* `main.tex` (Section 3, Part 2 supporting infrastructure for
  `\label{dimprod7}`, and `\label{isomorphism4}`).

## Formalization Notes

None (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2309_13284

/-! ### 1. Mixed Product Decomposition and Support API -/

section MixedSupportAPI

variable {m n : ℕ} {S : Fin m → Type*} [∀ i, Semiring (S i)]
  {F : Fin n → Type*} [∀ j, Semiring (F j)] {R : Type*} [Semiring R]

/-- The `i`-th factor ideal in `S i` of a proper nonzero ideal `I` of `R` under `e`. -/
@[expose] def mixedLeftComp (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) (i : Fin m) : Ideal (S i) :=
  Ideal.piOrderIso (Ideal.map (RingHom.fst ((i : Fin m) → S i) ((j : Fin n) → F j))
    (I.1.map (e : R →+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))) i

/-- Definitional unfolding of `mixedLeftComp`. -/
theorem mixedLeftComp_def (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) (i : Fin m) :
    mixedLeftComp e I i =
      Ideal.piOrderIso (Ideal.map (RingHom.fst ((i : Fin m) → S i) ((j : Fin n) → F j))
        (I.1.map (e : R →+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))) i :=
  rfl

/-- The `j`-th factor ideal in `F j` of a proper nonzero ideal `I` of `R` under `e`. -/
@[expose] def mixedRightComp (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) (j : Fin n) : Ideal (F j) :=
  Ideal.piOrderIso (Ideal.map (RingHom.snd ((i : Fin m) → S i) ((j : Fin n) → F j))
    (I.1.map (e : R →+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))) j

/-- Definitional unfolding of `mixedRightComp`. -/
theorem mixedRightComp_def (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) (j : Fin n) :
    mixedRightComp e I j =
      Ideal.piOrderIso (Ideal.map (RingHom.snd ((i : Fin m) → S i) ((j : Fin n) → F j))
        (I.1.map (e : R →+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))) j :=
  rfl

/-- The number of zero factor components of a proper nonzero ideal `I` of `R` under the mixed
product decomposition `e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)`. -/
@[expose] noncomputable def mixedZeroCompCount
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦ mixedLeftComp e I i = ⊥).card +
    (Finset.univ.filter fun j : Fin n ↦ mixedRightComp e I j = ⊥).card

/-- Definitional unfolding of `mixedZeroCompCount`. -/
theorem mixedZeroCompCount_def (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) :
    mixedZeroCompCount e I = by
      classical
      exact (Finset.univ.filter fun i : Fin m ↦ mixedLeftComp e I i = ⊥).card +
        (Finset.univ.filter fun j : Fin n ↦ mixedRightComp e I j = ⊥).card :=
  rfl

/-- Positivity characterization for `mixedZeroCompCount`. -/
@[simp, grind =]
theorem mixedZeroCompCount_pos_iff (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) :
    0 < mixedZeroCompCount e I ↔
      (∃ i : Fin m, mixedLeftComp e I i = ⊥) ∨ (∃ j : Fin n, mixedRightComp e I j = ⊥) := by
  classical
  rw [mixedZeroCompCount_def, add_pos_iff, Finset.card_pos, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Vanishing characterization for `mixedZeroCompCount`. -/
@[simp, grind =]
theorem mixedZeroCompCount_eq_zero_iff (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) :
    mixedZeroCompCount e I = 0 ↔
      (∀ i : Fin m, mixedLeftComp e I i ≠ ⊥) ∧ (∀ j : Fin n, mixedRightComp e I j ≠ ⊥) := by
  classical
  simp [mixedZeroCompCount_def, Finset.filter_eq_empty_iff]

/-- Two proper nonzero ideals `I` and `J` of `R` have the same support under `e` if they vanish
on the exact same factor coordinates. -/
@[expose] def mixedSameSupport (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I J : Ideal.nonTrivialIdeals R) : Prop :=
  (∀ i : Fin m, mixedLeftComp e I i = ⊥ ↔ mixedLeftComp e J i = ⊥) ∧
    (∀ j : Fin n, mixedRightComp e I j = ⊥ ↔ mixedRightComp e J j = ⊥)

/-- Definitional unfolding of `mixedSameSupport`. -/
theorem mixedSameSupport_def (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I J : Ideal.nonTrivialIdeals R) :
    mixedSameSupport e I J ↔
      (∀ i : Fin m, mixedLeftComp e I i = ⊥ ↔ mixedLeftComp e J i = ⊥) ∧
        (∀ j : Fin n, mixedRightComp e I j = ⊥ ↔ mixedRightComp e J j = ⊥) :=
  Iff.rfl

/-- Coordinate characterization of `mixedSameSupport`. -/
@[simp, grind =]
theorem mixedSameSupport_iff (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I J : Ideal.nonTrivialIdeals R) :
    mixedSameSupport e I J ↔
      (∀ i : Fin m, mixedLeftComp e I i = ⊥ ↔ mixedLeftComp e J i = ⊥) ∧
        (∀ j : Fin n, mixedRightComp e I j = ⊥ ↔ mixedRightComp e J j = ⊥) :=
  Iff.rfl

/-- The induced subgraph of `(Ideal.intersectionGraph R).strongResolvingVertexGraph` on vertices
having at least one zero factor component under `e`. -/
@[expose] noncomputable def mixedNonZeroCompSubgraph
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.Subgraph :=
  (⊤ : (Ideal.intersectionGraph R).strongResolvingVertexGraph.Subgraph).induce
    {I : (Ideal.intersectionGraph R).strongResolvingVertex | 0 < mixedZeroCompCount e I.1}

/-- Definitional unfolding of `mixedNonZeroCompSubgraph`. -/
theorem mixedNonZeroCompSubgraph_def (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    mixedNonZeroCompSubgraph e =
      (⊤ : (Ideal.intersectionGraph R).strongResolvingVertexGraph.Subgraph).induce
        {I : (Ideal.intersectionGraph R).strongResolvingVertex |
          0 < mixedZeroCompCount e I.1} :=
  rfl

/-- Vertex set characterization for `mixedNonZeroCompSubgraph`. -/
@[simp, grind =]
theorem mixedNonZeroCompSubgraph_verts (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    (mixedNonZeroCompSubgraph e).verts =
      {I : (Ideal.intersectionGraph R).strongResolvingVertex | 0 < mixedZeroCompCount e I.1} :=
  rfl

/-- Adjacency characterization for `mixedNonZeroCompSubgraph`. -/
@[simp, grind =]
theorem mixedNonZeroCompSubgraph_adj (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (u v : (Ideal.intersectionGraph R).strongResolvingVertex) :
    (mixedNonZeroCompSubgraph e).Adj u v ↔
      0 < mixedZeroCompCount e u.1 ∧ 0 < mixedZeroCompCount e v.1 ∧
        (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj u v := by
  simp [mixedNonZeroCompSubgraph_def]

/-- Adjacency characterization for the coerced simple graph `(mixedNonZeroCompSubgraph e).coe`. -/
theorem mixedNonZeroCompSubgraph_coe_adj
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (u v : (mixedNonZeroCompSubgraph e).verts) :
    (mixedNonZeroCompSubgraph e).coe.Adj u v ↔
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj u.1 v.1 := by
  have hu : 0 < mixedZeroCompCount e u.1.1 := u.2
  have hv : 0 < mixedZeroCompCount e v.1.1 := v.2
  change (mixedNonZeroCompSubgraph e).Adj u.1 v.1 ↔ _
  simp [hu, hv]

end MixedSupportAPI

/-! ### 2. General Strong Resolving Theory for Finite Products of Local Artinian PIRs -/

section GeneralLocalPIRProduct

variable {ι : Type*} [Fintype ι] {T : ι → Type*}

/-- Coordinate projection `Ideal.piOrderIso I.1 k` of a proper nonzero ideal `I` in `Π k, T k`. -/
@[expose] def piComp [∀ k, Semiring (T k)] (I : Ideal.nonTrivialIdeals (Π k, T k)) (k : ι) :
    Ideal (T k) :=
  Ideal.piOrderIso I.1 k

/-- Definitional unfolding of `piComp`. -/
theorem piComp_def [∀ k, Semiring (T k)] (I : Ideal.nonTrivialIdeals (Π k, T k)) (k : ι) :
    piComp I k = Ideal.piOrderIso I.1 k :=
  rfl

/-- Reconstruction of `I.1` as `Ideal.pi (piComp I)`. -/
theorem pi_piComp [∀ k, Semiring (T k)] (I : Ideal.nonTrivialIdeals (Π k, T k)) :
    Ideal.pi (piComp I) = I.1 :=
  Ideal.piOrderIso.symm_apply_apply I.1

private lemma exists_piComp_ne_bot [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) : ∃ k, piComp I k ≠ ⊥ := by
  by_contra h; push Not at h
  exact I.2.1 ((pi_piComp I).symm.trans (Ideal.pi_eq_bot_iff.mpr (funext h)))

/-- Two proper nonzero ideals in `Π k, T k` have the same support if they vanish on the same
coordinates. -/
@[expose] def piSameSupport [∀ k, Semiring (T k)]
    (I J : Ideal.nonTrivialIdeals (Π k, T k)) : Prop :=
  ∀ k, piComp I k = ⊥ ↔ piComp J k = ⊥

/-- Definitional unfolding of `piSameSupport`. -/
theorem piSameSupport_def [∀ k, Semiring (T k)]
    (I J : Ideal.nonTrivialIdeals (Π k, T k)) :
    piSameSupport I J ↔ ∀ k, piComp I k = ⊥ ↔ piComp J k = ⊥ :=
  Iff.rfl

/-- Number of zero coordinates of a proper nonzero ideal in `Π k, T k`. -/
@[expose] noncomputable def piZeroCount [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) : ℕ := by
  classical exact (Finset.univ.filter fun k : ι ↦ piComp I k = ⊥).card

/-- Definitional unfolding of `piZeroCount`. -/
theorem piZeroCount_def [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) :
    piZeroCount I = by classical exact (Finset.univ.filter fun k : ι ↦ piComp I k = ⊥).card :=
  rfl

/-- Positivity characterization for `piZeroCount`. -/
theorem piZeroCount_pos_iff [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) : 0 < piZeroCount I ↔ ∃ k, piComp I k = ⊥ := by
  classical simp [piZeroCount, Finset.card_pos, Finset.Nonempty]

/-- Vanishing characterization for `piZeroCount`. -/
theorem piZeroCount_eq_zero_iff [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) : piZeroCount I = 0 ↔ ∀ k, piComp I k ≠ ⊥ := by
  classical simp [piZeroCount, Finset.filter_eq_empty_iff]

private lemma pi_intersectionGraph_adj_iff [∀ k, CommRing (T k)] [∀ k, IsLocalRing (T k)]
    [∀ k, IsPrincipalIdealRing (T k)] (I J : Ideal.nonTrivialIdeals (Π k, T k)) :
    (Ideal.intersectionGraph (Π k, T k)).Adj I J ↔
      I ≠ J ∧ ∃ k, piComp I k ≠ ⊥ ∧ piComp J k ≠ ⊥ := by
  rw [Ideal.intersectionGraph_adj, and_congr_right_iff]; intro _
  conv_lhs => rw [← pi_piComp I, ← pi_piComp J]
  rw [Ideal.pi_inf_ne_bot_iff]
  refine exists_congr fun k ↦ ⟨fun h ↦ ⟨fun hI ↦ h ?_, fun hJ ↦ h ?_⟩, fun ⟨hI, hJ⟩ ↦ ?_⟩
  · simp [hI]
  · simp [hJ]
  · exact IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing hI hJ

private lemma pi_edist_eq_two_of_ne_of_not_adj [∀ k, CommRing (T k)] [∀ k, IsLocalRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty))
    {I J : Ideal.nonTrivialIdeals (Π k, T k)} (hIJ : I ≠ J)
    (hnadj : ¬ (Ideal.intersectionGraph (Π k, T k)).Adj I J) :
    (Ideal.intersectionGraph (Π k, T k)).edist I J = 2 := by
  have hpi := Ideal.intersectionGraph_pi_connected_and_edist_le_two T hcard
  have hdist_le : (Ideal.intersectionGraph (Π k, T k)).dist I J ≤ 2 := by
    rw [← Nat.cast_le (α := ℕ∞), (hpi.1 I J).coe_dist_eq_edist]; exact hpi.2 I J
  have hne0 : (Ideal.intersectionGraph (Π k, T k)).dist I J ≠ 0 :=
    fun h ↦ hIJ (hpi.1.dist_eq_zero_iff.mp h)
  have hne1 : (Ideal.intersectionGraph (Π k, T k)).dist I J ≠ 1 := by
    rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnadj
  have hdist : (Ideal.intersectionGraph (Π k, T k)).dist I J = 2 := by omega
  rw [← (hpi.1 I J).coe_dist_eq_edist, hdist]; rfl

/-- Distinct proper nonzero ideals in `Π k, T k` with identical support are mutually maximally
distant in `Ideal.intersectionGraph (Π k, T k)`. -/
theorem pi_mutuallyMaximallyDistant_of_sameSupport [∀ k, CommRing (T k)]
    [∀ k, IsLocalRing (T k)] [∀ k, IsPrincipalIdealRing (T k)]
    {I J : Ideal.nonTrivialIdeals (Π k, T k)} (hIJ : I ≠ J) (hsupp : piSameSupport I J) :
    (Ideal.intersectionGraph (Π k, T k)).MutuallyMaximallyDistant I J := by
  obtain ⟨k₀, hk₀⟩ := exists_piComp_ne_bot I
  have hedIJ : (Ideal.intersectionGraph (Π k, T k)).edist I J = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr
      ((pi_intersectionGraph_adj_iff I J).mpr ⟨hIJ, k₀, hk₀, mt (hsupp k₀).mpr hk₀⟩)
  refine ⟨hIJ, fun W hW ↦ ?_, fun W hW ↦ ?_⟩
  · by_cases hWJ : W = J
    · subst hWJ; simp [hedIJ]
    · obtain ⟨_, k, hIk, hWk⟩ := (pi_intersectionGraph_adj_iff I W).mp hW
      rw [hedIJ, SimpleGraph.edist_eq_one_iff_adj.mpr
        ((pi_intersectionGraph_adj_iff J W).mpr ⟨Ne.symm hWJ, k, mt (hsupp k).mpr hIk, hWk⟩)]
  · by_cases hWI : W = I
    · subst hWI; simp [hedIJ]
    · obtain ⟨_, k, hJk, hWk⟩ := (pi_intersectionGraph_adj_iff J W).mp hW
      rw [hedIJ, SimpleGraph.edist_eq_one_iff_adj.mpr
        ((pi_intersectionGraph_adj_iff I W).mpr ⟨Ne.symm hWI, k, mt (hsupp k).mp hJk, hWk⟩)]

private lemma pi_not_mutuallyMaximallyDistant_of_not_sameSupport_of_adj [∀ k, CommRing (T k)]
    [∀ k, IsLocalRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty))
    {I J : Ideal.nonTrivialIdeals (Π k, T k)} (hsupp : ¬ piSameSupport I J)
    (hadj : (Ideal.intersectionGraph (Π k, T k)).Adj I J) :
    ¬ (Ideal.intersectionGraph (Π k, T k)).MutuallyMaximallyDistant I J := by
  have haux : ∀ A B : Ideal.nonTrivialIdeals (Π k, T k),
      (Ideal.intersectionGraph (Π k, T k)).Adj A B →
      (∃ k, piComp A k ≠ ⊥ ∧ piComp B k = ⊥) →
      ¬ (Ideal.intersectionGraph (Π k, T k)).MutuallyMaximallyDistant A B := by
    intro A B hadjAB ⟨k₁, hAk₁, hBk₁⟩
    obtain ⟨k₀, hBk₀⟩ := exists_piComp_ne_bot B
    let K : Ideal.nonTrivialIdeals (Π k, T k) :=
      ⟨Ideal.pi (Ideal.idealComplement (piComp B)),
        Ideal.pi_idealComplement_mem_nonTrivialIdeals ⟨k₁, hBk₁⟩ ⟨k₀, hBk₀⟩⟩
    have hBK_bot : B.1 ⊓ K.1 = ⊥ := by
      conv_lhs => rw [← pi_piComp B]
      simp [K, Ideal.pi_inf, Ideal.inf_idealComplement, Ideal.pi_bot]
    have hKA : K ≠ A := by intro h; rw [h, inf_comm] at hBK_bot; exact hadjAB.2 hBK_bot
    have hAK_inf : A.1 ⊓ K.1 ≠ ⊥ := by
      conv_lhs => rw [← pi_piComp A]
      rw [Ideal.pi_inf_ne_bot_iff]; refine ⟨k₁, ?_⟩
      have hcomp : Ideal.idealComplement (piComp B) k₁ = ⊤ := by
        simp [hBk₁]
      change piComp A k₁ ⊓ Ideal.idealComplement (piComp B) k₁ ≠ ⊥
      rw [hcomp, inf_top_eq]; exact hAk₁
    have hKB : K ≠ B := by intro h; rw [h, inf_idem] at hBK_bot; exact B.2.1 hBK_bot
    exact SimpleGraph.not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two hadjAB
      ⟨hKA.symm, hAK_inf⟩
      (pi_edist_eq_two_of_ne_of_not_adj hcard hKB.symm (fun h ↦ h.2 hBK_bot))
  have hex : (∃ k, piComp I k ≠ ⊥ ∧ piComp J k = ⊥) ∨
      (∃ k, piComp J k ≠ ⊥ ∧ piComp I k = ⊥) := by
    by_contra hnot; push Not at hnot
    exact hsupp fun k ↦ ⟨fun hI ↦ by_contra fun hJ ↦ hnot.2 k hJ hI,
      fun hJ ↦ by_contra fun hI ↦ hnot.1 k hI hJ⟩
  rcases hex with h1 | h2
  · exact haux I J hadj h1
  · exact fun hmmd ↦ haux J I hadj.symm h2 hmmd.symm

/-- Full characterization of `MutuallyMaximallyDistant` in `Ideal.intersectionGraph (Π k, T k)`
under the standard diameter-2 hypotheses. -/
theorem pi_mutuallyMaximallyDistant_iff [∀ k, CommRing (T k)] [∀ k, IsLocalRing (T k)]
    [∀ k, IsPrincipalIdealRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty))
    (I J : Ideal.nonTrivialIdeals (Π k, T k)) :
    (Ideal.intersectionGraph (Π k, T k)).MutuallyMaximallyDistant I J ↔
      I ≠ J ∧ (piSameSupport I J ∨ ¬ (Ideal.intersectionGraph (Π k, T k)).Adj I J) := by
  refine ⟨fun hmmd ↦ ⟨hmmd.ne, ?_⟩, fun ⟨hIJ, h⟩ ↦ ?_⟩
  · by_cases hsupp : piSameSupport I J
    · exact Or.inl hsupp
    · exact Or.inr fun hadj ↦
        pi_not_mutuallyMaximallyDistant_of_not_sameSupport_of_adj hcard hsupp hadj hmmd
  · rcases h with hsupp | hnadj
    · exact pi_mutuallyMaximallyDistant_of_sameSupport hIJ hsupp
    · exact SimpleGraph.MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two
        (pi_edist_eq_two_of_ne_of_not_adj hcard hIJ hnadj)
        (SimpleGraph.ediam_le_of_edist_le
          (Ideal.intersectionGraph_pi_connected_and_edist_le_two T hcard).2)

/-- No zero-free ideal `I` in `Π k, T k` is mutually maximally distant from an ideal `J` with at
least one zero component. -/
theorem pi_not_mutuallyMaximallyDistant_of_zero_of_pos [∀ k, CommRing (T k)]
    [∀ k, IsLocalRing (T k)] [∀ k, IsPrincipalIdealRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty))
    {I J : Ideal.nonTrivialIdeals (Π k, T k)} (hI : piZeroCount I = 0)
    (hJ : 0 < piZeroCount J) :
    ¬ (Ideal.intersectionGraph (Π k, T k)).MutuallyMaximallyDistant I J := by
  rw [piZeroCount_eq_zero_iff] at hI
  obtain ⟨k₁, hk₁⟩ := (piZeroCount_pos_iff J).mp hJ
  have hnupp : ¬ piSameSupport I J := fun hs ↦ hI k₁ ((hs k₁).mpr hk₁)
  have hne : I ≠ J := fun heq ↦ hnupp (heq ▸ fun _ ↦ Iff.rfl)
  obtain ⟨k₀, hk₀⟩ := exists_piComp_ne_bot J
  have hadj : (Ideal.intersectionGraph (Π k, T k)).Adj I J :=
    (pi_intersectionGraph_adj_iff I J).mpr ⟨hne, k₀, hI k₀, hk₀⟩
  intro hmmd
  rcases ((pi_mutuallyMaximallyDistant_iff hcard I J).mp hmmd).2 with hs | hn
  · exact hnupp hs
  · exact hn hadj

/-- Every proper nonzero ideal `I` in `Π k, T k` with `0 < piZeroCount I` is a strong resolving
vertex of `Ideal.intersectionGraph (Π k, T k)`. -/
theorem pi_mem_strongResolvingVertex_of_pos [∀ k, CommRing (T k)]
    [∀ k, IsLocalRing (T k)] [∀ k, IsPrincipalIdealRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty))
    {I : Ideal.nonTrivialIdeals (Π k, T k)} (hpos : 0 < piZeroCount I) :
    I ∈ (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertex := by
  rw [SimpleGraph.mem_strongResolvingVertex]
  obtain ⟨k₁, hk₁⟩ := (piZeroCount_pos_iff I).mp hpos
  obtain ⟨k₀, hk₀⟩ := exists_piComp_ne_bot I
  let K : Ideal.nonTrivialIdeals (Π k, T k) :=
    ⟨Ideal.pi (Ideal.idealComplement (piComp I)),
      Ideal.pi_idealComplement_mem_nonTrivialIdeals ⟨k₁, hk₁⟩ ⟨k₀, hk₀⟩⟩
  have hIK_bot : I.1 ⊓ K.1 = ⊥ := by
    conv_lhs => rw [← pi_piComp I]
    simp [K, Ideal.pi_inf, Ideal.inf_idealComplement, Ideal.pi_bot]
  have hIK_ne : I ≠ K := by intro h; rw [← h, inf_idem] at hIK_bot; exact I.2.1 hIK_bot
  exact ⟨K, (pi_mutuallyMaximallyDistant_iff hcard I K).mpr ⟨hIK_ne, Or.inr fun h ↦ h.2 hIK_bot⟩⟩

/-- Induced subgraph of `(Ideal.intersectionGraph (Π k, T k)).strongResolvingVertexGraph` on
vertices having at least one zero component. -/
@[expose] noncomputable def piNonZeroCompSubgraph (T : ι → Type*) [∀ k, Semiring (T k)] :
    (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertexGraph.Subgraph :=
  (⊤ : (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertexGraph.Subgraph).induce
    {I : (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertex | 0 < piZeroCount I.1}

/-- Definitional unfolding of `piNonZeroCompSubgraph`. -/
theorem piNonZeroCompSubgraph_def (T : ι → Type*) [∀ k, Semiring (T k)] :
    piNonZeroCompSubgraph T =
      (⊤ : (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertexGraph.Subgraph).induce
        {I : (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertex | 0 < piZeroCount I.1} :=
  rfl

/-- Vertex set characterization for `piNonZeroCompSubgraph`. -/
@[simp, grind =]
theorem piNonZeroCompSubgraph_verts (T : ι → Type*) [∀ k, Semiring (T k)] :
    (piNonZeroCompSubgraph T).verts =
      {I : (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertex | 0 < piZeroCount I.1} :=
  rfl

/-- Adjacency characterization for `piNonZeroCompSubgraph`. -/
@[simp, grind =]
theorem piNonZeroCompSubgraph_adj (T : ι → Type*) [∀ k, Semiring (T k)]
    (u v : (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertex) :
    (piNonZeroCompSubgraph T).Adj u v ↔
      0 < piZeroCount u.1 ∧ 0 < piZeroCount v.1 ∧
        (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertexGraph.Adj u v := by
  simp [piNonZeroCompSubgraph_def]

/-- Adjacency characterization for `(piNonZeroCompSubgraph T).coe`. -/
theorem piNonZeroCompSubgraph_coe_adj [∀ k, Semiring (T k)]
    (u v : (piNonZeroCompSubgraph T).verts) :
    (piNonZeroCompSubgraph T).coe.Adj u v ↔
      (Ideal.intersectionGraph (Π k, T k)).strongResolvingVertexGraph.Adj u.1 v.1 := by
  have hu : 0 < piZeroCount u.1.1 := u.2
  have hv : 0 < piZeroCount v.1.1 := v.2
  change (piNonZeroCompSubgraph T).Adj u.1 v.1 ↔ _
  simp [hu, hv]

private noncomputable def piCoordIdeal [∀ k, Semiring (T k)] [∀ k, Nontrivial (T k)]
    (h2 : 2 ≤ Fintype.card ι) (k : ι) : Ideal.nonTrivialIdeals (Π x, T x) := by
  classical
  refine ⟨Ideal.pi fun x ↦ if x = k then ⊤ else ⊥, ?_, ?_⟩
  · rw [ne_eq, Ideal.pi_eq_bot_iff]
    intro h
    have hk := congrFun h k
    simp at hk
  · rw [ne_eq, Ideal.pi_eq_top_iff]
    intro h
    obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) k
    have hk := congrFun h k'
    simp [hk'] at hk

private lemma piComp_piCoordIdeal [∀ k, Semiring (T k)] [∀ k, Nontrivial (T k)]
    (h2 : 2 ≤ Fintype.card ι) (k x : ι) :
    piComp (piCoordIdeal (T := T) h2 k) x = by classical exact if x = k then ⊤ else ⊥ := by
  classical
  change Ideal.piOrderIso (Ideal.pi fun y ↦ if y = k then (⊤ : Ideal (T y)) else ⊥) x = _
  rw [← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]

private lemma piZeroCount_piCoordIdeal_pos [∀ k, Semiring (T k)] [∀ k, Nontrivial (T k)]
    (h2 : 2 ≤ Fintype.card ι) (k : ι) :
    0 < piZeroCount (piCoordIdeal (T := T) h2 k) := by
  rw [piZeroCount_pos_iff]
  obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) k
  exact ⟨k', by classical simp [piComp_piCoordIdeal h2 k k', hk']⟩

private lemma pi_adj_coordIdeal_of_comp_eq_bot [∀ k, CommRing (T k)] [∀ k, IsLocalRing (T k)]
    [∀ k, IsPrincipalIdealRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty))
    (h2 : 2 ≤ Fintype.card ι) {I : Ideal.nonTrivialIdeals (Π k, T k)} {k : ι}
    (hk : piComp I k = ⊥) :
    (Ideal.intersectionGraph (Π x, T x)).MutuallyMaximallyDistant I
      (piCoordIdeal (T := T) h2 k) := by
  classical
  have hne : I ≠ piCoordIdeal (T := T) h2 k := by
    intro heq
    have hck := congrArg (fun X ↦ piComp X k) heq
    simp [hk, piComp_piCoordIdeal] at hck
  have hnadj : ¬ (Ideal.intersectionGraph (Π x, T x)).Adj I (piCoordIdeal (T := T) h2 k) := by
    rw [pi_intersectionGraph_adj_iff]
    rintro ⟨_, x, hIx, hcx⟩
    rw [piComp_piCoordIdeal] at hcx
    split_ifs at hcx with hxk
    · subst hxk; exact hIx hk
    · exact hcx rfl
  exact (pi_mutuallyMaximallyDistant_iff hcard I (piCoordIdeal (T := T) h2 k)).mpr
    ⟨hne, Or.inr hnadj⟩

/-- Connectedness of `(piNonZeroCompSubgraph T).coe` for any finite product of local Artinian
PIRs under the standard diameter-2 hypotheses. -/
theorem piNonZeroCompSubgraph_connected (T : ι → Type*) [∀ k, CommRing (T k)]
    [∀ k, IsLocalRing (T k)] [∀ k, IsPrincipalIdealRing (T k)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty)) :
    (piNonZeroCompSubgraph T).coe.Connected := by
  have h2 : 2 ≤ Fintype.card ι := hcard.elim (fun h ↦ by omega) And.left
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let coordVert : ι → (piNonZeroCompSubgraph T).verts := fun k ↦
    ⟨⟨piCoordIdeal (T := T) h2 k,
      pi_mem_strongResolvingVertex_of_pos hcard (piZeroCount_piCoordIdeal_pos h2 k)⟩,
      piZeroCount_piCoordIdeal_pos h2 k⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨coordVert k₀, fun u ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := (piZeroCount_pos_iff u.1.1).mp u.2
  have hadj1 : (piNonZeroCompSubgraph T).coe.Adj u (coordVert k₁) := by
    rw [piNonZeroCompSubgraph_coe_adj, SimpleGraph.strongResolvingVertexGraph_adj]
    exact pi_adj_coordIdeal_of_comp_eq_bot hcard h2 hk₁
  by_cases hk01 : k₀ = k₁
  · subst hk01; exact hadj1.symm.reachable
  · have hk0_bot : piComp (piCoordIdeal (T := T) h2 k₀) k₁ = ⊥ := by
      classical
      simp [piComp_piCoordIdeal, Ne.symm hk01]
    have hadj01 : (piNonZeroCompSubgraph T).coe.Adj (coordVert k₀) (coordVert k₁) := by
      rw [piNonZeroCompSubgraph_coe_adj, SimpleGraph.strongResolvingVertexGraph_adj]
      exact pi_adj_coordIdeal_of_comp_eq_bot hcard h2 hk0_bot
    exact hadj01.reachable.trans hadj1.symm.reachable

private noncomputable def piIdealOfSupport [∀ k, Semiring (T k)] [∀ k, Nontrivial (T k)]
    (s : Finset ι) (hne : s.Nonempty) (hnu : s ≠ Finset.univ) :
    Ideal.nonTrivialIdeals (Π k, T k) := by
  classical
  refine ⟨Ideal.pi fun k ↦ if k ∈ s then ⊤ else ⊥, ?_, ?_⟩
  · rw [ne_eq, Ideal.pi_eq_bot_iff]
    intro h
    obtain ⟨k, hk⟩ := hne
    have hck := congrFun h k
    simp [hk] at hck
  · rw [ne_eq, Ideal.pi_eq_top_iff]
    intro h
    obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
      by_contra hnot
      push Not at hnot
      exact hnu (Finset.eq_univ_of_forall hnot)
    have hck := congrFun h k
    simp [hk] at hck

private lemma piComp_piIdealOfSupport [∀ k, Semiring (T k)] [∀ k, Nontrivial (T k)]
    (s : Finset ι) (hne : s.Nonempty) (hnu : s ≠ Finset.univ) (k : ι) :
    (k ∈ s → piComp (piIdealOfSupport (T := T) s hne hnu) k = ⊤) ∧
      (k ∉ s → piComp (piIdealOfSupport (T := T) s hne hnu) k = ⊥) := by
  classical
  change (k ∈ s →
      Ideal.piOrderIso (Ideal.pi fun x ↦ if x ∈ s then (⊤ : Ideal (T x)) else ⊥) k = ⊤) ∧
    (k ∉ s →
      Ideal.piOrderIso (Ideal.pi fun x ↦ if x ∈ s then (⊤ : Ideal (T x)) else ⊥) k = ⊥)
  rw [← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
  split_ifs with hk
  · exact ⟨fun _ ↦ rfl, fun h ↦ (h hk).elim⟩
  · exact ⟨fun h ↦ (hk h).elim, fun _ ↦ rfl⟩

private noncomputable def piSupp [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) : Finset ι := by
  classical
  exact Finset.univ.filter fun k ↦ piComp I k ≠ ⊥

private lemma mem_piSupp_iff [∀ k, Semiring (T k)]
    (I : Ideal.nonTrivialIdeals (Π k, T k)) (k : ι) : k ∈ piSupp I ↔ piComp I k ≠ ⊥ := by
  classical
  simp [piSupp]

/-- Independence number `2 ^ (Fintype.card ι - 1) - 1` of `(piNonZeroCompSubgraph T).coe`. -/
theorem piNonZeroCompSubgraph_indepNum (T : ι → Type*) [∀ k, CommRing (T k)]
    [∀ k, IsLocalRing (T k)] [∀ k, IsPrincipalIdealRing (T k)] [∀ k, Finite (Ideal (T k))]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ k, (Ideal.nonTrivialIdeals (T k)).Nonempty)) :
    (piNonZeroCompSubgraph T).coe.indepNum = 2 ^ (Fintype.card ι - 1) - 1 := by
  classical
  have : Finite (Ideal (Π k, T k)) := Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
  have : Finite (piNonZeroCompSubgraph T).verts := Subtype.finite
  have h2 : 2 ≤ Fintype.card ι := hcard.elim (fun h ↦ by omega) And.left
  have hsupp_ne_univ : ∀ u : (piNonZeroCompSubgraph T).verts, piSupp u.1.1 ≠ Finset.univ := by
    intro u hu
    obtain ⟨k, hk⟩ := (piZeroCount_pos_iff u.1.1).mp u.2
    exact (mem_piSupp_iff u.1.1 k).mp (hu.symm ▸ Finset.mem_univ k) hk
  have hsupp_eq_iff : ∀ I J : Ideal.nonTrivialIdeals (Π k, T k),
      piSupp I = piSupp J ↔ piSameSupport I J := fun I J ↦ by
    simp only [Finset.ext_iff, mem_piSupp_iff, not_iff_not, piSameSupport]
  have hinter_iff : ∀ I J : Ideal.nonTrivialIdeals (Π k, T k),
      (piSupp I ∩ piSupp J).Nonempty ↔ ∃ k, piComp I k ≠ ⊥ ∧ piComp J k ≠ ⊥ := fun I J ↦ by
    simp only [Finset.Nonempty, Finset.mem_inter, mem_piSupp_iff]
  apply le_antisymm
  · obtain ⟨S, hS_ind, hS_card⟩ := (piNonZeroCompSubgraph T).coe.exists_isNIndepSet_indepNum
    have hinj : Set.InjOn (fun u : (piNonZeroCompSubgraph T).verts ↦ piSupp u.1.1)
        (S : Set _) := by
      intro u hu v hv heq
      by_contra huv
      have hnadj : ¬ (piNonZeroCompSubgraph T).coe.Adj u v := hS_ind hu hv huv
      rw [piNonZeroCompSubgraph_coe_adj, SimpleGraph.strongResolvingVertexGraph_adj,
        pi_mutuallyMaximallyDistant_iff hcard] at hnadj
      exact hnadj ⟨fun h ↦ huv (Subtype.ext (Subtype.ext h)),
        Or.inl ((hsupp_eq_iff u.1.1 v.1.1).mp heq)⟩
    let ℱ : Finset (Finset ι) := S.image fun u ↦ piSupp u.1.1
    have hℱ_proper : ∀ s ∈ ℱ, s ≠ Finset.univ := by
      rintro s hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
      exact hsupp_ne_univ u
    have hℱ_inter : (ℱ : Set (Finset ι)).Pairwise fun s t ↦ (s ∩ t).Nonempty := by
      intro s hs t ht hst
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      have huv : u ≠ v := by rintro rfl; exact hst rfl
      have hnadj : ¬ (piNonZeroCompSubgraph T).coe.Adj u v := hS_ind hu hv huv
      rw [piNonZeroCompSubgraph_coe_adj, SimpleGraph.strongResolvingVertexGraph_adj,
        pi_mutuallyMaximallyDistant_iff hcard, not_and, not_or, not_not] at hnadj
      have hadj : (Ideal.intersectionGraph (Π k, T k)).Adj u.1.1 v.1.1 :=
        (hnadj (fun h ↦ huv (Subtype.ext (Subtype.ext h)))).2
      exact (hinter_iff u.1.1 v.1.1).mpr ((pi_intersectionGraph_adj_iff u.1.1 v.1.1).mp hadj).2
    rw [← hS_card, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint (by omega) ℱ hℱ_proper hℱ_inter
  · obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let dom : Finset (Finset ι) :=
      (Finset.univ : Finset (Finset ι)).filter fun s ↦ k₀ ∈ s ∧ s ≠ Finset.univ
    let mkV : {s : Finset ι // s ∈ dom} → (piNonZeroCompSubgraph T).verts := fun s ↦
      have hs := (Finset.mem_filter.mp s.2).2
      let I := piIdealOfSupport (T := T) s.1 ⟨k₀, hs.1⟩ hs.2
      have hpos : 0 < piZeroCount I := by
        rw [piZeroCount_pos_iff]
        obtain ⟨k₁, hk₁⟩ : ∃ k, k ∉ s.1 := by
          by_contra hnot
          push Not at hnot
          exact hs.2 (Finset.eq_univ_of_forall hnot)
        exact ⟨k₁, (piComp_piIdealOfSupport s.1 ⟨k₀, hs.1⟩ hs.2 k₁).2 hk₁⟩
      ⟨⟨I, pi_mem_strongResolvingVertex_of_pos hcard hpos⟩, hpos⟩
    have hsupp_mkV : ∀ s : {s : Finset ι // s ∈ dom}, piSupp (mkV s).1.1 = s.1 := fun s ↦ by
      have hs := (Finset.mem_filter.mp s.2).2
      ext k
      rw [mem_piSupp_iff]
      dsimp only [mkV]
      by_cases hk : k ∈ s.1
      · rw [(piComp_piIdealOfSupport s.1 ⟨k₀, hs.1⟩ hs.2 k).1 hk]
        simp [hk]
      · rw [(piComp_piIdealOfSupport s.1 ⟨k₀, hs.1⟩ hs.2 k).2 hk]
        simp [hk]
    have hinj : Function.Injective mkV := fun s t heq ↦
      Subtype.ext (by rw [← hsupp_mkV s, ← hsupp_mkV t, heq])
    let S₀ : Finset (piNonZeroCompSubgraph T).verts := dom.attach.image mkV
    have hS₀_ind : (piNonZeroCompSubgraph T).coe.IsIndepSet (S₀ : Set _) := by
      intro u hu v hv huv
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      have hnupp : ¬ piSameSupport (mkV s).1.1 (mkV t).1.1 := by
        rw [← hsupp_eq_iff, hsupp_mkV s, hsupp_mkV t]
        exact fun h ↦ huv (congrArg mkV (Subtype.ext h))
      have hk₀_inter : k₀ ∈ piSupp (mkV s).1.1 ∩ piSupp (mkV t).1.1 := by
        rw [hsupp_mkV s, hsupp_mkV t]
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp s.2).2.1, (Finset.mem_filter.mp t.2).2.1⟩
      have hadj : (Ideal.intersectionGraph (Π k, T k)).Adj (mkV s).1.1 (mkV t).1.1 :=
        (pi_intersectionGraph_adj_iff _ _).mpr
          ⟨fun h ↦ huv (Subtype.ext (Subtype.ext h)), (hinter_iff _ _).mp ⟨k₀, hk₀_inter⟩⟩
      rw [piNonZeroCompSubgraph_coe_adj, SimpleGraph.strongResolvingVertexGraph_adj,
        pi_mutuallyMaximallyDistant_iff hcard, not_and, not_or, not_not]
      exact fun _ ↦ ⟨hnupp, hadj⟩
    calc
      2 ^ (Fintype.card ι - 1) - 1 = dom.card := (Finset.card_filter_mem_ne_univ k₀).symm
      _ = dom.attach.card := Finset.card_attach.symm
      _ = S₀.card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (piNonZeroCompSubgraph T).coe.indepNum := hS₀_ind.card_le_indepNum

end GeneralLocalPIRProduct

end Papers.arxiv_2309_13284
