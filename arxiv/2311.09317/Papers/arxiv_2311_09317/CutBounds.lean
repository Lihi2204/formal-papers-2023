module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.Model
public import Papers.arxiv_2311_09317.CutInequalities
public import Papers.arxiv_2311_09317.UniformIntegrability

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Community Cut Probabilities, Non-Isolation Formulas, Tree Inclusion, and Truncation Bridges

Exact and upper-bound probability formulas for individual random communities on `Fin n` (proved
under standard Lean axioms):

1. **`Measure.pi` coordinate factorization**: `measure_pi_real_univ_pi` and
   `measure_pi_real_prod_compl`.
2. **Cut-absence probabilities and `Daumilo-lema` bridges**: exact hypergeometric evaluation
   `fixedCommunityLaw_real_hasNoCutEdges`, integrated form `randomCommunityLaw_real_hasNoCutEdges`,
   linear `communityAlpha` bounds `randomCommunityLaw_real_hasNoCutEdges_le_one_sub_alpha_general`
   and `randomCommunityLaw_real_hasNoCutEdges_le_one_sub_alpha`, and degree-probability bound
   `randomCommunityLaw_real_hasNoCutEdges_le_degreeProb`.
3. **One- and two-vertex non-isolation**: `notIsolatedAt`, `allIsolated_initFinset_compl_eq`,
   `fixedCommunityLaw_real_notIsolatedAt`, `randomCommunityLaw_real_notIsolatedAt`,
   `randomCommunityLaw_real_notIsolatedAt_of_supp`, `fixedCommunityLaw_real_notIsolatedAt_pair`,
   `randomCommunityLaw_real_notIsolatedAt_pair_le`, and
   `randomCommunityLaw_real_notIsolatedAt_pair_le_of_supp`.
4. **Tree-edge inclusion bounds**: `fixedCommunityLaw_real_fromEdgeSet_le`,
   `randomCommunityLaw_real_fromEdgeSet_le_of_acyclic`, and
   `randomCommunityLaw_real_fromEdgeSet_le_of_isAcyclic`.
5. **Truncation bridges**: `fixedCommunityLaw_min_left`, `randomCommunityLaw_truncMeasure`,
   `iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure`, `communityAvgMeasure_const`,
   `communityAlpha_truncMeasure`, `communityKappa_truncMeasure`, and
   `communityLambdaStar_truncMeasure`.

## Source correspondence

Corresponds to the single-community cut-probability evaluations, equations `(\ref{X19+})`,
`(\ref{2023-10-24+21})`, and `(\ref{Stirling})`, and the truncation reduction between Theorem 1
and Theorem 2 in `arXiv:2311.09317`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Nat ProbabilityTheory Topology unitInterval

/-! ### 1. `Measure.pi` factorization -/

section MeasurePiFactorization

/-- Real product-measure formula for `Set.univ.pi S` under `Measure.pi` on `Fin m`. -/
theorem measure_pi_real_univ_pi {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]
    (S : ∀ i, Set (α i)) :
    (Measure.pi ν).real (Set.univ.pi S) = ∏ i : Fin m, (ν i).real (S i) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma eq_rec_set_eq {m r : ℕ} {α : Fin m → Type*} {t : Fin r → Fin m}
    (ht : Function.Injective t) (A : ∀ j : Fin r, Set (α (t j)))
    {j₁ j₂ : Fin r} (h : t j₁ = t j₂) : (h ▸ A j₁) = A j₂ := by
  obtain rfl : j₁ = j₂ := ht h
  rfl

/-- Factorization of `(Measure.pi ν).real` over a prescribed injective subset of coordinates `t`
and its complement. -/
theorem measure_pi_real_prod_compl {m r : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]
    {t : Fin r → Fin m} (ht : Function.Injective t)
    (A : ∀ j : Fin r, Set (α (t j))) (B : ∀ i : Fin m, Set (α i)) :
    (Measure.pi ν).real {x | (∀ j : Fin r, x (t j) ∈ A j) ∧
        (∀ i : Fin m, (∀ j, t j ≠ i) → x i ∈ B i)} =
      (∏ j : Fin r, (ν (t j)).real (A j)) *
        ∏ i ∈ Finset.univ.filter (fun i ↦ ∀ j, t j ≠ i), (ν i).real (B i) := by
  classical
  let S : ∀ i : Fin m, Set (α i) :=
    fun i ↦ if h : ∃ j : Fin r, t j = i then h.choose_spec ▸ A h.choose else B i
  have hS_t (j : Fin r) : S (t j) = A j := by
    have hex : ∃ j' : Fin r, t j' = t j := ⟨j, rfl⟩
    simp only [S, hex, ↓reduceDIte]
    exact eq_rec_set_eq ht A hex.choose_spec
  have hS_c (i : Fin m) (hi : ∀ j, t j ≠ i) : S i = B i := by
    have hnot : ¬ ∃ j : Fin r, t j = i := fun ⟨j, hj⟩ ↦ hi j hj
    simp only [S, hnot, ↓reduceDIte]
  have hset : {x : ∀ i : Fin m, α i | (∀ j : Fin r, x (t j) ∈ A j) ∧
      (∀ i : Fin m, (∀ j, t j ≠ i) → x i ∈ B i)} = Set.univ.pi S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨hA, hB⟩ i
      by_cases hi : ∃ j : Fin r, t j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hS_t j]
        exact hA j
      · have hi' : ∀ j, t j ≠ i := fun j hj ↦ hi ⟨j, hj⟩
        rw [hS_c i hi']
        exact hB i hi'
    · intro hx
      exact ⟨fun j ↦ (hS_t j) ▸ hx (t j), fun i hi ↦ (hS_c i hi) ▸ hx i⟩
  rw [hset, measure_pi_real_univ_pi ν S,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ ∃ j : Fin r, t j = i)]
  congr 1
  · symm
    refine Finset.prod_bij (fun j _ ↦ t j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩)
      (fun _ _ _ _ h ↦ ht h)
      (fun i hi ↦ by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨j, Finset.mem_univ j, hj⟩)
      (fun j _ ↦ by rw [hS_t j])
  · have hfilt : Finset.univ.filter (fun i : Fin m ↦ ¬ ∃ j : Fin r, t j = i) =
        Finset.univ.filter (fun i : Fin m ↦ ∀ j : Fin r, t j ≠ i) := by
      ext i
      simp
    rw [hfilt]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hS_c i (Finset.mem_filter.mp hi).2]

end MeasurePiFactorization

/-! ### 2. Exact cut probabilities and `Daumilo-lema` bridges -/

section CutProbabilities

private def cutCrossingGraph {n : ℕ} (U V : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (u ∈ U ∩ V ∧ v ∈ V \ U) ∨ (v ∈ U ∩ V ∧ u ∈ V \ U)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hu1).1⟩

private lemma hasNoCutEdges_fixedCommunityEdgeGraph_iff {n : ℕ} (U V : Finset (Fin n))
    (H : SimpleGraph (Fin n)) :
    hasNoCutEdges U (fixedCommunityEdgeGraph V H) ↔ Disjoint (cutCrossingGraph U V) H := by
  rw [hasNoCutEdges_def, SimpleGraph.disjoint_left]
  constructor
  · intro h u v hcut hadj
    rcases hcut with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact h u (Finset.mem_inter.mp hu).1 v (Finset.mem_sdiff.mp hv).2
        ((fixedCommunityEdgeGraph_adj V H u v).mpr
          ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_sdiff.mp hv).1, hadj⟩)
    · exact h v (Finset.mem_inter.mp hv).1 u (Finset.mem_sdiff.mp hu).2
        ((fixedCommunityEdgeGraph_adj V H v u).mpr
          ⟨(Finset.mem_inter.mp hv).2, (Finset.mem_sdiff.mp hu).1, hadj.symm⟩)
  · intro h u hu v hv hadj
    obtain ⟨huV, hvV, hH⟩ := (fixedCommunityEdgeGraph_adj V H u v).mp hadj
    exact h u v (Or.inl ⟨Finset.mem_inter.mpr ⟨hu, huV⟩, Finset.mem_sdiff.mpr ⟨hvV, hv⟩⟩) hH

private lemma ncard_edgeSet_cutCrossingGraph {n : ℕ} (U V : Finset (Fin n)) :
    (cutCrossingGraph U V).edgeSet.ncard = (U ∩ V).card * (V.card - (U ∩ V).card) := by
  classical
  let E : Finset (Sym2 (Fin n)) :=
    ((U ∩ V) ×ˢ (V \ U)).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))
  have hE : (cutCrossingGraph U V).edgeSet = (E : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, cutCrossingGraph, Finset.mem_coe, E, Finset.mem_image,
      Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff, Prod.exists, Sym2.eq_iff]
    constructor
    · rintro (⟨⟨haU, haV⟩, ⟨hbV, hbU⟩⟩ | ⟨⟨hbU, hbV⟩, ⟨haV, haU⟩⟩)
      · exact ⟨a, b, ⟨⟨haU, haV⟩, ⟨hbV, hbU⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, ⟨⟨hbU, hbV⟩, ⟨haV, haU⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, ⟨⟨hxU, hxV⟩, ⟨hyV, hyU⟩⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨hxU, hxV⟩, ⟨hyV, hyU⟩⟩
      · exact Or.inr ⟨⟨hxU, hxV⟩, ⟨hyV, hyU⟩⟩
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2)) ↑((U ∩ V) ×ˢ (V \ U)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
      Finset.mem_sdiff] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1.1 h₂.2.2
  have hsdiff : (V \ U).card = V.card - (U ∩ V).card := by
    have hsub : U ∩ V ⊆ V := Finset.inter_subset_right
    have hsum : (U ∩ V).card + (V \ U).card = V.card := by
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff V U
    omega
  rw [hE, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product, hsdiff]

private lemma card_powersetCard_inter_eq {n k x j : ℕ} (hk : k ≤ n) (hj : j ≤ x) :
    ((Finset.univ : Finset (Fin n)).powersetCard x |>.filter
      (fun V ↦ (initFinset n k ∩ V).card = j)).card =
      k.choose j * (n - k).choose (x - j) := by
  classical
  let U := initFinset n k
  have hUcard : U.card = k := by simp [U, card_initFinset, hk]
  have hUcCard : Uᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hUcard]
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard x |>.filter
        (fun V ↦ (U ∩ V).card = j)).card =
      (U.powersetCard j ×ˢ Uᶜ.powersetCard (x - j)).card := by
    refine Finset.card_bij (fun V _ ↦ (U ∩ V, V \ U)) ?_ ?_ ?_
    · intro V hV
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hV
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hV.2⟩,
        Finset.mem_powersetCard.mpr ⟨fun a ha ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2,
          ?_⟩⟩
      have hVcard : V.card = x := hV.1.2
      have hsum : (U ∩ V).card + (V \ U).card = V.card := by
        rw [Finset.inter_comm]
        exact Finset.card_inter_add_card_sdiff V U
      dsimp only
      omega
    · intro V₁ _ V₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h1 h2
      ext a
      have ha1 := Finset.ext_iff.mp h1 a
      have ha2 := Finset.ext_iff.mp h2 a
      simp only [Finset.mem_inter, Finset.mem_sdiff] at ha1 ha2
      by_cases haU : a ∈ U <;> simp_all
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      obtain ⟨⟨hAU, hAc⟩, ⟨hBUc, hBc⟩⟩ := hAB
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB ↦
        Finset.mem_compl.mp (hBUc haB) (hAU haA)
      refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]
        omega
      · have hinter : U ∩ (A ∪ B) = A := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨haU, ha⟩ ↦ ha.elim id fun haB ↦ absurd haU (Finset.mem_compl.mp (hBUc haB)),
            fun haA ↦ ⟨hAU haA, Or.inl haA⟩⟩
        rw [hinter, hAc]
      · have hinter : U ∩ (A ∪ B) = A := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨haU, ha⟩ ↦ ha.elim id fun haB ↦ absurd haU (Finset.mem_compl.mp (hBUc haB)),
            fun haA ↦ ⟨hAU haA, Or.inl haA⟩⟩
        have hsdiff : (A ∪ B) \ U = B := by
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨ha, haU⟩ ↦ ha.elim (fun haA ↦ absurd (hAU haA) haU) id,
            fun haB ↦ ⟨Or.inr haB, Finset.mem_compl.mp (hBUc haB)⟩⟩
        exact Prod.ext hinter hsdiff
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hUcard, hUcCard]

/-- Exact hypergeometric formula for the cut-absence probability under `fixedCommunityLaw n x q`.
-/
theorem fixedCommunityLaw_real_hasNoCutEdges {n k : ℕ} (hk : k ≤ n) (x : ℕ) (q : unitInterval) :
    (fixedCommunityLaw n x q).real {G | hasNoCutEdges (initFinset n k) G} =
      cutProbFormula n k (min x n) (q : ℝ) := by
  rw [fixedCommunityLaw_real_apply, cutProbFormula_def]
  have hterm : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
      (SimpleGraph.binomialRandomMeasure (Fin n) q).real
          {H | fixedCommunityEdgeGraph V H ∈ {G | hasNoCutEdges (initFinset n k) G}} =
        (1 - (q : ℝ)) ^ ((initFinset n k ∩ V).card * (min x n - (initFinset n k ∩ V).card)) :=
    fun V hV ↦ by
      have hcard : V.card = min x n := (Finset.mem_powersetCard.mp hV).2
      have hset : {H : SimpleGraph (Fin n) |
            fixedCommunityEdgeGraph V H ∈ {G | hasNoCutEdges (initFinset n k) G}} =
          {H : SimpleGraph (Fin n) | Disjoint (cutCrossingGraph (initFinset n k) V) H} := by
        ext H
        exact hasNoCutEdges_fixedCommunityEdgeGraph_iff (initFinset n k) V H
      rw [hset, SimpleGraph.binomialRandomMeasure_real_disjoint q (Set.toFinite _),
        ncard_edgeSet_cutCrossingGraph, hcard]
  rw [Finset.sum_congr rfl hterm]
  let g : Finset (Fin n) → ℕ := fun V ↦ (initFinset n k ∩ V).card
  have hmaps : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
      g V ∈ Finset.range (min x n + 1) := fun V hV ↦ by
    have hle : (initFinset n k ∩ V).card ≤ V.card := Finset.card_le_card Finset.inter_subset_right
    rw [Finset.mem_range, ← (Finset.mem_powersetCard.mp hV).2]
    dsimp only [g]
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun V ↦ (1 - (q : ℝ)) ^ (g V * (min x n - g V)))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ min x n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hinner : ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n) with g V = j,
        (1 - (q : ℝ)) ^ (g V * (min x n - g V)) =
      ((k.choose j * (n - k).choose (min x n - j) : ℕ) : ℝ) *
        (1 - (q : ℝ)) ^ (j * (min x n - j)) := by
    have hcongr : ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n) with g V = j,
          (1 - (q : ℝ)) ^ (g V * (min x n - g V)) =
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n) with g V = j,
          (1 - (q : ℝ)) ^ (j * (min x n - j)) :=
      Finset.sum_congr rfl fun V hV ↦ by rw [(Finset.mem_filter.mp hV).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_powersetCard_inter_eq hk hj_le]
  rw [hinner, ← mul_assoc, inv_mul_eq_div]

/-- Exact integral formula for the cut-absence probability under `randomCommunityLaw n μ`. -/
theorem randomCommunityLaw_real_hasNoCutEdges {n k : ℕ} (hk : k ≤ n)
    (μ : Measure (ℕ × unitInterval)) :
    (randomCommunityLaw n μ).real {G | hasNoCutEdges (initFinset n k) G} =
      ∫ p, cutProbFormula n k (min p.1 n) (p.2 : ℝ) ∂μ := by
  rw [randomCommunityLaw_real_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    fixedCommunityLaw_real_hasNoCutEdges hk p.1 p.2)

private lemma continuous_cutProbFormula_trunc (n k : ℕ) :
    Continuous (fun p : ℕ × unitInterval ↦ cutProbFormula n k (min p.1 n) (p.2 : ℝ)) := by
  refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
  change Continuous (fun q : unitInterval ↦ cutProbFormula n k (min x n) (q : ℝ))
  simp_rw [cutProbFormula_def]
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
  fun_prop

private lemma continuous_alphaIntegrand :
    Continuous (fun p : ℕ × unitInterval ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0) :=
  continuous_prod_of_discrete_left.mpr fun x ↦ by
    by_cases hx : 2 ≤ x
    · simp only [hx, ↓reduceIte]; exact continuous_subtype_val
    · simp only [hx, ↓reduceIte]; exact continuous_const

/-- Unconditional `communityAlpha` upper bound on the cut-absence probability for `2 ≤ n` and
`2 * k ≤ n`. -/
theorem randomCommunityLaw_real_hasNoCutEdges_le_one_sub_alpha_general {n k : ℕ}
    (hn : 2 ≤ n) (hk2 : 2 * k ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] :
    (randomCommunityLaw n μ).real {G | hasNoCutEdges (initFinset n k) G} ≤
      1 - ((k : ℝ) / n) * communityAlpha μ := by
  have hk : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rw [randomCommunityLaw_real_hasNoCutEdges hk μ]
  have hintL : Integrable (fun p : ℕ × unitInterval ↦
      cutProbFormula n k (min p.1 n) (p.2 : ℝ)) μ :=
    Integrable.of_bound (continuous_cutProbFormula_trunc n k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (cutProbFormula_nonneg _ _ _ p.2.2.2)]
        exact cutProbFormula_le_one hk (min_le_right p.1 n) p.2.2.1 p.2.2.2)
  have hint_a : Integrable (fun p : ℕ × unitInterval ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0) μ :=
    Integrable.of_bound continuous_alphaIntegrand.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        by_cases hx : 2 ≤ p.1
        · simp only [hx, ↓reduceIte, Real.norm_of_nonneg p.2.2.1]; exact p.2.2.2
        · simp [hx])
  have hintR : Integrable (fun p : ℕ × unitInterval ↦
      1 - ((k : ℝ) / n) * (if 2 ≤ p.1 then (p.2 : ℝ) else 0)) μ :=
    (integrable_const (1 : ℝ)).sub (hint_a.const_mul ((k : ℝ) / n))
  have hmono : ∫ p, cutProbFormula n k (min p.1 n) (p.2 : ℝ) ∂μ ≤
      ∫ p, (1 - ((k : ℝ) / n) * (if 2 ≤ p.1 then (p.2 : ℝ) else 0)) ∂μ := by
    refine integral_mono hintL hintR fun p ↦ ?_
    by_cases hp2 : 2 ≤ p.1
    · simp only [hp2, ↓reduceIte]
      exact cutProbFormula_le_one_sub_mul_div hk2 (le_min hp2 hn) (min_le_right p.1 n)
        p.2.2.1 p.2.2.2
    · simp only [hp2, ↓reduceIte, mul_zero, sub_zero]
      have hp_lt : p.1 < 2 := Nat.lt_of_not_le hp2
      rw [min_eq_left (by omega : p.1 ≤ n)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with h0 | h1
      · rw [Nat.lt_one_iff.mp h0, cutProbFormula_zero]
      · rw [h1, cutProbFormula_one hn1 hk]
  rw [integral_sub (integrable_const _) (hint_a.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, ← communityAlpha_def] at hmono
  exact hmono

/-- Linear `communityAlpha` upper bound on the cut-absence probability for `1 ≤ k`, `2 * k ≤ n`,
and measures supported on `{p | p.1 ≤ n}`. -/
theorem randomCommunityLaw_real_hasNoCutEdges_le_one_sub_alpha {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ]
    (hsupp : μ {p | n < p.1} = 0) :
    (randomCommunityLaw n μ).real {G | hasNoCutEdges (initFinset n k) G} ≤
      1 - ((k : ℝ) / n) * communityAlpha μ := by
  have _ := hsupp
  exact randomCommunityLaw_real_hasNoCutEdges_le_one_sub_alpha_general (by omega) hk2 μ

/-- Degree-probability upper bound on the cut-absence probability for `1 ≤ k`, `2 * k ≤ n`,
and measures supported on `{p | p.1 ≤ n}` with integrable `sizeDegWeight`. -/
theorem randomCommunityLaw_real_hasNoCutEdges_le_degreeProb {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ]
    (hsupp : μ {p | n < p.1} = 0) (hint : Integrable sizeDegWeight μ) :
    (randomCommunityLaw n μ).real {G | hasNoCutEdges (initFinset n k) G} ≤
      1 - ((k : ℝ) / n) * communityKappa μ + ((k : ℝ) / ((n : ℝ) - k)) ^ 2 +
        ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂μ := by
  have hk : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rw [randomCommunityLaw_real_hasNoCutEdges hk μ]
  have hintL : Integrable (fun p : ℕ × unitInterval ↦
      cutProbFormula n k (min p.1 n) (p.2 : ℝ)) μ :=
    Integrable.of_bound (continuous_cutProbFormula_trunc n k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (cutProbFormula_nonneg _ _ _ p.2.2.2)]
        exact cutProbFormula_le_one hk (min_le_right p.1 n) p.2.2.1 p.2.2.2)
  have hcont_deg : Continuous (fun p : ℕ × unitInterval ↦ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) := by
    simpa only [← communityDegreeProb_def] using continuous_communityDegreeProb
  have hcont_rem : Continuous (fun p : ℕ × unitInterval ↦
      cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) :=
    (continuous_of_discreteTopology.comp continuous_fst).mul hcont_deg
  have hint_rem : Integrable (fun p : ℕ × unitInterval ↦
      cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) μ := by
    refine (hint.const_mul ((k : ℝ) / n)).mono' hcont_rem.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hh0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
      simpa only [← communityDegreeProb_def] using
        communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
    rw [Real.norm_of_nonneg (mul_nonneg (cutRemainderR2_nonneg n k p.1) hh0)]
    have hbd := mul_le_mul_of_nonneg_right (cutRemainderR2_le_linear n k p.1) hh0
    simpa only [sizeDegWeight_def, mul_assoc] using hbd
  let C : ℝ := 1 + ((k : ℝ) / ((n : ℝ) - k)) ^ 2
  have hintR : Integrable (fun p : ℕ × unitInterval ↦
      (C - ((k : ℝ) / n) * sizeDegWeight p) +
        cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) μ :=
    ((integrable_const C).sub (hint.const_mul ((k : ℝ) / n))).add hint_rem
  have hae : ∀ᵐ p ∂μ, p.1 ≤ n := by
    rw [ae_iff]
    simpa only [not_le] using hsupp
  have hmono : ∫ p, cutProbFormula n k (min p.1 n) (p.2 : ℝ) ∂μ ≤
      ∫ p, ((C - ((k : ℝ) / n) * sizeDegWeight p) +
        cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) ∂μ := by
    refine integral_mono_ae hintL hintR ?_
    filter_upwards [hae] with p hp
    rw [min_eq_left hp]
    by_cases hp2 : 2 ≤ p.1
    · have hcut := cutProbFormula_le_one_sub_mul_degreeProb hk1 hk2 hp2 hp p.2.2.1 p.2.2.2
      rw [← cutRemainderR2_def] at hcut
      have hh0 : 0 ≤ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) := by
        simpa only [← communityDegreeProb_def] using
          communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2
      have hh1 : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) ≤ 1 := by
        simpa only [← communityDegreeProb_def] using communityDegreeProb_le_one p.1 p.2.2.2
      have hr1 : ((k : ℝ) / ((n : ℝ) - k)) ^ 2 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ≤
          ((k : ℝ) / ((n : ℝ) - k)) ^ 2 :=
        (mul_le_mul_of_nonneg_left hh1 (sq_nonneg _)).trans_eq (mul_one _)
      have hsw : ((k : ℝ) / n * (p.1 : ℝ)) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) =
          ((k : ℝ) / n) * sizeDegWeight p := by
        rw [sizeDegWeight_def]; ring
      dsimp only [C]
      linarith
    · have hp_lt : p.1 < 2 := Nat.lt_of_not_le hp2
      have hpow0 : 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1) = 0 := by
        have hsub0 : p.1 - 1 = 0 := by omega
        rw [hsub0, pow_zero, sub_self]
      have hsw0 : sizeDegWeight p = 0 := by
        rw [sizeDegWeight_def, hpow0, mul_zero]
      have hcut1 : cutProbFormula n k p.1 (p.2 : ℝ) = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with h0 | h1
        · rw [Nat.lt_one_iff.mp h0, cutProbFormula_zero]
        · rw [h1, cutProbFormula_one hn1 hk]
      rw [hcut1, hpow0, hsw0, mul_zero, mul_zero, sub_zero, add_zero]
      dsimp only [C]
      linarith [sq_nonneg ((k : ℝ) / ((n : ℝ) - k))]
  have hint1 : Integrable (fun p : ℕ × unitInterval ↦ C - ((k : ℝ) / n) * sizeDegWeight p) μ :=
    (integrable_const C).sub (hint.const_mul ((k : ℝ) / n))
  have hkappa : ∫ p, sizeDegWeight p ∂μ = communityKappa μ := by
    simp_rw [communityKappa_def, sizeDegWeight_def, communityDegreeProb_def]
  have hrhs1 : ∫ p, (C - ((k : ℝ) / n) * sizeDegWeight p) ∂μ =
      C - ((k : ℝ) / n) * communityKappa μ := by
    change ∫ p, ((fun _ ↦ C) p - (fun p ↦ ((k : ℝ) / n) * sizeDegWeight p) p) ∂μ = _
    rw [integral_sub (integrable_const C) (hint.const_mul ((k : ℝ) / n)), integral_const,
      probReal_univ, one_smul, integral_const_mul, hkappa]
  rw [integral_add hint1 hint_rem, hrhs1] at hmono
  dsimp only [C] at hmono
  linarith

end CutProbabilities

/-! ### 3. One-vertex and two-vertex non-isolation -/

section NonIsolation

/-- Event that vertex `v` is not isolated in `G` (has at least one neighbor). -/
def notIsolatedAt {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) : Prop := ∃ w, G.Adj v w

/-- Definitional unfolding of `Papers.arxiv_2311_09317.notIsolatedAt`. -/
theorem notIsolatedAt_def {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) :
    notIsolatedAt v G ↔ ∃ w, G.Adj v w := by rfl

/-- The complement of `allIsolated (initFinset n r)` is the finite union of `notIsolatedAt v` over
`v ∈ initFinset n r`. -/
theorem allIsolated_initFinset_compl_eq (n r : ℕ) :
    {G : SimpleGraph (Fin n) | allIsolated (initFinset n r) G}ᶜ =
      ⋃ v ∈ initFinset n r, {G : SimpleGraph (Fin n) | notIsolatedAt v G} := by
  ext G
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, allIsolated_def, Set.mem_iUnion,
    exists_prop, notIsolatedAt_def]
  push Not
  rfl

private def starGraph {n : ℕ} (v : Fin n) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := (a = v ∧ b ∈ S ∧ b ≠ v) ∨ (b = v ∧ a ∈ S ∧ a ≠ v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩ <;> exact hne rfl⟩

private lemma ncard_edgeSet_starGraph {n : ℕ} (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) :
    (starGraph v S).edgeSet.ncard = S.card := by
  classical
  let E : Finset (Sym2 (Fin n)) := S.image (fun w ↦ s(v, w))
  have hE : (starGraph v S).edgeSet = (E : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, starGraph, Finset.mem_coe, E, Finset.mem_image,
      Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, hbS, _⟩ | ⟨rfl, haS, _⟩)
      · exact ⟨b, hbS, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, haS, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, hwS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, hwS, fun h ↦ hv (h ▸ hwS)⟩
      · exact Or.inr ⟨rfl, hwS, fun h ↦ hv (h ▸ hwS)⟩
  have hinj : Set.InjOn (fun w : Fin n ↦ s(v, w)) (S : Set (Fin n)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd (h ▸ hw₂ : v ∈ S) hv
  rw [hE, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

private lemma choose_sub_mul_descFactorial {n m r : ℕ} (hrm : r ≤ m) (_hmn : m ≤ n) :
    (n - r).choose (m - r) * n.descFactorial r = m.descFactorial r * n.choose m := by
  have hfac_m : (m - r)! * m.descFactorial r = m ! := by
    simpa only [Nat.descFactorial_self] using
      Nat.descFactorial_mul_descFactorial (k := r) (m := m) (n := m) hrm
  have hmul : ((n - r).choose (m - r) * n.descFactorial r) * (m - r)! =
      (m.descFactorial r * n.choose m) * (m - r)! := by
    calc ((n - r).choose (m - r) * n.descFactorial r) * (m - r)!
        = ((m - r)! * (n - r).choose (m - r)) * n.descFactorial r := by ring
      _ = (n - r).descFactorial (m - r) * n.descFactorial r := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
      _ = n.descFactorial m := Nat.descFactorial_mul_descFactorial hrm
      _ = m ! * n.choose m := Nat.descFactorial_eq_factorial_mul_choose n m
      _ = ((m - r)! * m.descFactorial r) * n.choose m := by rw [hfac_m]
      _ = (m.descFactorial r * n.choose m) * (m - r)! := by ring
  exact Nat.mul_right_cancel (Nat.factorial_pos (m - r)) hmul

private lemma card_filter_mem_powersetCard {n r : ℕ} (hr : 1 ≤ r) (v : Fin n) :
    ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (fun V ↦ v ∈ V)).card =
      (n - 1).choose (r - 1) := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (fun V ↦ v ∈ V)).card =
      ((Finset.univ.erase v).powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun V _ ↦ V.erase v) ?_ ?_ ?_
    · intro V hV
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hV
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ V), ?_⟩
      rw [Finset.card_erase_of_mem hV.2, hV.1.2]
    · intro V₁ hV₁ V₂ hV₂ hEq
      have hv₁ : v ∈ V₁ := (Finset.mem_filter.mp hV₁).2
      have hv₂ : v ∈ V₂ := (Finset.mem_filter.mp hV₂).2
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, hEq]
    · intro W hW
      rw [Finset.mem_powersetCard, Finset.subset_iff] at hW
      have hvW : v ∉ W := fun hv ↦ (Finset.mem_erase.mp (hW.1 hv)).1 rfl
      refine ⟨insert v W, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v W⟩, Finset.erase_insert hvW⟩
      rw [Finset.card_insert_of_notMem hvW, hW.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

private lemma card_filter_mem_pair_powersetCard {n r : ℕ} (hr : 2 ≤ r)
    {u v : Fin n} (huv : u ≠ v) :
    ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (fun V ↦ u ∈ V ∧ v ∈ V)).card =
      (n - 2).choose (r - 2) := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter
        (fun V ↦ u ∈ V ∧ v ∈ V)).card =
      (((Finset.univ.erase u).erase v).powersetCard (r - 2)).card := by
    refine Finset.card_bij (fun V _ ↦ (V.erase u).erase v) ?_ ?_ ?_
    · intro V hV
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hV
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u (Finset.subset_univ V)), ?_⟩
      have hvVu : v ∈ V.erase u := Finset.mem_erase.mpr ⟨huv.symm, hV.2.2⟩
      rw [Finset.card_erase_of_mem hvVu, Finset.card_erase_of_mem hV.2.1, hV.1.2, Nat.sub_sub]
    · intro V₁ hV₁ V₂ hV₂ hEq
      have hu₁ : u ∈ V₁ := (Finset.mem_filter.mp hV₁).2.1
      have hv₁ : v ∈ V₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, (Finset.mem_filter.mp hV₁).2.2⟩
      have hu₂ : u ∈ V₂ := (Finset.mem_filter.mp hV₂).2.1
      have hv₂ : v ∈ V₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, (Finset.mem_filter.mp hV₂).2.2⟩
      have hstep : V₁.erase u = V₂.erase u := by
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, hEq]
      rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, hstep]
    · intro W hW
      rw [Finset.mem_powersetCard, Finset.subset_iff] at hW
      have hvW : v ∉ W := fun hv ↦ (Finset.mem_erase.mp (hW.1 hv)).1 rfl
      have huW : u ∉ W := fun hu ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hW.1 hu)).2).1 rfl
      have hu_ins : u ∉ insert v W := by simp [huv, huW]
      refine ⟨insert u (insert v W), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self u _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self v W)⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvW, hW.2]
        omega
      · rw [Finset.erase_insert hu_ins, Finset.erase_insert hvW]
  have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv_mem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- Exact probability that vertex `v` is not isolated under `fixedCommunityLaw n x q`. -/
theorem fixedCommunityLaw_real_notIsolatedAt {n : ℕ} (hn : 1 ≤ n) (x : ℕ) (q : unitInterval)
    (v : Fin n) :
    (fixedCommunityLaw n x q).real {G | notIsolatedAt v G} =
      (min x n : ℝ) / n * communityDegreeProb (min x n) (q : ℝ) := by
  classical
  rw [fixedCommunityLaw_real_apply]
  by_cases hx0 : min x n = 0
  · have hsum0 : ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
          {H | fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt v G}} = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ ?_
      have hV0 : V = ∅ := Finset.card_eq_zero.mp (by rw [(Finset.mem_powersetCard.mp hV).2, hx0])
      subst hV0
      have hemp : {H : SimpleGraph (Fin n) |
          fixedCommunityEdgeGraph ∅ H ∈ {G | notIsolatedAt v G}} = ∅ := by
        ext H
        simp [notIsolatedAt_def]
      rw [hemp, measureReal_empty]
    rw [hsum0, mul_zero, ← Nat.cast_min, hx0, Nat.cast_zero, zero_div, zero_mul]
  · have hr1 : 1 ≤ min x n := Nat.pos_of_ne_zero hx0
    have hrn : min x n ≤ n := min_le_right x n
    have hterm : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
            {H | fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt v G}} =
          if v ∈ V then communityDegreeProb (min x n) (q : ℝ) else 0 := fun V hV ↦ by
      by_cases hv : v ∈ V
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
        have hVcard : V.card = min x n := (Finset.mem_powersetCard.mp hV).2
        have hv_erase : v ∉ V.erase v := Finset.notMem_erase v V
        have hcompl : {H : SimpleGraph (Fin n) |
              fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt v G}} =
            ({H : SimpleGraph (Fin n) | Disjoint (starGraph v (V.erase v)) H})ᶜ := by
          ext H
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, notIsolatedAt_def,
            fixedCommunityEdgeGraph_adj, SimpleGraph.disjoint_left, starGraph]
          constructor
          · rintro ⟨w, _, hwV, hH⟩ hdisj
            exact hdisj v w (Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨hH.ne.symm, hwV⟩, hH.ne.symm⟩) hH
          · intro hnot
            by_contra hnone
            push Not at hnone
            refine hnot fun a b hab hH ↦ ?_
            rcases hab with ⟨rfl, hb, _⟩ | ⟨rfl, ha, _⟩
            · exact hnone b hv (Finset.mem_erase.mp hb).2 hH
            · exact hnone a hv (Finset.mem_erase.mp ha).2 hH.symm
        rw [hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
          SimpleGraph.binomialRandomMeasure_real_disjoint q (Set.toFinite _),
          ncard_edgeSet_starGraph v (V.erase v) hv_erase, Finset.card_erase_of_mem hv, hVcard,
          communityDegreeProb_def]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
        have hemp : {H : SimpleGraph (Fin n) |
            fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt v G}} = ∅ := by
          ext H
          simp [notIsolatedAt_def, hv]
        rw [hemp, measureReal_empty]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_mem_powersetCard hr1 v, ← mul_assoc, inv_mul_eq_div]
    congr 1
    have hnat : (n - 1).choose (min x n - 1) * n = min x n * n.choose (min x n) := by
      simpa only [Nat.descFactorial_one] using choose_sub_mul_descFactorial hr1 hrn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hch_ne : (n.choose (min x n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
    rw [div_eq_div_iff hch_ne hn_ne]
    exact_mod_cast hnat

/-- Exact formula for `(randomCommunityLaw n μ).real {G | notIsolatedAt v G}` in terms of the
truncated parameter `communityTruncKappa n μ`. -/
theorem randomCommunityLaw_real_notIsolatedAt {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (ℕ × unitInterval)) (v : Fin n) :
    (randomCommunityLaw n μ).real {G | notIsolatedAt v G} = communityTruncKappa n μ / n := by
  rw [randomCommunityLaw_real_apply]
  have hrew : (fun p : ℕ × unitInterval ↦
        (fixedCommunityLaw n p.1 p.2).real {G | notIsolatedAt v G}) =
      fun p : ℕ × unitInterval ↦
        (min p.1 n : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ) / n := by
    funext p
    rw [fixedCommunityLaw_real_notIsolatedAt hn p.1 p.2 v, div_mul_eq_mul_div]
  rw [hrew, integral_div, communityTruncKappa_def]

/-- Exact formula for `(randomCommunityLaw n μ).real {G | notIsolatedAt v G}` when `μ` is
supported on `{p | p.1 ≤ n}`. -/
theorem randomCommunityLaw_real_notIsolatedAt_of_supp {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (ℕ × unitInterval)) (hsupp : μ {p | n < p.1} = 0) (v : Fin n) :
    (randomCommunityLaw n μ).real {G | notIsolatedAt v G} = communityKappa μ / n := by
  rw [randomCommunityLaw_real_notIsolatedAt hn μ v, communityTruncKappa_def, communityKappa_def]
  have hae : ∀ᵐ p ∂μ, p.1 ≤ n := by
    rw [ae_iff]
    simpa only [not_le] using hsupp
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [← Nat.cast_min, min_eq_left hp]

private lemma disjoint_sup_left_graph {n : ℕ} (G₁ G₂ H : SimpleGraph (Fin n)) :
    Disjoint (G₁ ⊔ G₂) H ↔ Disjoint G₁ H ∧ Disjoint G₂ H := by
  simp only [SimpleGraph.disjoint_left, SimpleGraph.sup_adj]
  aesop

/-- Exact probability that two distinct vertices `u ≠ v` are both non-isolated under
`fixedCommunityLaw n x q`. -/
theorem fixedCommunityLaw_real_notIsolatedAt_pair {n : ℕ} (hn : 2 ≤ n) (x : ℕ) (q : unitInterval)
    {u v : Fin n} (huv : u ≠ v) :
    (fixedCommunityLaw n x q).real {G | notIsolatedAt u G ∧ notIsolatedAt v G} =
      ((min x n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProbPair (min x n) (q : ℝ) := by
  classical
  rw [fixedCommunityLaw_real_apply]
  by_cases hx2 : min x n < 2
  · have hsum0 : ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
          {H | fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt u G ∧ notIsolatedAt v G}} = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ ?_
      have hcard : V.card < 2 := (Finset.mem_powersetCard.mp hV).2 ▸ hx2
      have hemp : {H : SimpleGraph (Fin n) |
          fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt u G ∧ notIsolatedAt v G}} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, notIsolatedAt_def, fixedCommunityEdgeGraph_adj,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨w, hu, hw, hadj⟩, _⟩
        have hne : u ≠ w := hadj.ne
        have hle2 : 2 ≤ V.card := by
          have hsub : ({u, w} : Finset (Fin n)) ⊆ V :=
            Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw⟩
          calc 2 = ({u, w} : Finset (Fin n)).card := (Finset.card_pair hne).symm
            _ ≤ V.card := Finset.card_le_card hsub
        omega
      rw [hemp, measureReal_empty]
    rw [hsum0, mul_zero, Nat.descFactorial_of_lt hx2, Nat.cast_zero, zero_div, zero_mul]
  · have hr2 : 2 ≤ min x n := Nat.le_of_not_lt hx2
    have hrn : min x n ≤ n := min_le_right x n
    let Euv : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(u, v)}
    have hEuv_adj (H : SimpleGraph (Fin n)) : Euv ≤ H ↔ H.Adj u v := by
      simp only [Euv, SimpleGraph.fromEdgeSet_le, Set.subset_def, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ h s(u, v) ⟨rfl, by simpa using huv⟩, fun h e ⟨he, _⟩ ↦ he ▸ h⟩
    have hEuv_disj (H : SimpleGraph (Fin n)) : Disjoint Euv H ↔ ¬ H.Adj u v := by
      rw [SimpleGraph.fromEdgeSet_disjoint, Set.disjoint_singleton_left, SimpleGraph.mem_edgeSet]
    have hEuv_edge : Euv.edgeSet = ({s(u, v)} : Set (Sym2 (Fin n))) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ (by simpa using huv)⟩⟩
    have hEuv_ncard : Euv.edgeSet.ncard = 1 := by
      rw [hEuv_edge, Set.ncard_singleton]
    have hterm : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
            {H | fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt u G ∧ notIsolatedAt v G}} =
          if u ∈ V ∧ v ∈ V then communityDegreeProbPair (min x n) (q : ℝ) else 0 := fun V hV ↦ by
      by_cases huvV : u ∈ V ∧ v ∈ V
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h huvV).elim)]
        have hVcard : V.card = min x n := (Finset.mem_powersetCard.mp hV).2
        let W : Finset (Fin n) := (V.erase u).erase v
        have huW : u ∉ W := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hvW : v ∉ W := fun h ↦ (Finset.mem_erase.mp h).1 rfl
        have hWcard : W.card = min x n - 2 := by
          have hvVu : v ∈ V.erase u := Finset.mem_erase.mpr ⟨huv.symm, huvV.2⟩
          rw [show W = (V.erase u).erase v from rfl, Finset.card_erase_of_mem hvVu,
            Finset.card_erase_of_mem huvV.1, hVcard, Nat.sub_sub]
        let Su : SimpleGraph (Fin n) := starGraph u W
        let Sv : SimpleGraph (Fin n) := starGraph v W
        let A : Set (SimpleGraph (Fin n)) :=
          {H | fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt u G ∧ notIsolatedAt v G}}
        let Ain : Set (SimpleGraph (Fin n)) := {H | Euv ≤ H}
        let B0 : Set (SimpleGraph (Fin n)) := {H | Disjoint Euv H}
        let B1 : Set (SimpleGraph (Fin n)) := {H | Disjoint (Euv ⊔ Su) H}
        let B2 : Set (SimpleGraph (Fin n)) := {H | Disjoint (Euv ⊔ Sv) H}
        have hB1_sub : B1 ⊆ B0 := fun H hH ↦ (disjoint_sup_left_graph Euv Su H).mp hH |>.1
        have hB2_sub : B2 ⊆ B0 := fun H hH ↦ (disjoint_sup_left_graph Euv Sv H).mp hH |>.1
        have hA_eq : A = Ain ∪ (B0 \ (B1 ∪ B2)) := by
          ext H
          simp only [A, Ain, B0, B1, B2, Set.mem_ofPred_eq, notIsolatedAt_def,
            fixedCommunityEdgeGraph_adj, Set.mem_union, Set.mem_sdiff,
            hEuv_adj, hEuv_disj, disjoint_sup_left_graph, not_and, not_or]
          constructor
          · rintro ⟨⟨w₁, _, hw₁V, hHu⟩, ⟨w₂, _, hw₂V, hHv⟩⟩
            by_cases hAdj : H.Adj u v
            · exact Or.inl hAdj
            · refine Or.inr ⟨hAdj, fun _ hdisj1 ↦ ?_, fun _ hdisj2 ↦ ?_⟩
              · have hw₁W : w₁ ∈ W := Finset.mem_erase.mpr
                  ⟨fun h ↦ hAdj (h ▸ hHu), Finset.mem_erase.mpr ⟨hHu.ne.symm, hw₁V⟩⟩
                exact (SimpleGraph.disjoint_left.mp hdisj1) u w₁
                  (Or.inl ⟨rfl, hw₁W, fun h ↦ huW (h ▸ hw₁W)⟩) hHu
              · have hw₂W : w₂ ∈ W := Finset.mem_erase.mpr
                  ⟨hHv.ne.symm, Finset.mem_erase.mpr ⟨fun h ↦ hAdj (h ▸ hHv.symm), hw₂V⟩⟩
                exact (SimpleGraph.disjoint_left.mp hdisj2) v w₂
                  (Or.inl ⟨rfl, hw₂W, fun h ↦ hvW (h ▸ hw₂W)⟩) hHv
          · rintro (hAdj | ⟨hAdj, h1, h2⟩)
            · exact ⟨⟨v, huvV.1, huvV.2, hAdj⟩, ⟨u, huvV.2, huvV.1, hAdj.symm⟩⟩
            · have hn1 : ¬ Disjoint Su H := fun hd ↦ h1 hAdj hd
              have hn2 : ¬ Disjoint Sv H := fun hd ↦ h2 hAdj hd
              rw [SimpleGraph.disjoint_left] at hn1 hn2
              push Not at hn1 hn2
              obtain ⟨a₁, b₁, hSa₁, hHa₁⟩ := hn1
              obtain ⟨a₂, b₂, hSa₂, hHa₂⟩ := hn2
              have hW_sub : W ⊆ V :=
                (Finset.erase_subset v _).trans (Finset.erase_subset u V)
              refine ⟨?_, ?_⟩
              · rcases hSa₁ with ⟨rfl, hb₁, _⟩ | ⟨rfl, ha₁, _⟩
                · exact ⟨b₁, huvV.1, hW_sub hb₁, hHa₁⟩
                · exact ⟨a₁, huvV.1, hW_sub ha₁, hHa₁.symm⟩
              · rcases hSa₂ with ⟨rfl, hb₂, _⟩ | ⟨rfl, ha₂, _⟩
                · exact ⟨b₂, huvV.2, hW_sub hb₂, hHa₂⟩
                · exact ⟨a₂, huvV.2, hW_sub ha₂, hHa₂.symm⟩
        have hdisj_in_out : Disjoint Ain (B0 \ (B1 ∪ B2)) := Set.disjoint_left.mpr fun H h1 h2 ↦
          (hEuv_disj H).mp h2.1 ((hEuv_adj H).mp h1)
        set hm := SimpleGraph.binomialRandomMeasure (Fin n) q
        have hμ_A : hm.real A = hm.real Ain + hm.real (B0 \ (B1 ∪ B2)) := by
          rw [hA_eq, measureReal_union hdisj_in_out (Set.toFinite _).measurableSet]
        have hμ_diff : hm.real (B0 \ (B1 ∪ B2)) = hm.real B0 - hm.real (B1 ∪ B2) :=
          measureReal_sdiff (Set.union_subset hB1_sub hB2_sub) (Set.toFinite _).measurableSet
        have hμ_un : hm.real (B1 ∪ B2) + hm.real (B1 ∩ B2) = hm.real B1 + hm.real B2 := by
          have he := measure_union_add_inter (μ := hm) B1 (Set.toFinite B2).measurableSet
          have h1 := congrArg ENNReal.toReal he
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
          exact h1
        have hB12 : B1 ∩ B2 = {H | Disjoint (Euv ⊔ Su ⊔ Sv) H} := by
          ext H
          simp only [B1, B2, Set.mem_inter_iff, Set.mem_ofPred_eq, disjoint_sup_left_graph]
          tauto
        have hdisj_E_Su : Disjoint Euv.edgeSet Su.edgeSet := by
          rw [Set.disjoint_left, hEuv_edge]
          intro e he hSu
          rw [Set.mem_singleton_iff] at he
          subst he
          simp only [SimpleGraph.mem_edgeSet, Su, starGraph] at hSu
          rcases hSu with ⟨_, hvW', _⟩ | ⟨hvu, _, _⟩
          · exact hvW hvW'
          · exact huv hvu.symm
        have hdisj_E_Sv : Disjoint Euv.edgeSet Sv.edgeSet := by
          rw [Set.disjoint_left, hEuv_edge]
          intro e he hSv
          rw [Set.mem_singleton_iff] at he
          subst he
          simp only [SimpleGraph.mem_edgeSet, Sv, starGraph] at hSv
          rcases hSv with ⟨huv', _, _⟩ | ⟨_, huW', _⟩
          · exact huv huv'
          · exact huW huW'
        have hdisj_Su_Sv : Disjoint Su.edgeSet Sv.edgeSet := by
          rw [Set.disjoint_left]
          intro e he1 he2
          induction e using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, Su, Sv, starGraph] at he1 he2
          rcases he1 with ⟨rfl, hbW, _⟩ | ⟨rfl, haW, _⟩ <;>
            rcases he2 with ⟨huv', _, _⟩ | ⟨hvu, _, _⟩
          · exact huv huv'
          · exact hvW (hvu ▸ hbW)
          · exact hvW (huv' ▸ haW)
          · exact huv hvu
        have hnc1 : (Euv ⊔ Su).edgeSet.ncard = 1 + (min x n - 2) := by
          rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisj_E_Su (Set.toFinite _)
            (Set.toFinite _), hEuv_ncard, ncard_edgeSet_starGraph u W huW, hWcard]
        have hnc2 : (Euv ⊔ Sv).edgeSet.ncard = 1 + (min x n - 2) := by
          rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisj_E_Sv (Set.toFinite _)
            (Set.toFinite _), hEuv_ncard, ncard_edgeSet_starGraph v W hvW, hWcard]
        have hnc12 : (Euv ⊔ Su ⊔ Sv).edgeSet.ncard = 1 + (min x n - 2) + (min x n - 2) := by
          have hdisj12 : Disjoint (Euv ⊔ Su).edgeSet Sv.edgeSet := by
            rw [SimpleGraph.edgeSet_sup]
            exact Disjoint.union_left hdisj_E_Sv hdisj_Su_Sv
          rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisj12 (Set.toFinite _)
            (Set.toFinite _), hnc1, ncard_edgeSet_starGraph v W hvW, hWcard]
        have hAin : hm.real Ain = (q : ℝ) := by
          simp only [hm, Ain]
          rw [SimpleGraph.binomialRandomMeasure_real_le q (Set.toFinite _), hEuv_ncard, pow_one]
        have hB0r : hm.real B0 = 1 - (q : ℝ) := by
          simp only [hm, B0]
          rw [SimpleGraph.binomialRandomMeasure_real_disjoint q (Set.toFinite _), hEuv_ncard,
            pow_one]
        have hB1r : hm.real B1 = (1 - (q : ℝ)) ^ (1 + (min x n - 2)) := by
          simp only [hm, B1]
          rw [SimpleGraph.binomialRandomMeasure_real_disjoint q (Set.toFinite _), hnc1]
        have hB2r : hm.real B2 = (1 - (q : ℝ)) ^ (1 + (min x n - 2)) := by
          simp only [hm, B2]
          rw [SimpleGraph.binomialRandomMeasure_real_disjoint q (Set.toFinite _), hnc2]
        have hB12r : hm.real (B1 ∩ B2) = (1 - (q : ℝ)) ^ (1 + (min x n - 2) + (min x n - 2)) := by
          rw [hB12]
          simp only [hm]
          rw [SimpleGraph.binomialRandomMeasure_real_disjoint q (Set.toFinite _), hnc12]
        change hm.real A = _
        rw [hμ_A, hμ_diff, show hm.real (B1 ∪ B2) = hm.real B1 + hm.real B2 - hm.real (B1 ∩ B2) by
            linarith,
          hAin, hB0r, hB1r, hB2r, hB12r, communityDegreeProbPair_def, pow_add, pow_one]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (huvV h).elim)]
        have hemp : {H : SimpleGraph (Fin n) |
            fixedCommunityEdgeGraph V H ∈ {G | notIsolatedAt u G ∧ notIsolatedAt v G}} = ∅ := by
          ext H
          simp only [Set.mem_ofPred_eq, notIsolatedAt_def, fixedCommunityEdgeGraph_adj,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, huV, _, _⟩, ⟨_, hvV, _, _⟩⟩
          exact huvV ⟨huV, hvV⟩
        rw [hemp, measureReal_empty]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_mem_pair_powersetCard hr2 huv, ← mul_assoc, inv_mul_eq_div]
    congr 1
    have hnat := choose_sub_mul_descFactorial hr2 hrn
    have hch_ne : (n.choose (min x n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
    have hdf_ne : (n.descFactorial 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
    rw [div_eq_div_iff hch_ne hdf_ne]
    exact_mod_cast hnat

/-- Upper bound for `(randomCommunityLaw n μ).real {G | notIsolatedAt u G ∧ notIsolatedAt v G}`
using `communityDegreeProb`. -/
theorem randomCommunityLaw_real_notIsolatedAt_pair_le {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] {u v : Fin n} (huv : u ≠ v) :
    (randomCommunityLaw n μ).real {G | notIsolatedAt u G ∧ notIsolatedAt v G} ≤
      ∫ p, ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by
  rw [randomCommunityLaw_real_apply]
  have hrew : (fun p : ℕ × unitInterval ↦
        (fixedCommunityLaw n p.1 p.2).real {G | notIsolatedAt u G ∧ notIsolatedAt v G}) =
      fun p : ℕ × unitInterval ↦
        ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
          communityDegreeProbPair (min p.1 n) (p.2 : ℝ) :=
    funext fun p ↦ fixedCommunityLaw_real_notIsolatedAt_pair hn p.1 p.2 huv
  rw [hrew]
  have hcont_pair : Continuous (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProbPair (min p.1 n) (p.2 : ℝ)) := by
    refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
    change Continuous (fun q : unitInterval ↦
      ((min x n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProbPair (min x n) (q : ℝ))
    simp_rw [communityDegreeProbPair_def]
    fun_prop
  have hcont_deg : Continuous (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProb (min p.1 n) (p.2 : ℝ)) := by
    refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
    change Continuous (fun q : unitInterval ↦
      ((min x n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProb (min x n) (q : ℝ))
    simp_rw [communityDegreeProb_def]
    fun_prop
  have hfac_bd : ∀ x : ℕ,
      ((min x n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) ≤ 1 := fun x ↦ by
    have hpos : (0 : ℝ) < (n.descFactorial 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hn
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.descFactorial_le 2 (min_le_right x n))
  have hintL : Integrable (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProbPair (min p.1 n) (p.2 : ℝ)) μ := by
    refine Integrable.of_bound hcont_pair.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 : |((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by
        linarith [show (0 : ℝ) ≤ ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) by
          positivity],
        hfac_bd p.1⟩
    have h2 : |communityDegreeProbPair (min p.1 n) (p.2 : ℝ)| ≤ 2 := by
      rw [communityDegreeProbPair_def, abs_le]
      have hpow0 : 0 ≤ (1 - (p.2 : ℝ)) ^ (min p.1 n - 2) := pow_nonneg (sub_nonneg.mpr p.2.2.2) _
      have hpow1 : (1 - (p.2 : ℝ)) ^ (min p.1 n - 2) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr p.2.2.2) (by linarith [p.2.2.1])
      have hsq0 : 0 ≤ (1 - (1 - (p.2 : ℝ)) ^ (min p.1 n - 2)) ^ 2 := sq_nonneg _
      have hsq1 : (1 - (1 - (p.2 : ℝ)) ^ (min p.1 n - 2)) ^ 2 ≤ 1 := by nlinarith
      constructor <;> nlinarith [p.2.2.1, p.2.2.2]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ)),
      abs_nonneg (communityDegreeProbPair (min p.1 n) (p.2 : ℝ))]
  have hintR : Integrable (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProb (min p.1 n) (p.2 : ℝ)) μ := by
    refine Integrable.of_bound hcont_deg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hnn : 0 ≤ ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProb (min p.1 n) (p.2 : ℝ) :=
      mul_nonneg (by positivity) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul (hfac_bd p.1) (communityDegreeProb_le_one _ p.2.2.2)
      (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) zero_le_one).trans_eq (mul_one _)
  refine integral_mono hintL hintR fun p ↦ ?_
  by_cases hp2 : 2 ≤ min p.1 n
  · exact mul_le_mul_of_nonneg_left
      (communityDegreeProbPair_le_communityDegreeProb hp2 p.2.2.1 p.2.2.2) (by positivity)
  · have hzero : (min p.1 n).descFactorial 2 = 0 := Nat.descFactorial_of_lt (Nat.lt_of_not_le hp2)
    rw [hzero]
    simp

/-- Support-restricted version of `randomCommunityLaw_real_notIsolatedAt_pair_le` removing `min`.
-/
theorem randomCommunityLaw_real_notIsolatedAt_pair_le_of_supp {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0)
    {u v : Fin n} (huv : u ≠ v) :
    (randomCommunityLaw n μ).real {G | notIsolatedAt u G ∧ notIsolatedAt v G} ≤
      ∫ p, (p.1.descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
        communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by
  refine (randomCommunityLaw_real_notIsolatedAt_pair_le hn μ huv).trans_eq ?_
  have hae : ∀ᵐ p ∂μ, p.1 ≤ n := by
    rw [ae_iff]
    simpa only [not_le] using hsupp
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [min_eq_left hp]

end NonIsolation

/-! ### 4. Tree-edge inclusion probabilities -/

section TreeEdgeInclusion

private lemma fromEdgeSet_le_fixedCommunityEdgeGraph_iff {n : ℕ} (V : Finset (Fin n))
    (H : SimpleGraph (Fin n)) {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ fixedCommunityEdgeGraph V H ↔
      incidentVerts E ⊆ V ∧ SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ H := by
  constructor
  · intro hle
    refine ⟨fun v hv ↦ ?_, hle.trans (fixedCommunityEdgeGraph_le V H)⟩
    rw [mem_incidentVerts] at hv
    obtain ⟨e, he, hve⟩ := hv
    induction e using Sym2.ind with | _ a b =>
    have hne : a ≠ b := by simpa using hE _ he
    have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj a b :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨he, hne⟩
    obtain ⟨haV, hbV, _⟩ := (fixedCommunityEdgeGraph_adj V H a b).mp (hle hadj)
    rcases Sym2.mem_iff.mp hve with rfl | rfl <;> assumption
  · rintro ⟨hsub, hleH⟩ a b hab
    obtain ⟨he, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hab
    have ha : a ∈ V := hsub (mem_incidentVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩)
    have hb : b ∈ V := hsub (mem_incidentVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_right a b⟩)
    exact (fixedCommunityEdgeGraph_adj V H a b).mpr ⟨ha, hb, hleH hab⟩

private lemma card_filter_subset_powersetCard {n r : ℕ} (S : Finset (Fin n)) (hr : S.card ≤ r) :
    ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (fun V ↦ S ⊆ V)).card =
      (n - S.card).choose (r - S.card) := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (fun V ↦ S ⊆ V)).card =
      (Sᶜ.powersetCard (r - S.card)).card := by
    refine Finset.card_bij (fun V _ ↦ V \ S) ?_ ?_ ?_
    · intro V hV
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hV
      refine Finset.mem_powersetCard.mpr
        ⟨fun a ha ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2, ?_⟩
      rw [Finset.card_sdiff_of_subset hV.2, hV.1.2]
    · intro V₁ hV₁ V₂ hV₂ hEq
      have h1 := (Finset.mem_filter.mp hV₁).2
      have h2 := (Finset.mem_filter.mp hV₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
    · intro W hW
      rw [Finset.mem_powersetCard, Finset.subset_iff] at hW
      have hdisj : Disjoint S W := Finset.disjoint_left.mpr fun a haS haW ↦
        Finset.mem_compl.mp (hW.1 haW) haS
      refine ⟨S ∪ W, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hW.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

/-- Exact probability that `fixedCommunityLaw n x q` contains a non-diagonal edge set `E`. -/
theorem fixedCommunityLaw_real_fromEdgeSet_le {n : ℕ} (x : ℕ) (q : unitInterval)
    {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (fixedCommunityLaw n x q).real {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G} =
      ((min x n).descFactorial (incidentVerts E).card : ℝ) /
          (n.descFactorial (incidentVerts E).card : ℝ) * (q : ℝ) ^ E.card := by
  classical
  rw [fixedCommunityLaw_real_apply]
  have hncard : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet.ncard = E.card := by
    have hdisj : Disjoint (E : Set (Sym2 (Fin n))) Sym2.diagSet := by
      rw [Set.disjoint_left]
      exact fun e he ↦ hE e he
    rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset]
  by_cases hle : (incidentVerts E).card ≤ min x n
  · have hrn : min x n ≤ n := min_le_right x n
    have hSn : (incidentVerts E).card ≤ n := hle.trans hrn
    have hterm : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
            {H | fixedCommunityEdgeGraph V H ∈
              {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G}} =
          if incidentVerts E ⊆ V then (q : ℝ) ^ E.card else 0 := fun V _ ↦ by
      have hset : {H : SimpleGraph (Fin n) |
            SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ fixedCommunityEdgeGraph V H} =
          if incidentVerts E ⊆ V then
            {H : SimpleGraph (Fin n) | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ H}
          else ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, fromEdgeSet_le_fixedCommunityEdgeGraph_iff V H hE]
        split_ifs with hsub
        · simp [hsub]
        · simp [hsub]
      change (SimpleGraph.binomialRandomMeasure (Fin n) q).real
          {H | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ fixedCommunityEdgeGraph V H} = _
      rw [hset]
      split_ifs with hsub
      · rw [SimpleGraph.binomialRandomMeasure_real_le q (Set.toFinite _), hncard]
      · rw [measureReal_empty]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_subset_powersetCard (incidentVerts E) hle, ← mul_assoc, inv_mul_eq_div]
    congr 1
    have hnat := choose_sub_mul_descFactorial hle hrn
    have hch_ne : (n.choose (min x n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
    have hdf_ne : (n.descFactorial (incidentVerts E).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hSn).ne'
    rw [div_eq_div_iff hch_ne hdf_ne]
    exact_mod_cast hnat
  · have hlt : min x n < (incidentVerts E).card := Nat.lt_of_not_le hle
    have hsum0 : ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
          {H | fixedCommunityEdgeGraph V H ∈
            {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G}} = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ ?_
      have hcardV : V.card = min x n := (Finset.mem_powersetCard.mp hV).2
      have hnsub : ¬ incidentVerts E ⊆ V := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      have hemp : {H : SimpleGraph (Fin n) |
          fixedCommunityEdgeGraph V H ∈
            {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G}} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, fromEdgeSet_le_fixedCommunityEdgeGraph_iff V H hE,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hsub _ ↦ hnsub hsub
      rw [hemp, measureReal_empty]
    rw [hsum0, mul_zero, Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_div, zero_mul]

/-- Tree-edge inclusion upper bound for `randomCommunityLaw n μ` when `μ` is supported on
`{p | p.1 ≤ n}` and `E` spans at least `E.card + 1` vertices. -/
theorem randomCommunityLaw_real_fromEdgeSet_le_of_acyclic {n : ℕ}
    (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0)
    {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hcard : E.card + 1 ≤ (incidentVerts E).card) (hn : E.card + 1 ≤ n) :
    (randomCommunityLaw n μ).real {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G} ≤
      ∫ p, ((p.1.descFactorial (E.card + 1) : ℝ) / (n.descFactorial (E.card + 1) : ℝ)) *
        (p.2 : ℝ) ^ E.card ∂μ := by
  rw [randomCommunityLaw_real_apply]
  have hrew : (fun p : ℕ × unitInterval ↦
        (fixedCommunityLaw n p.1 p.2).real
          {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G}) =
      fun p : ℕ × unitInterval ↦
        ((min p.1 n).descFactorial (incidentVerts E).card : ℝ) /
          (n.descFactorial (incidentVerts E).card : ℝ) * (p.2 : ℝ) ^ E.card :=
    funext fun p ↦ fixedCommunityLaw_real_fromEdgeSet_le p.1 p.2 hE
  rw [hrew]
  have hcontL : Continuous (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial (incidentVerts E).card : ℝ) /
        (n.descFactorial (incidentVerts E).card : ℝ) * (p.2 : ℝ) ^ E.card) :=
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦
      ((min x n).descFactorial (incidentVerts E).card : ℝ) /
        (n.descFactorial (incidentVerts E).card : ℝ))).comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).pow E.card)
  have hcontR : Continuous (fun p : ℕ × unitInterval ↦
      ((p.1.descFactorial (E.card + 1) : ℝ) / (n.descFactorial (E.card + 1) : ℝ)) *
        (p.2 : ℝ) ^ E.card) :=
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦
      ((x.descFactorial (E.card + 1) : ℝ) /
        (n.descFactorial (E.card + 1) : ℝ)))).comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).pow E.card)
  have hdiv_le_one : ∀ a b : ℕ, a ≤ b → ∀ k : ℕ,
      (a.descFactorial k : ℝ) / (b.descFactorial k : ℝ) ≤ 1 := fun a b hab k ↦ by
    by_cases hkb : k ≤ b
    · have hpos : (0 : ℝ) < (b.descFactorial k : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr hkb
      exact (div_le_one hpos).mpr (by exact_mod_cast Nat.descFactorial_le k hab)
    · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_le hkb), Nat.cast_zero, div_zero]
      exact zero_le_one
  have hintL : Integrable (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial (incidentVerts E).card : ℝ) /
        (n.descFactorial (incidentVerts E).card : ℝ) * (p.2 : ℝ) ^ E.card) μ := by
    refine Integrable.of_bound hcontL.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg p.2.2.1 _))]
    exact (mul_le_mul (hdiv_le_one (min p.1 n) n (min_le_right p.1 n) _)
      (pow_le_one₀ p.2.2.1 p.2.2.2) (pow_nonneg p.2.2.1 _) zero_le_one).trans_eq (mul_one _)
  have hae : ∀ᵐ p ∂μ, p.1 ≤ n := by
    rw [ae_iff]
    simpa only [not_le] using hsupp
  have hintR : Integrable (fun p : ℕ × unitInterval ↦
      ((p.1.descFactorial (E.card + 1) : ℝ) / (n.descFactorial (E.card + 1) : ℝ)) *
        (p.2 : ℝ) ^ E.card) μ := by
    refine Integrable.of_bound hcontR.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg p.2.2.1 _))]
    exact (mul_le_mul (hdiv_le_one p.1 n hp _) (pow_le_one₀ p.2.2.1 p.2.2.2)
      (pow_nonneg p.2.2.1 _) zero_le_one).trans_eq (mul_one _)
  refine integral_mono_ae hintL hintR ?_
  filter_upwards [hae] with p hp
  rw [min_eq_left hp]
  exact mul_le_mul_of_nonneg_right
    (descFactorial_div_descFactorial_antitone hp hcard hn) (pow_nonneg p.2.2.1 _)

/-- Tree-edge inclusion upper bound for a nonempty edge subset `E` of a finite acyclic graph `T`.
-/
theorem randomCommunityLaw_real_fromEdgeSet_le_of_isAcyclic {n : ℕ}
    (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    {E : Finset (Sym2 (Fin n))} (hET : E ⊆ T.edgeFinset) (hne : E.Nonempty)
    (hn : E.card + 1 ≤ n) :
    (randomCommunityLaw n μ).real {G | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G} ≤
      ∫ p, ((p.1.descFactorial (E.card + 1) : ℝ) / (n.descFactorial (E.card + 1) : ℝ)) *
        (p.2 : ℝ) ^ E.card ∂μ :=
  randomCommunityLaw_real_fromEdgeSet_le_of_acyclic μ hsupp
    (fun _ he ↦ T.not_isDiag_of_mem_edgeSet (T.mem_edgeFinset.mp (hET he)))
    (card_add_one_le_card_incidentVerts_of_isAcyclic hT hET hne) hn

end TreeEdgeInclusion

/-! ### 5. Truncation bridges -/

section TruncationBridges

/-- `fixedCommunityLaw n (min x n) q` coincides with `fixedCommunityLaw n x q`. -/
theorem fixedCommunityLaw_min_left (n x : ℕ) (q : unitInterval) :
    fixedCommunityLaw n (min x n) q = fixedCommunityLaw n x q := by
  rw [fixedCommunityLaw_def, fixedCommunityLaw_def, min_assoc, min_self]

/-- `randomCommunityLaw n` is invariant under truncating community sizes at `n`. -/
theorem randomCommunityLaw_truncMeasure (n : ℕ) (μ : Measure (ℕ × unitInterval)) :
    randomCommunityLaw n (truncMeasure n μ) = randomCommunityLaw n μ := by
  rw [randomCommunityLaw_def, randomCommunityLaw_def, truncMeasure_def]
  have htrunc : Measurable (fun p : ℕ × unitInterval ↦ (min p.1 n, p.2)) :=
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦ min x n)).comp continuous_fst).prodMk
      continuous_snd |>.measurable
  rw [Measure.bind_map htrunc.aemeasurable (measurable_fixedCommunityLaw n).aemeasurable]
  congr 1
  funext p
  exact fixedCommunityLaw_min_left n p.1 p.2

/-- The i.i.d. superposition graph law equals the general superposition graph law for the
truncated community distribution `truncMeasure n μ`. -/
theorem iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure (n m : ℕ)
    (μ : Measure (ℕ × unitInterval)) :
    iidSuperpositionGraphLaw n m μ = superpositionGraphLaw n m (fun _ ↦ truncMeasure n μ) := by
  rw [iidSuperpositionGraphLaw_def, superpositionGraphLaw_def, superpositionGraphLaw_def]
  simp_rw [randomCommunityLaw_truncMeasure]

/-- Averaging a constant sequence of `m ≠ 0` measures recovers the underlying measure. -/
theorem communityAvgMeasure_const {m : ℕ} (hm : m ≠ 0) (μ : Measure (ℕ × unitInterval)) :
    communityAvgMeasure (fun _ : Fin m ↦ μ) = μ := by
  rw [communityAvgMeasure_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞ m μ, smul_smul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m), one_smul]

/-- For `2 ≤ n`, `communityAlpha` is unchanged by truncation at `n`. -/
theorem communityAlpha_truncMeasure {n : ℕ} (hn : 2 ≤ n) (μ : Measure (ℕ × unitInterval)) :
    communityAlpha (truncMeasure n μ) = communityAlpha μ := by
  rw [communityAlpha_def, communityAlpha_def, truncMeasure_def]
  have htrunc : Measurable (fun p : ℕ × unitInterval ↦ (min p.1 n, p.2)) :=
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦ min x n)).comp continuous_fst).prodMk
      continuous_snd |>.measurable
  rw [integral_map htrunc.aemeasurable continuous_alphaIntegrand.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_def]
  by_cases hp : 2 ≤ p.1
  · have hmin : 2 ≤ min p.1 n := le_min hp hn
    simp [hp, hmin]
  · have hmin : ¬ 2 ≤ min p.1 n := fun h ↦ hp (h.trans (min_le_left p.1 n))
    simp [hp, hmin]

/-- `communityKappa` of `truncMeasure n μ` equals `communityTruncKappa n μ`. -/
theorem communityKappa_truncMeasure (n : ℕ) (μ : Measure (ℕ × unitInterval)) :
    communityKappa (truncMeasure n μ) = communityTruncKappa n μ := by
  rw [communityKappa_def, communityTruncKappa_def, truncMeasure_def]
  have htrunc : Measurable (fun p : ℕ × unitInterval ↦ (min p.1 n, p.2)) :=
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦ min x n)).comp continuous_fst).prodMk
      continuous_snd |>.measurable
  have hcont : Continuous (fun p : ℕ × unitInterval ↦
      (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) :=
    (continuous_of_discreteTopology.comp continuous_fst).mul continuous_communityDegreeProb
  rw [integral_map htrunc.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Nat.cast_min]

/-- For `m ≠ 0`, `communityLambdaStar` of the constant truncated sequence equals
`communityTruncLambda n m μ`. -/
theorem communityLambdaStar_truncMeasure {n m : ℕ} (hm : m ≠ 0)
    (μ : Measure (ℕ × unitInterval)) :
    communityLambdaStar n m (fun _ ↦ truncMeasure n μ) = communityTruncLambda n m μ := by
  rw [communityLambdaStar_def, communityTruncLambda_def, communityAvgMeasure_const hm,
    communityKappa_truncMeasure]
  ring

end TruncationBridges

end Papers.arxiv_2311_09317

end
