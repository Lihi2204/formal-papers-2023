module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13657.FeatureRedundancyModel
public import Papers.arxiv_2309_13657.MutuallyGoodSets

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Goodness Threshold Concentration via Disjoint Edge Stars

This module formalizes the disjoint-star mutual independence argument and Chernoff union bound
from Section 2 (`main.tex`, lines 299–312) of Ghurumuruhan Ganesan, *"A Probabilistic Model for
Data Redundancy in the Feature Domain"* (`arXiv:2309.13657v1`), under standard Lean axioms:

1. `iIndepFun_goodOutsideIndicator`: mutual independence of the outside-goodness indicators
   `goodOutsideIndicator X S u` for $u \notin \mathcal{S}$ via pairwise disjoint edge stars.
2. `measureReal_card_graphGoodness_lt_le`: Chernoff deviation estimate bounding the failure
   probability for a fixed subset $\mathcal{S}$ of size $\#\mathcal{S} \le K$ ($2K \le m$).
3. `measureReal_goodFractionAll_lt_le`: union bound over all nonempty subsets $\mathcal{S}$ of size
   at most $K$ establishing
   $\mathbb{P}(p_K < (1 - p)^K / 4) \le 2 K m^K \exp(-(1 / 32) m (1 - p)^K)$
   (`\label{pi_def2}`, equations (2.8)–(2.9), with sharp exponent $K = L - 1$).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset SimpleGraph
open scoped ProbabilityTheory NNReal ENNReal

namespace Papers.arxiv_2309_13657

private lemma card_graphGoodness_ge_sum_goodOutsideIndicator {V : Type*} [Fintype V]
    [DecidableEq V] (x : Sym2 V → ℕ) (S : Finset V) :
    ∑ u ∈ Finset.univ.filter (· ∉ S), goodOutsideIndicator x S u ≤
      (#(graphGoodness (correlationGraph x) S) : ℝ) := by
  have hsub :
      (Finset.univ.filter fun u : V ↦ u ∉ S ∧ ∀ v ∈ S, x s(u, v) ≠ 1) ⊆
        graphGoodness (correlationGraph x) S := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_graphGoodness_iff,
      correlationGraph_adj, not_and] at hu ⊢
    exact fun v hv _ ↦ hu.2 v hv
  have hsum :
      ∑ u ∈ Finset.univ.filter (· ∉ S), goodOutsideIndicator x S u =
        (#(Finset.univ.filter fun u : V ↦ u ∉ S ∧ ∀ v ∈ S, x s(u, v) ≠ 1) : ℝ) := by
    have hfilt :
        (Finset.univ.filter fun u : V ↦ u ∉ S ∧ ∀ v ∈ S, x s(u, v) ≠ 1) =
          (Finset.univ.filter (· ∉ S)).filter fun u : V ↦ ∀ v ∈ S, x s(u, v) ≠ 1 := by
      ext u; simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [goodOutsideIndicator_def]
  rw [hsum]
  exact_mod_cast Finset.card_le_card hsub

private def starEdges {m : ℕ} (S : Finset (Fin m)) (u : Fin m) : Finset (Sym2 (Fin m)) :=
  S.image fun v ↦ s(u, v)

private lemma starEdges_subset_edgeFinset {m : ℕ} {S : Finset (Fin m)} {u : Fin m} (hu : u ∉ S) :
    starEdges S u ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, ne_eq]
  rintro rfl
  exact hu hv

private lemma card_starEdges {m : ℕ} {S : Finset (Fin m)} {u : Fin m} (hu : u ∉ S) :
    #(starEdges S u) = #S := by
  refine Finset.card_image_of_injOn fun v₁ _ v₂ hv₂ heq ↦ ?_
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, _⟩
  · exact h
  · exact (hu hv₂).elim

private lemma disjoint_starEdges {m : ℕ} {S : Finset (Fin m)} {u₁ u₂ : Fin m}
    (_hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S) (hne : u₁ ≠ u₂) :
    Disjoint (starEdges S u₁) (starEdges S u₂) := by
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  rcases Finset.mem_image.mp he₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨_, _, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨rfl, _⟩
  · exact hne h1.symm
  · exact hu₂ hv₁

private lemma goodOutsideIndicator_preimage_eq {Ω : Type*} {m : ℕ}
    (X : Sym2 (Fin m) → Ω → ℕ) (S : Finset (Fin m)) (u : Fin m) (B : Set ℝ)
    (h1 : (1 : ℝ) ∈ B) (h0 : (0 : ℝ) ∉ B) :
    (fun ω ↦ goodOutsideIndicator (X · ω) S u) ⁻¹' B =
      ⋂ e ∈ starEdges S u, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Set.mem_singleton_iff, goodOutsideIndicator_def]
  split_ifs with hc
  · exact iff_of_true h1 fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      exact hc v hv
  · refine iff_of_false h0 fun h ↦ hc fun v hv ↦ ?_
    exact h s(u, v) (Finset.mem_image_of_mem _ hv)

/-- **Mutual independence of outside-goodness indicators** (`main.tex`, line 299): for any
deterministic subset `S : Finset (Fin m)`, the indicators `{goodOutsideIndicator X S u}_{u ∉ S}`
are mutually independent because their edge stars `starEdges S u` are pairwise disjoint. -/
theorem iIndepFun_goodOutsideIndicator {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (S : Finset (Fin m)) :
    ProbabilityTheory.iIndepFun
      (fun (u : {u : Fin m // u ∉ S}) ω ↦ goodOutsideIndicator (X · ω) S u.1) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Uout := {u : Fin m // u ∉ S}
  let qber : ℝ≥0∞ := Ber((1 : ℕ), 0, p) ({1} : Set ℕ)ᶜ
  have hsingle1 : ∀ u : Uout,
      {ω | goodOutsideIndicator (X · ω) S u.1 ∈ ({1} : Set ℝ)} =
        ⋂ e ∈ starEdges S u.1, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ} := by
    intro u; ext ω; simp [goodOutsideIndicator_def, starEdges]
  have hmeas_star : ∀ u : Uout,
      P (⋂ e ∈ starEdges S u.1, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ}) = qber ^ #S := by
    intro u
    rw [hX.measure_biInter_preimage_edges (starEdges_subset_edgeFinset u.2)
      (measurableSet_singleton 1).compl, card_starEdges u.2]
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro A sets _
  by_cases hempty : ∃ u ∈ A, (1 : ℝ) ∉ sets u ∧ (0 : ℝ) ∉ sets u
  · rcases hempty with ⟨u₀, hu₀A, h1, h0⟩
    have hpre0 : (fun ω ↦ goodOutsideIndicator (X · ω) S u₀.1) ⁻¹' sets u₀ = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, goodOutsideIndicator_def]
      split_ifs <;> assumption
    have hL : P (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets u) = 0 := by
      have hsub_empty : (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets u) ⊆ ∅ :=
        fun ω hω ↦ hpre0 ▸ Set.mem_iInter₂.mp hω u₀ hu₀A
      rw [Set.eq_empty_of_subset_empty hsub_empty, measure_empty]
    have hR : ∏ u ∈ A, P ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets u) = 0 :=
      Finset.prod_eq_zero hu₀A (by rw [hpre0, measure_empty])
    rw [hL, hR]
  · push Not at hempty
    have h_ind : ∀ (A₀ : Finset Uout) (sets' : Uout → Set ℝ),
        (∀ u ∈ A, (1 : ℝ) ∈ sets' u ∨ (0 : ℝ) ∈ sets' u) →
        A₀ ⊆ A →
        (∀ u ∈ A, u ∈ A₀ ↔ (0 : ℝ) ∈ sets' u ∧ (1 : ℝ) ∉ sets' u) →
        P (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) =
          ∏ u ∈ A, P ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) := by
      intro A₀
      induction A₀ using Finset.induction_on with
      | empty =>
        intro sets' h01 _ hA₀
        classical
        let A₁ : Finset Uout := A.filter fun u ↦ (1 : ℝ) ∈ sets' u ∧ (0 : ℝ) ∉ sets' u
        let B : Finset (Sym2 (Fin m)) := A₁.biUnion fun u ↦ starEdges S u.1
        have hdisj : (A₁ : Set Uout).PairwiseDisjoint fun u ↦ starEdges S u.1 := fun u₁ _ u₂ _ hne ↦
          disjoint_starEdges u₁.2 u₂.2 (Subtype.coe_ne_coe.mpr hne)
        have hB_sub : B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset :=
          Finset.biUnion_subset.mpr fun u _ ↦ starEdges_subset_edgeFinset u.2
        have hB_card : #B = ∑ u ∈ A₁, #S := by
          rw [Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun u _ ↦ card_starEdges u.2
        have hpre_eq : ∀ u ∈ A,
            ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) =
              if u ∈ A₁ then ⋂ e ∈ starEdges S u.1, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ}
              else Set.univ := by
          intro u huA
          have hnot0 : ¬ ((0 : ℝ) ∈ sets' u ∧ (1 : ℝ) ∉ sets' u) := by
            simpa using (hA₀ u huA).not.mp (Finset.notMem_empty u)
          by_cases h1 : (1 : ℝ) ∈ sets' u
          · by_cases h0' : (0 : ℝ) ∈ sets' u
            · rw [ite_eq_right (by simp [A₁, h0'])]
              ext ω
              simp only [Set.mem_preimage, Set.mem_univ, iff_true, goodOutsideIndicator_def]
              split_ifs <;> assumption
            · have huA₁ : u ∈ A₁ := Finset.mem_filter.mpr ⟨huA, h1, h0'⟩
              rw [ite_eq_left huA₁,
                goodOutsideIndicator_preimage_eq X S u.1 (sets' u) h1 h0']
          · exfalso
            have h0 : (0 : ℝ) ∈ sets' u := (h01 u huA).resolve_left h1
            exact hnot0 ⟨h0, h1⟩
        have hL_set :
            (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) =
              ⋂ e ∈ B, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ} := by
          ext ω
          simp only [Set.mem_iInter, B, Finset.mem_biUnion, A₁]
          constructor
          · rintro h e ⟨u, huA₁, he⟩
            have huA := (Finset.mem_filter.mp huA₁).1
            have hmem := h u huA
            rw [hpre_eq u huA, ite_eq_left huA₁] at hmem
            exact Set.mem_iInter₂.mp hmem e he
          · intro h u huA
            rw [hpre_eq u huA]
            split_ifs with huA₁
            · exact Set.mem_iInter₂.mpr fun e he ↦ h e ⟨u, huA₁, he⟩
            · exact Set.mem_univ ω
        rw [hL_set, hX.measure_biInter_preimage_edges hB_sub (measurableSet_singleton 1).compl,
          hB_card]
        symm
        calc
          ∏ u ∈ A, P ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u)
            = ∏ u ∈ A, if u ∈ A₁ then qber ^ #S else 1 := by
                refine Finset.prod_congr rfl fun u huA ↦ ?_
                rw [hpre_eq u huA]
                split_ifs
                · exact hmeas_star u
                · simp
          _ = ∏ u ∈ A₁, qber ^ #S := by
                rw [← Finset.prod_filter]
                refine Finset.prod_congr ?_ fun _ _ ↦ rfl
                ext u
                simp [A₁]
          _ = qber ^ ∑ u ∈ A₁, #S := by rw [Finset.prod_pow_eq_pow_sum]
      | insert u₀ A₀' hu₀_notMem ih =>
        intro sets' h01 hsub hA₀
        have hu₀A : u₀ ∈ A := hsub (Finset.mem_insert_self u₀ A₀')
        have hu₀_spec : (0 : ℝ) ∈ sets' u₀ ∧ (1 : ℝ) ∉ sets' u₀ :=
          (hA₀ u₀ hu₀A).mp (Finset.mem_insert_self u₀ A₀')
        let sets₁ : Uout → Set ℝ := Function.update sets' u₀ {1}
        let sets_all : Uout → Set ℝ := Function.update sets' u₀ Set.univ
        have h01₁ : ∀ u ∈ A, (1 : ℝ) ∈ sets₁ u ∨ (0 : ℝ) ∈ sets₁ u := fun u huA ↦ by
          by_cases hu : u = u₀
          · subst hu; simp [sets₁]
          · simpa [sets₁, hu] using h01 u huA
        have h01_all : ∀ u ∈ A, (1 : ℝ) ∈ sets_all u ∨ (0 : ℝ) ∈ sets_all u := fun u huA ↦ by
          by_cases hu : u = u₀
          · subst hu; simp [sets_all]
          · simpa [sets_all, hu] using h01 u huA
        have hA₀₁ : ∀ u ∈ A, u ∈ A₀' ↔ (0 : ℝ) ∈ sets₁ u ∧ (1 : ℝ) ∉ sets₁ u := fun u huA ↦ by
          by_cases hu : u = u₀
          · subst hu; simp [sets₁, hu₀_notMem]
          · simp only [sets₁, Function.update_of_ne hu]
            rw [← hA₀ u huA, Finset.mem_insert, or_iff_right hu]
        have hA₀_all : ∀ u ∈ A, u ∈ A₀' ↔ (0 : ℝ) ∈ sets_all u ∧ (1 : ℝ) ∉ sets_all u :=
          fun u huA ↦ by
            by_cases hu : u = u₀
            · subst hu; simp [sets_all, hu₀_notMem]
            · simp only [sets_all, Function.update_of_ne hu]
              rw [← hA₀ u huA, Finset.mem_insert, or_iff_right hu]
        have h_ih₁ := ih sets₁ h01₁ ((Finset.subset_insert u₀ A₀').trans hsub) hA₀₁
        have h_ih_all := ih sets_all h01_all ((Finset.subset_insert u₀ A₀').trans hsub) hA₀_all
        let M : Set Ω :=
          ⋂ u ∈ A.erase u₀, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u
        let F : Set Ω := ⋂ e ∈ starEdges S u₀.1, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ}
        have hF_null : NullMeasurableSet F P :=
          NullMeasurableSet.biInter (Finset.countable_toSet _) fun e he ↦
            (hX.hasLaw_offDiag e
              (starEdges_subset_edgeFinset u₀.2 he)).aemeasurable.nullMeasurableSet_preimage
              (measurableSet_singleton 1).compl
        have hpre_u₀ :
            ((fun ω ↦ goodOutsideIndicator (X · ω) S u₀.1) ⁻¹' sets' u₀) = Fᶜ := by
          rw [← compl_compl (sets' u₀), Set.preimage_compl,
            goodOutsideIndicator_preimage_eq X S u₀.1 (sets' u₀)ᶜ
              (Set.mem_compl hu₀_spec.2) (Set.notMem_compl_iff.mpr hu₀_spec.1)]
        have h_inter_eq :
            (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) = M ∩ Fᶜ := by
          rw [← Finset.insert_erase hu₀A]
          ext ω
          simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, Set.mem_inter_iff, hpre_u₀, M,
            Finset.mem_erase]
          tauto
        have h1_eq_F : ((fun ω ↦ goodOutsideIndicator (X · ω) S u₀.1) ⁻¹' sets₁ u₀) = F := by
          ext ω
          simpa [sets₁, F] using Set.ext_iff.mp (hsingle1 u₀) ω
        have h_inter_eq₁ :
            (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets₁ u) = M ∩ F := by
          rw [← Finset.insert_erase hu₀A]
          ext ω
          simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, Set.mem_inter_iff, h1_eq_F, M,
            Finset.mem_erase, sets₁]
          refine ⟨fun ⟨hF, hM⟩ ↦ ⟨Set.mem_iInter₂.mpr fun u hu ↦ ?_, hF⟩,
            fun ⟨hM, hF⟩ ↦ ⟨hF, Set.mem_iInter₂.mpr fun u hu ↦ ?_⟩⟩
          · have hmem := Set.mem_iInter₂.mp hM u hu
            rwa [Function.update_of_ne hu.1] at hmem
          · have hmem := Set.mem_iInter₂.mp hM u hu
            rwa [Function.update_of_ne hu.1]
        have h_inter_eq_all :
            (⋂ u ∈ A, (fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets_all u) = M := by
          rw [← Finset.insert_erase hu₀A]
          ext ω
          simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, sets_all,
            Function.update_self, Set.preimage_univ, Set.univ_inter, M, Finset.mem_erase]
          refine ⟨fun hM ↦ Set.mem_iInter₂.mpr fun u hu ↦ ?_,
            fun hM ↦ Set.mem_iInter₂.mpr fun u hu ↦ ?_⟩
          · have hmem := Set.mem_iInter₂.mp hM u hu
            rwa [Function.update_of_ne hu.1] at hmem
          · have hmem := Set.mem_iInter₂.mp hM u hu
            rwa [Function.update_of_ne hu.1]
        let R : ℝ≥0∞ :=
          ∏ u ∈ A.erase u₀, P ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u)
        have hMF : P (M ∩ F) = P F * R := by
          rw [← h_inter_eq₁, h_ih₁, ← Finset.insert_erase hu₀A,
            Finset.prod_insert (Finset.notMem_erase u₀ A), h1_eq_F]
          congr 1
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          simp [sets₁, (Finset.mem_erase.mp hu).1]
        have hM_eq_R : P M = R := by
          rw [← h_inter_eq_all, h_ih_all, ← Finset.insert_erase hu₀A,
            Finset.prod_insert (Finset.notMem_erase u₀ A)]
          simp only [sets_all, Function.update_self, Set.preimage_univ, measure_univ, one_mul]
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          simp [(Finset.mem_erase.mp hu).1]
        have hM_union : P M = P (M ∩ F) + P (M ∩ Fᶜ) := by
          have hunion : M = (M ∩ F) ∪ (M ∩ Fᶜ) := (Set.inter_union_compl M F).symm
          have hdisj_ae : AEDisjoint P (M ∩ F) (M ∩ Fᶜ) :=
            (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
              disjoint_compl_right).aedisjoint
          have hM_null : NullMeasurableSet M P :=
            NullMeasurableSet.biInter (Finset.countable_toSet _) fun u hu ↦ by
              have huA := (Finset.mem_erase.mp hu).2
              rcases h01 u huA with h1 | h0
              · by_cases h0' : (0 : ℝ) ∈ sets' u
                · have huniv :
                      ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) = Set.univ := by
                    ext ω
                    simp only [Set.mem_preimage, Set.mem_univ, iff_true,
                      goodOutsideIndicator_def]
                    split_ifs <;> assumption
                  rw [huniv]
                  exact MeasurableSet.univ.nullMeasurableSet
                · rw [goodOutsideIndicator_preimage_eq X S u.1 (sets' u) h1 h0']
                  exact NullMeasurableSet.biInter (Finset.countable_toSet _) fun e he ↦
                    (hX.hasLaw_offDiag e
                      (starEdges_subset_edgeFinset u.2 he)).aemeasurable.nullMeasurableSet_preimage
                      (measurableSet_singleton 1).compl
              · by_cases h1' : (1 : ℝ) ∈ sets' u
                · have huniv :
                      ((fun ω ↦ goodOutsideIndicator (X · ω) S u.1) ⁻¹' sets' u) = Set.univ := by
                    ext ω
                    simp only [Set.mem_preimage, Set.mem_univ, iff_true,
                      goodOutsideIndicator_def]
                    split_ifs <;> assumption
                  rw [huniv]
                  exact MeasurableSet.univ.nullMeasurableSet
                · rw [← compl_compl (sets' u), Set.preimage_compl,
                    goodOutsideIndicator_preimage_eq X S u.1 (sets' u)ᶜ
                      (Set.mem_compl h1') (Set.notMem_compl_iff.mpr h0)]
                  exact (NullMeasurableSet.biInter (Finset.countable_toSet _) fun e he ↦
                    (hX.hasLaw_offDiag e
                      (starEdges_subset_edgeFinset u.2 he)).aemeasurable.nullMeasurableSet_preimage
                      (measurableSet_singleton 1).compl).compl
          conv_lhs => rw [hunion]
          exact measure_union₀ (hM_null.inter hF_null.compl) hdisj_ae
        have h_sum_eq : P (M ∩ F) + P (M ∩ Fᶜ) = P (M ∩ F) + P Fᶜ * P M := by
          have hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
          calc
            P (M ∩ F) + P (M ∩ Fᶜ) = P M := hM_union.symm
            _ = 1 * P M := (one_mul _).symm
            _ = (P F + P Fᶜ) * P M := by
                  rw [← @measure_univ _ _ P hprob, ← measure_add_measure_compl₀ hF_null]
            _ = P F * P M + P Fᶜ * P M := add_mul _ _ _
            _ = P F * R + P Fᶜ * P M := by rw [hM_eq_R]
            _ = P (M ∩ F) + P Fᶜ * P M := by rw [hMF]
        have hMF_ne_top : P (M ∩ F) ≠ ⊤ := measure_ne_top P _
        rw [h_inter_eq, (ENNReal.add_right_inj hMF_ne_top).mp h_sum_eq, ← Finset.insert_erase hu₀A,
          Finset.prod_insert (Finset.notMem_erase u₀ A), hpre_u₀, hM_eq_R]
    classical
    refine h_ind (A.filter fun u ↦ (0 : ℝ) ∈ sets u ∧ (1 : ℝ) ∉ sets u) sets
      (fun u hu ↦ ?_) (Finset.filter_subset _ A) (fun u hu ↦ by simp [Finset.mem_filter, hu])
    by_cases h1 : (1 : ℝ) ∈ sets u
    · exact Or.inl h1
    · exact Or.inr (hempty u hu h1)

private lemma aemeasurable_goodOutsideIndicator {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (S : Finset (Fin m)) {u : Fin m} (hu : u ∉ S) :
    AEMeasurable (fun ω ↦ goodOutsideIndicator (X · ω) S u) P := by
  let F : Set Ω := ⋂ e ∈ starEdges S u, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ}
  have hF_null : NullMeasurableSet F P :=
    NullMeasurableSet.biInter (Finset.countable_toSet _) fun e he ↦
      (hX.hasLaw_offDiag e
        (starEdges_subset_edgeFinset hu he)).aemeasurable.nullMeasurableSet_preimage
        (measurableSet_singleton 1).compl
  have heq : (fun ω ↦ goodOutsideIndicator (X · ω) S u) = F.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [goodOutsideIndicator_def, starEdges, F, Set.indicator]
  rw [heq]
  exact aemeasurable_const.indicator₀ hF_null

private lemma integral_goodOutsideIndicator {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (S : Finset (Fin m)) {u : Fin m} (hu : u ∉ S) :
    P[fun ω ↦ goodOutsideIndicator (X · ω) S u] = (1 - (p : ℝ)) ^ #S := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let F : Set Ω := ⋂ e ∈ starEdges S u, {ω | X e ω ∈ ({1} : Set ℕ)ᶜ}
  have hF_null : NullMeasurableSet F P :=
    NullMeasurableSet.biInter (Finset.countable_toSet _) fun e he ↦
      (hX.hasLaw_offDiag e
        (starEdges_subset_edgeFinset hu he)).aemeasurable.nullMeasurableSet_preimage
        (measurableSet_singleton 1).compl
  have heq : (fun ω ↦ goodOutsideIndicator (X · ω) S u) = F.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [goodOutsideIndicator_def, starEdges, F, Set.indicator]
  have hae_nonneg : 0 ≤ᵐ[P] F.indicator (fun _ ↦ (1 : ℝ)) :=
    ae_of_all P fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hae_meas : AEMeasurable (F.indicator (fun _ ↦ (1 : ℝ))) P :=
    aemeasurable_const.indicator₀ hF_null
  have hofReal : (fun ω ↦ ENNReal.ofReal (F.indicator (fun _ ↦ (1 : ℝ)) ω)) =
      F.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω
    by_cases hω : ω ∈ F <;> simp [hω]
  have hF_eq : F = {ω | ∀ e ∈ starEdges S u, X e ω ≠ 1} := by ext ω; simp [F]
  rw [heq, integral_eq_lintegral_of_nonneg_ae hae_nonneg hae_meas.aestronglyMeasurable, hofReal,
    lintegral_indicator_const₀ hF_null 1, one_mul, ← measureReal_def, hF_eq,
    hX.measureReal_allNeOne_edges (starEdges_subset_edgeFinset hu), card_starEdges hu]

/-- **Chernoff concentration for the number of good vertices of a fixed subset `S`**
(`main.tex`, lines 301–302): for `2 * K ≤ m` and `#S ≤ K`,
`P.real {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) < (1 / 4) * m * (1 - p) ^ K} ≤
  2 * exp (-(1 / 32) * m * (1 - p) ^ K)`. -/
theorem measureReal_card_graphGoodness_lt_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) {K : ℕ} (hKm : 2 * K ≤ m)
    {S : Finset (Fin m)} (hS : #S ≤ K) :
    P.real {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) <
        (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K} ≤
      2 * Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Uout := {u : Fin m // u ∉ S}
  let W : Uout → Ω → ℝ := fun u ω ↦ goodOutsideIndicator (X · ω) S u.1
  have hindep : ProbabilityTheory.iIndepFun W P := iIndepFun_goodOutsideIndicator hX S
  have hW : ∀ u ∈ (Finset.univ : Finset Uout), AEMeasurable (W u) P := fun u _ ↦
    aemeasurable_goodOutsideIndicator hX S u.2
  have h01 : ∀ u ∈ (Finset.univ : Finset Uout), ∀ᵐ ω ∂P, W u ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun u _ ↦ ae_of_all P fun ω ↦ goodOutsideIndicator_mem_Icc _ S u.1
  have hchernoff := measureReal_sum_abs_sub_ge_le_two_exp hindep hW h01
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  set θ : ℝ := ∑ u ∈ (Finset.univ : Finset Uout), P[W u]
  have hcard_Uout : Fintype.card Uout = m - #S := by
    simp [Uout, Fintype.card_subtype_compl]
  have hθ_eq : θ = ((m - #S : ℕ) : ℝ) * (1 - (p : ℝ)) ^ #S := by
    have hconst : ∀ u : Uout, P[W u] = (1 - (p : ℝ)) ^ #S := fun u ↦
      integral_goodOutsideIndicator hX S u.2
    simp only [θ, hconst, Finset.sum_const, Finset.card_univ, hcard_Uout, nsmul_eq_mul]
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  have h1p1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p)
  have hpow_le : (1 - (p : ℝ)) ^ K ≤ (1 - (p : ℝ)) ^ #S :=
    pow_le_pow_of_le_one h1p0 h1p1 hS
  have hm_half : (m : ℝ) / 2 ≤ ((m - #S : ℕ) : ℝ) := by
    have h2S : 2 * #S ≤ m := by omega
    have hcast : ((2 * #S : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2S
    have hsub : ((m - #S : ℕ) : ℝ) = (m : ℝ) - (#S : ℝ) :=
      Nat.cast_sub (by omega : #S ≤ m)
    push_cast at hcast
    linarith
  have hθ_ge : ((m : ℝ) / 2) * (1 - (p : ℝ)) ^ K ≤ θ := by
    rw [hθ_eq]
    exact mul_le_mul hm_half hpow_le (by positivity) (by positivity)
  have hsum_eq : ∀ ω : Ω,
      ∑ u ∈ (Finset.univ : Finset Uout), W u ω =
        ∑ u ∈ Finset.univ.filter (· ∉ S), goodOutsideIndicator (X · ω) S u := fun ω ↦
    (Finset.sum_subtype (Finset.univ.filter (· ∉ S)) (fun u ↦ by simp)
      (fun u ↦ goodOutsideIndicator (X · ω) S u)).symm
  have hsub :
      {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) <
        (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K} ⊆
      {ω | θ * (1 / 2) ≤ |(∑ u ∈ (Finset.univ : Finset Uout), W u ω) - θ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum_lt :
        ∑ u ∈ (Finset.univ : Finset Uout), W u ω < (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K := by
      rw [hsum_eq]
      exact (card_graphGoodness_ge_sum_goodOutsideIndicator (X · ω) S).trans_lt hω
    have h_half_θ : (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K ≤ θ * (1 / 2) := by linarith
    have h_abs := neg_le_abs ((∑ u ∈ (Finset.univ : Finset Uout), W u ω) - θ)
    linarith
  calc
    P.real {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) <
        (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K}
      ≤ P.real {ω | θ * (1 / 2) ≤ |(∑ u ∈ (Finset.univ : Finset Uout), W u ω) - θ|} :=
          measureReal_mono hsub
    _ ≤ 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * θ) := hchernoff
    _ ≤ 2 * Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private lemma nat_choose_le_pow_of_le {m i k : ℕ} (hm : 1 ≤ m) (hik : i ≤ k) :
    m.choose i ≤ m ^ k := by
  have hd : ∀ j : ℕ, m.descFactorial j ≤ m ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
        rw [Nat.descFactorial_succ, Nat.pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le m n) ih
  have h1 : m.choose i ≤ m ^ i :=
    Nat.choose_eq_descFactorial_div_factorial m i ▸ (Nat.div_le_self _ _).trans (hd i)
  exact h1.trans (Nat.pow_le_pow_right hm hik)

/-- **Union bound for $p_K$ (`\label{pi_def2}`, equations (2.8)–(2.9),
`main.tex`, lines 302–312)**: for `1 ≤ K` and `2 * K ≤ m` (applied with `K = L - 1`),
`P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K < (1 - p) ^ K / 4} ≤
  2 * K * m ^ K * exp (-(1 / 32) * m * (1 - p) ^ K)`. -/
theorem measureReal_goodFractionAll_lt_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) {K : ℕ} (hK : 1 ≤ K) (hKm : 2 * K ≤ m) :
    P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
        (1 - (p : ℝ)) ^ K / 4} ≤
      2 * (K : ℝ) * (m : ℝ) ^ K * Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm : 1 ≤ m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let 𝒜 : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S : Finset (Fin m) ↦ 1 ≤ #S ∧ #S ≤ K
  have hsub :
      {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
        (1 - (p : ℝ)) ^ K / 4} ⊆
      ⋃ S ∈ 𝒜, {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) <
        (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, goodFractionAll_lt_iff_exists, Fintype.card_fin] at hω
    rcases hω with ⟨S, hS_le, hS_lt⟩
    have hS_pos : 1 ≤ #S := by
      by_contra h0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      have hemp : #(graphGoodness (correlationGraph (X · ω)) ∅) = m := by
        simp [graphGoodness_empty]
      rw [hemp] at hS_lt
      have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
      have h1p1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p)
      have hpow1 : (1 - (p : ℝ)) ^ K ≤ 1 := pow_le_one₀ h1p0 h1p1
      nlinarith
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_pos, hS_le⟩) ?_
    simp only [Set.mem_ofPred_eq]
    linarith
  have hcard_𝒜 : (#𝒜 : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ K := by
    have hsplit : 𝒜 = (Finset.Icc 1 K).biUnion
        fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := by
      ext S
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨#S, ⟨h1, h2⟩, Finset.subset_univ S, rfl⟩,
        fun ⟨i, hi, hcard⟩ ↦ hcard.2 ▸ hi⟩
    have hdisj : ((Finset.Icc 1 K : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun S hSi hSj ↦
        hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
    have hnat : #𝒜 ≤ K * m ^ K := by
      rw [hsplit, Finset.card_biUnion hdisj]
      calc
        ∑ i ∈ Finset.Icc 1 K, #((Finset.univ : Finset (Fin m)).powersetCard i)
          = ∑ i ∈ Finset.Icc 1 K, m.choose i := by
              simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ _i ∈ Finset.Icc 1 K, m ^ K :=
              Finset.sum_le_sum fun i hi ↦
                nat_choose_le_pow_of_le hm (Finset.mem_Icc.mp hi).2
        _ = #(Finset.Icc 1 K) * m ^ K := by simp
        _ ≤ K * m ^ K := by
              rw [Nat.card_Icc]
              exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hnat
  calc
    P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
        (1 - (p : ℝ)) ^ K / 4}
      ≤ P.real (⋃ S ∈ 𝒜, {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) <
          (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ S ∈ 𝒜, P.real {ω | (#(graphGoodness (correlationGraph (X · ω)) S) : ℝ) <
          (1 / 4) * (m : ℝ) * (1 - (p : ℝ)) ^ K} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ 𝒜, 2 * Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) :=
          Finset.sum_le_sum fun S hS ↦
            measureReal_card_graphGoodness_lt_le hX hKm (Finset.mem_filter.mp hS).2.2
    _ = (#𝒜 : ℝ) * (2 * Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K)) := by simp
    _ ≤ ((K : ℝ) * (m : ℝ) ^ K) *
          (2 * Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K)) := by gcongr
    _ = 2 * (K : ℝ) * (m : ℝ) ^ K *
          Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) := by ring

end Papers.arxiv_2309_13657
