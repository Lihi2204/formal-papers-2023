module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
public import Papers.arxiv_2301_05678.StarLocal

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization

/-!
# Localized Clique-Star Corollaries and Wood's Bounded-Degree Bounds

Formalization of Corollaries 5.2–5.5 (`cor:starcliquen`, `cor:starcliquem`, `cor:woodn`,
`cor:woodm`) from Section 5.1.1 of Kirsch and Nir, *A Localized Approach to Generalized Turán
Problems* (`arXiv:2301.05678v2`, `version2.tex` lines 594–663), proved under standard Lean axioms.

## Main declarations

* `cor:starcliquen`: `sum_starWeight_top_one_le`, `sum_cliqueFinset_inv_choose_sup_degree_le`,
  `sum_cliqueFinset_inv_choose_sup_degree_eq_one`,
  `sum_cliqueFinset_inv_choose_sup_degree_eq_iff_two`,
  `sum_cliqueFinset_inv_choose_sup_degree_eq_iff`.
* `cor:starcliquem`: `sum_starWeight_top_two_le`,
  `sum_cliqueFinset_inv_choose_sub_one_sup_degree_le`,
  `sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_two`,
  `sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_iff`.
* Bounded-degree / star-free equivalence: `starGraph_free_iff_forall_degree_le`.
* Wood's vertex-order bound (`cor:woodn`) and `r < t` counterexamples:
  `copyCount_top_le_of_degree_le`, `copyCount_top_le_of_free_starGraph`,
  `generalizedExtremalNumber_top_starGraph_le`, `copyCount_top_eq_of_degree_le_iff`,
  `copyCount_top_eq_of_free_starGraph_iff`, `bot_fin_two_woodn_lt_counterexample`,
  `not_forall_copyCount_top_eq_woodn_of_lt`.
* Wood's edge-count bound (`cor:woodm`) and `r < t` counterexamples:
  `copyCount_top_le_edges_of_degree_le`, `copyCount_top_le_edges_of_free_starGraph`,
  `generalizedEdgeExtremalNumber_top_starGraph_le`, `copyCount_top_eq_edges_of_degree_le_iff`,
  `copyCount_top_eq_edges_of_free_starGraph_iff`, `top_fin_two_woodm_lt_counterexample`,
  `pathGraph_four_woodm_lt_counterexample`, `not_forall_copyCount_top_eq_woodm_of_lt`.
* Non-vacuity benchmark witnesses: `cliqueUnion_two_three_starCorollaries_witness`,
  `cliqueUnion_two_three_sum_bot_one_woodm_witness`.

## Formalization Notes

* In `cor:woodn` and `cor:woodm` (`version2.tex` lines 632 and 651), the equality conditions for
  `t ≥ 3` implicitly require `t ≤ r`: when `r < t`, any `S_r`-free graph satisfies `0 = rhs`,
  including `⊥ : SimpleGraph (Fin 2)` (`2 ∣ 2` yet not `K_2`) for `cor:woodn` (`t = 3, r = 2`),
  and `K_2` (`¬ 3 ∣ 1`) and `P_4` (`3 ∣ 3` yet not `K_3 ⊔ K_1`) for `cor:woodm` (`t = 4, r = 3`).
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Corollaries for Cliques Weighted by Maximum Star Size -/

section StarCliqueCorollaries

variable {V : Type*}

private lemma top_ne_starGraph_of_three_le {t : ℕ} (ht : 3 ≤ t) (c : Fin t) :
    (⊤ : SimpleGraph (Fin t)) ≠ starGraph c := by
  intro heq
  rcases c with ⟨c, hct⟩
  let a : Fin t := if h : c + 1 < t then ⟨c + 1, h⟩ else ⟨0, by omega⟩
  let b : Fin t :=
    if h : c + 2 < t then ⟨c + 2, h⟩ else if h1 : c + 1 < t then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hac : a ≠ ⟨c, hct⟩ := by dsimp [a]; split_ifs <;> simp [Fin.ext_iff]; omega
  have hbc : b ≠ ⟨c, hct⟩ := by dsimp [b]; split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hab : a ≠ b := by dsimp [a, b]; split_ifs <;> simp [Fin.ext_iff]
  have hadj : (⊤ : SimpleGraph (Fin t)).Adj a b := hab
  rw [heq, starGraph_adj] at hadj
  exact hadj.2.elim hac hbc

private lemma sum_starWeight_top_one_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ subgraphCopies G (⊤ : SimpleGraph (Fin t)), starWeight G t 1 T =
      ∑ T ∈ G.cliqueFinset t, 1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) := by
  classical
  have hterm : ∀ T : subgraphCopies G (⊤ : SimpleGraph (Fin t)),
      starWeight G t 1 T.1 =
        1 / (((subgraphCopiesTopEquivCliqueFinset G t T : Finset V).sup
          fun v ↦ G.degree v).choose (t - 1) : ℝ) := by
    intro T
    rw [starWeight_def, starAuxWeight_def, starMaxDegree_def,
      subgraphDomFinset_eq_subgraphCopiesTopEquivCliqueFinset]
    set θ := (subgraphCopiesTopEquivCliqueFinset G t T : Finset V).sup fun v ↦ G.degree v
    rcases eq_or_lt_of_le ht with rfl | ht2
    · simp
    · have hθ : t - 1 ≤ θ := by
        have h := sub_one_le_starMaxDegree G (Fintype.card_fin t) (by simp [ht]) T.2
        rwa [starMaxDegree_def, subgraphDomFinset_eq_subgraphCopiesTopEquivCliqueFinset] at h
      rw [show θ - 1 + 1 = θ by omega]
  rw [← sum_coe_sort (subgraphCopies G (⊤ : SimpleGraph (Fin t))),
    ← sum_coe_sort (G.cliqueFinset t)]
  exact Fintype.sum_equiv (subgraphCopiesTopEquivCliqueFinset G t)
    (fun T ↦ starWeight G t 1 T.1)
    (fun S ↦ 1 / (((S : Finset V).sup fun v ↦ G.degree v).choose (t - 1) : ℝ)) hterm

/-- **Corollary 5.2 (`cor:starcliquen`), `starWeight` form**: for every `n`-vertex graph `G` and
`1 ≤ t`, `∑ T ∈ subgraphCopies G K_t, s^1_G(T) ≤ n / t`. -/
theorem sum_starWeight_top_one_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (ht : 1 ≤ t) :
    ∑ T ∈ subgraphCopies G (⊤ : SimpleGraph (Fin t)), starWeight G t 1 T ≤
      (Fintype.card V : ℝ) / (t : ℝ) := by
  have hle := sum_starWeight_le G (H := (⊤ : SimpleGraph (Fin t))) (t := t) (u := 1)
    (Fintype.card_fin t) le_rfl (by simpa using ht)
  simpa [universalFinset_top, copyCount_dropUniversalVerts_top ht,
    G.copyCount_top_fin_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle

/-- **Corollary 5.2 (`cor:starcliquen`), explicit degree-supremum form**: for every `n`-vertex
graph `G` and `1 ≤ t`, `∑ T ∈ G.cliqueFinset t, 1 / (T.sup degree).choose (t - 1) ≤ n / t`. -/
theorem sum_cliqueFinset_inv_choose_sup_degree_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, 1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) ≤
      (Fintype.card V : ℝ) / (t : ℝ) :=
  (sum_starWeight_top_one_eq G ht).symm.trans_le (sum_starWeight_top_one_le G ht)

/-- At `t = 1`, equality holds in `cor:starcliquen` for every finite graph `G`. -/
theorem sum_cliqueFinset_inv_choose_sup_degree_eq_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ T ∈ G.cliqueFinset 1, 1 / ((T.sup fun v ↦ G.degree v).choose (1 - 1) : ℝ) =
      (Fintype.card V : ℝ) / (1 : ℝ) := by
  simp [← G.copyCount_top_eq_card_cliqueFinset 1, G.copyCount_top_fin_one]

/-- **Corollary 5.2 (`cor:starcliquen`), `t = 2` equality**: equality holds iff `G` has no
isolated vertices and each connected component is regular. -/
theorem sum_cliqueFinset_inv_choose_sup_degree_eq_iff_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ T ∈ G.cliqueFinset 2, 1 / ((T.sup fun v ↦ G.degree v).choose (2 - 1) : ℝ) =
        (Fintype.card V : ℝ) / (2 : ℝ)) ↔
      (∀ v : V, 1 ≤ G.degree v) ∧
        ∀ C : G.ConnectedComponent, ∃ d : ℕ, (G.induce C.supp).IsRegularOfDegree d := by
  have hstar : Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g starGraph (0 : Fin 2)) :=
    ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ by
         fin_cases a <;> fin_cases b <;> simp [starGraph_adj] }⟩
  have heq_iff := sum_starWeight_eq_iff_of_starGraph_one G (Fintype.card_fin 2) hstar
  simpa [sum_starWeight_top_one_eq G (by omega : 1 ≤ 2), universalFinset_top,
    copyCount_dropUniversalVerts_top (by omega : 1 ≤ 2), G.copyCount_top_fin_one,
    div_eq_mul_inv, mul_comm] using heq_iff

/-- **Corollary 5.2 (`cor:starcliquen`), `3 ≤ t` equality**: equality holds iff `G` is a disjoint
union of complete graphs of order at least `t`. -/
theorem sum_cliqueFinset_inv_choose_sup_degree_eq_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) :
    (∑ T ∈ G.cliqueFinset t, 1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ)) ↔
      ∃ (k : ℕ) (ns : Fin k → ℕ), (∀ i, t ≤ ns i) ∧ Nonempty (G ≃g cliqueUnion ns) := by
  have heq_iff := sum_starWeight_eq_iff_of_two_le_or_not_starGraph G (t := t) (u := 1)
    (Fintype.card_fin t) le_rfl (by simp; omega) (by omega)
    (Or.inr (top_ne_starGraph_of_three_le ht))
  have hrhs : (∀ C : G.ConnectedComponent,
      (∃ U ∈ G.cliqueFinset 1, (U : Set V) ⊆ C.supp) → G.IsClique C.supp ∧ t ≤ C.supp.ncard) ↔
      ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ t ≤ C.supp.ncard := by
    refine ⟨fun h C ↦ h C ?_, fun h C _ ↦ h C⟩
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨{v}, mem_cliqueFinset_iff.mpr (by simp), by simpa using hv⟩
  rw [sum_starWeight_top_one_eq G (by omega)] at heq_iff
  have hsim : (((⊤ : SimpleGraph (Fin (t - 1))).copyCount
      (dropUniversalVerts (⊤ : SimpleGraph (Fin t)) 1) : ℝ) /
      ((#(universalFinset (⊤ : SimpleGraph (Fin t)))).choose 1 : ℝ)) *
      (G.copyCount (⊤ : SimpleGraph (Fin 1)) : ℝ) = (Fintype.card V : ℝ) / (t : ℝ) := by
    simp [universalFinset_top, copyCount_dropUniversalVerts_top (by omega : 1 ≤ t),
      G.copyCount_top_fin_one, div_eq_mul_inv, mul_comm]
  rw [hsim] at heq_iff
  exact heq_iff.trans (hrhs.trans (nonempty_iso_cliqueUnion_iff G).symm)

private lemma sum_starWeight_top_two_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ subgraphCopies G (⊤ : SimpleGraph (Fin t)), starWeight G t 2 T =
      ∑ T ∈ G.cliqueFinset t, 1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) := by
  classical
  have hterm : ∀ T : subgraphCopies G (⊤ : SimpleGraph (Fin t)),
      starWeight G t 2 T.1 =
        1 / ((((subgraphCopiesTopEquivCliqueFinset G t T : Finset V).sup
          fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) := by
    intro T
    rw [starWeight_def, starAuxWeight_def, starMaxDegree_def,
      subgraphDomFinset_eq_subgraphCopiesTopEquivCliqueFinset]
    set θ := (subgraphCopiesTopEquivCliqueFinset G t T : Finset V).sup fun v ↦ G.degree v
    rcases eq_or_lt_of_le ht with rfl | ht3
    · simp
    · have hθ : t - 1 ≤ θ := by
        have h := sub_one_le_starMaxDegree G (Fintype.card_fin t) (by simp; omega) T.2
        rwa [starMaxDegree_def, subgraphDomFinset_eq_subgraphCopiesTopEquivCliqueFinset] at h
      rw [show θ - 2 + 1 = θ - 1 by omega]
  rw [← sum_coe_sort (subgraphCopies G (⊤ : SimpleGraph (Fin t))),
    ← sum_coe_sort (G.cliqueFinset t)]
  exact Fintype.sum_equiv (subgraphCopiesTopEquivCliqueFinset G t)
    (fun T ↦ starWeight G t 2 T.1)
    (fun S ↦ 1 / ((((S : Finset V).sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ)) hterm

/-- **Corollary 5.3 (`cor:starcliquem`), `starWeight` form**: for every `m`-edge graph `G` and
`2 ≤ t`, `∑ T ∈ subgraphCopies G K_t, s^2_G(T) ≤ #G.edgeFinset / t.choose 2`. -/
theorem sum_starWeight_top_two_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (ht : 2 ≤ t) :
    ∑ T ∈ subgraphCopies G (⊤ : SimpleGraph (Fin t)), starWeight G t 2 T ≤
      (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by
  have hle := sum_starWeight_le G (H := (⊤ : SimpleGraph (Fin t))) (t := t) (u := 2)
    (Fintype.card_fin t) (by omega) (by simpa [universalFinset_top] using ht)
  simpa [universalFinset_top, copyCount_dropUniversalVerts_top ht,
    G.copyCount_top_fin_two, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle

/-- **Corollary 5.3 (`cor:starcliquem`), explicit degree-supremum form**: for every `m`-edge graph
`G` and `2 ≤ t`,
`∑ T ∈ G.cliqueFinset t, 1 / (T.sup degree - 1).choose (t - 2) ≤ #G.edgeFinset / t.choose 2`. -/
theorem sum_cliqueFinset_inv_choose_sub_one_sup_degree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, 1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) ≤
      (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) :=
  (sum_starWeight_top_two_eq G ht).symm.trans_le (sum_starWeight_top_two_le G ht)

/-- At `t = 2`, equality holds in `cor:starcliquem` for every finite graph `G`. -/
theorem sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ T ∈ G.cliqueFinset 2, 1 / (((T.sup fun v ↦ G.degree v) - 1).choose (2 - 2) : ℝ) =
      (#G.edgeFinset : ℝ) / ((2 : ℕ).choose 2 : ℝ) := by
  simp [← G.copyCount_top_eq_card_cliqueFinset 2, G.copyCount_top_fin_two]

private lemma exists_two_clique_subset_supp_iff_ncard_ne_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    (∃ U ∈ G.cliqueFinset 2, (U : Set V) ⊆ C.supp) ↔ C.supp.ncard ≠ 1 := by
  classical
  refine ⟨fun ⟨U, hU, hUC⟩ h1 ↦ ?_, fun hne1 ↦ ?_⟩
  · have hle := Set.ncard_le_ncard hUC
    rw [Set.ncard_coe_finset, (mem_cliqueFinset_iff.mp hU).card_eq, h1] at hle
    omega
  · obtain ⟨v, hv⟩ := C.nonempty_supp
    have hpos : 1 ≤ C.supp.ncard := (Set.ncard_pos (Set.toFinite C.supp)).mpr ⟨v, hv⟩
    have h2 : 2 ≤ C.supp.ncard := by omega
    obtain ⟨w, hw, hwv⟩ : ∃ w ∈ C.supp, w ≠ v := by
      by_contra! hall
      have hsub : C.supp ⊆ {v} := fun x hx ↦ hall x hx
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at hle
      omega
    have hreach : G.Reachable v w :=
      ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff C v).mp hv).trans
        ((ConnectedComponent.mem_supp_iff C w).mp hw).symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ z _ hadj _ =>
      have hz : z ∈ C.supp := (ConnectedComponent.mem_supp_iff C z).mpr <|
        ((ConnectedComponent.mem_supp_iff C v).mp hv) ▸
          ConnectedComponent.eq.mpr hadj.symm.reachable
      refine ⟨{v, z}, ?_, by simp [Set.insert_subset_iff, hv, hz]⟩
      exact mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr
        ⟨by simp [IsClique, Set.Pairwise, hadj, hadj.symm], card_pair hadj.ne⟩)

/-- **Corollary 5.3 (`cor:starcliquem`), `3 ≤ t` equality**: equality holds iff `G` is a disjoint
union of complete graphs of order at least `t` together with isolated vertices. -/
theorem sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) :
    (∑ T ∈ G.cliqueFinset t, 1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) =
        (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ)) ↔
      ∃ (k m₀ : ℕ) (ns : Fin k → ℕ), (∀ i, t ≤ ns i) ∧
        Nonempty (G ≃g (cliqueUnion ns ⊕g (⊥ : SimpleGraph (Fin m₀)))) := by
  have heq_iff := sum_starWeight_eq_iff_of_two_le_or_not_starGraph G
    (H := (⊤ : SimpleGraph (Fin t))) (t := t) (u := 2)
    (Fintype.card_fin t) (by omega) (by simp; omega) (by omega) (Or.inl le_rfl)
  have hrhs : (∀ C : G.ConnectedComponent,
      (∃ U ∈ G.cliqueFinset 2, (U : Set V) ⊆ C.supp) → G.IsClique C.supp ∧ t ≤ C.supp.ncard) ↔
      ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ (G.IsClique C.supp ∧ t ≤ C.supp.ncard) :=
    forall_congr' fun C ↦ by
      rw [exists_two_clique_subset_supp_iff_ncard_ne_one C, ne_eq, imp_iff_not_or, not_not]
  rw [sum_starWeight_top_two_eq G (by omega)] at heq_iff
  have hsim : (((⊤ : SimpleGraph (Fin (t - 2))).copyCount
      (dropUniversalVerts (⊤ : SimpleGraph (Fin t)) 2) : ℝ) /
      ((#(universalFinset (⊤ : SimpleGraph (Fin t)))).choose 2 : ℝ)) *
      (G.copyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) = (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by
    simp [universalFinset_top, copyCount_dropUniversalVerts_top (by omega : 2 ≤ t),
      G.copyCount_top_fin_two, div_eq_mul_inv, mul_comm]
  rw [hsim] at heq_iff
  exact heq_iff.trans (hrhs.trans (nonempty_iso_cliqueUnion_sum_bot_iff G).symm)

end StarCliqueCorollaries

/-! ### 2. Star-Freeness Equivalence and Wood's Bounded-Degree Bounds (`cor:woodn`, `cor:woodm`) -/

section WoodCorollaries

variable {V : Type*}

/-- For `1 ≤ r`, a finite simple graph `G` is `S_r`-free (`starGraph (0 : Fin (r + 1))`) if and
only if every vertex has degree at most `r - 1`. -/
theorem starGraph_free_iff_forall_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) :
    (starGraph (0 : Fin (r + 1))).Free G ↔ ∀ v : V, G.degree v ≤ r - 1 := by
  classical
  refine ⟨fun hfree v ↦ ?_, fun hdeg ⟨f⟩ ↦ ?_⟩
  · by_contra! hgt
    have hr_deg : r ≤ Fintype.card (G.neighborFinset v) := by
      rw [Fintype.card_coe, card_neighborFinset_eq_degree]; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := G.neighborFinset v)
      (by simpa using hr_deg)
    let toV : Fin (r + 1) → V := Fin.cases v fun i ↦ (e i).1
    have hinj : Function.Injective toV := fun a b hab ↦ by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ia, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨ib, rfl⟩
      · rfl
      · have hm : (e ib).1 ∈ G.neighborFinset v := (e ib).2
        have hve : v = (e ib).1 := hab
        rw [← hve] at hm
        exact absurd ((G.mem_neighborFinset v v).mp hm) (G.loopless.irrefl v)
      · have hm : (e ia).1 ∈ G.neighborFinset v := (e ia).2
        have hve : (e ia).1 = v := hab
        rw [hve] at hm
        exact absurd ((G.mem_neighborFinset v v).mp hm) (G.loopless.irrefl v)
      · exact congrArg Fin.succ (e.injective (Subtype.ext (by simpa [toV] using hab)))
    refine hfree ⟨⟨⟨toV, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
    rcases starGraph_adj.mp hab with ⟨hne, rfl | rfl⟩
    · obtain ⟨ib, rfl⟩ := Fin.eq_succ_of_ne_zero hne.symm
      exact (G.mem_neighborFinset v _).mp (e ib).2
    · obtain ⟨ia, rfl⟩ := Fin.eq_succ_of_ne_zero hne
      exact ((G.mem_neighborFinset v _).mp (e ia).2).symm
  · have hm : ∀ i : Fin r, f i.succ ∈ G.neighborFinset (f 0) := fun i ↦
      (G.mem_neighborFinset _ _).mpr
        (f.toHom.map_rel (starGraph_adj.mpr ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩))
    let g : Fin r → G.neighborFinset (f 0) := fun i ↦ ⟨f i.succ, hm i⟩
    have hginj : Function.Injective g := fun i j hij ↦
      Fin.succ_injective _ (f.injective (congrArg Subtype.val hij))
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree] at hle
    have hdv := hdeg (f 0)
    omega

private lemma mul_choose_eq_mul_choose_pred {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (t : ℝ) * (n.choose t : ℝ) = (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) := by
  have habs := genChoose_mul_genChoose_sub (n : ℝ) (i := 1) (t := t) ht
  rw [genChoose_natCast, show (n : ℝ) - ((1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (ht.trans htn)],
    genChoose_natCast, genChoose_natCast, Nat.choose_one_right, Nat.choose_one_right] at habs
  linarith

private lemma choose_pred_div_eq {r t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r) :
    ((r - 1).choose (t - 1) : ℝ) / (t : ℝ) = (r.choose t : ℝ) / (r : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (ht.trans htr)
  rw [div_eq_div_iff ht_pos.ne' hr_pos.ne']
  linarith [mul_choose_eq_mul_choose_pred ht htr]

private lemma choose_sub_two_div_eq {r t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) :
    ((r - 2).choose (t - 2) : ℝ) / (t.choose 2 : ℝ) = (r.choose t : ℝ) / (r.choose 2 : ℝ) := by
  have habs := genChoose_mul_genChoose_sub (r : ℝ) (i := 2) (t := t) ht
  rw [genChoose_natCast, show (r : ℝ) - ((2 : ℕ) : ℝ) = ((r - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (ht.trans htr), Nat.cast_ofNat],
    genChoose_natCast, genChoose_natCast] at habs
  have ht2_pos : (0 : ℝ) < (t.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hr2_pos : (0 : ℝ) < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (ht.trans htr))
  rw [div_eq_div_iff ht2_pos.ne' hr2_pos.ne']
  linarith

private lemma sub_one_le_sup_degree_of_mem_cliqueFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {T : Finset V}
    (hT : T ∈ G.cliqueFinset t) : t - 1 ≤ T.sup fun v ↦ G.degree v := by
  have hclT := mem_cliqueFinset_iff.mp hT
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [hclT.card_eq]; omega : 0 < #T)
  have hsub : T.erase v₀ ⊆ G.neighborFinset v₀ := fun w hw ↦ by
    rcases mem_erase.mp hw with ⟨hwv, hwT⟩
    exact (G.mem_neighborFinset v₀ w).mpr (hclT.isClique hv₀ hwT hwv.symm)
  have hle_deg : t - 1 ≤ G.degree v₀ := by
    have hle := card_le_card hsub
    rwa [card_erase_of_mem hv₀, hclT.card_eq, card_neighborFinset_eq_degree] at hle
  exact hle_deg.trans (le_sup (f := fun v ↦ G.degree v) hv₀)

private lemma cliqueFinset_eq_empty_of_degree_le_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r t : ℕ} (ht : 1 ≤ t) (hrt : r < t)
    (hguard : 1 ≤ r ∨ 2 ≤ t) (hdeg : ∀ v : V, G.degree v ≤ r - 1) : G.cliqueFinset t = ∅ := by
  ext T
  simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
  intro hT
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [hT.card_eq]; omega : 0 < #T)
  have hsub : T.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
    rcases mem_erase.mp hw with ⟨hwv, hwT⟩
    exact (G.mem_neighborFinset v w).mpr (hT.isClique hv hwT hwv.symm)
  have hle := card_le_card hsub
  rw [card_erase_of_mem hv, hT.card_eq, card_neighborFinset_eq_degree] at hle
  have hdv := hdeg v
  rcases hguard with hr1 | ht2 <;> omega

/-- **Corollary 5.4 (`cor:woodn`), degree-bound form**: for `1 ≤ t`, `1 ≤ r`, and any finite graph
`G` with `∀ v, G.degree v ≤ r - 1`, `G.copyCount K_t ≤ (Fintype.card V / r) * r.choose t`. -/
theorem copyCount_top_le_of_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r t : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hdeg : ∀ v : V, G.degree v ≤ r - 1) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [G.copyCount_top_fin_one, Nat.choose_one_right, div_mul_cancel₀ _ hr_pos.ne']
  · by_cases htr : t ≤ r
    · rw [G.copyCount_top_eq_card_cliqueFinset t]
      have hch_pos : (0 : ℝ) < ((r - 1).choose (t - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hlow : ∀ T ∈ G.cliqueFinset t, 1 / ((r - 1).choose (t - 1) : ℝ) ≤
          1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) := fun T hT ↦ by
        have hsup_ge := sub_one_le_sup_degree_of_mem_cliqueFinset ht hT
        have hsup_le : T.sup (fun v ↦ G.degree v) ≤ r - 1 := Finset.sup_le fun v _ ↦ hdeg v
        have hpos : (0 : ℝ) < ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hsup_ge)
        exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (Nat.choose_le_choose _ hsup_le))
      have hsum : (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ) ≤
          (Fintype.card V : ℝ) / (t : ℝ) := by
        calc (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ)
            = ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 1).choose (t - 1) : ℝ)) := by
              rw [sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ T ∈ G.cliqueFinset t,
                1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) := sum_le_sum hlow
          _ ≤ (Fintype.card V : ℝ) / (t : ℝ) :=
              sum_cliqueFinset_inv_choose_sup_degree_le G ht
      have hmul := (div_le_iff₀ hch_pos).mp hsum
      calc (#(G.cliqueFinset t) : ℝ)
          ≤ (Fintype.card V : ℝ) * (((r - 1).choose (t - 1) : ℝ) / (t : ℝ)) :=
            hmul.trans_eq (by ring)
        _ = ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
            rw [choose_pred_div_eq ht htr]; ring
    · push Not at htr
      rw [G.copyCount_top_eq_card_cliqueFinset t,
        cliqueFinset_eq_empty_of_degree_le_lt ht htr (.inl hr) hdeg, card_empty, Nat.cast_zero]
      positivity

/-- **Corollary 5.4 (`cor:woodn`), `S_r`-free form**: for `1 ≤ t`, `1 ≤ r`, and any `S_r`-free
finite graph `G`, `G.copyCount K_t ≤ (Fintype.card V / r) * r.choose t`. -/
theorem copyCount_top_le_of_free_starGraph [Fintype V] (G : SimpleGraph V)
    {r t : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hG : (starGraph (0 : Fin (r + 1))).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  classical
  exact copyCount_top_le_of_degree_le G ht hr ((starGraph_free_iff_forall_degree_le G hr).mp hG)

/-- Generalized Turán corollary of `cor:woodn`: `ex(n, K_t, S_r) ≤ (n / r) * r.choose t` for
`1 ≤ t`, `1 ≤ r`. -/
theorem generalizedExtremalNumber_top_starGraph_le (n : ℕ) {r t : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin t)) (starGraph (0 : Fin (r + 1))) : ℝ) ≤
      ((n : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  have hbot : (starGraph (0 : Fin (r + 1))).Free (⊥ : SimpleGraph (Fin n)) := by
    rintro ⟨f⟩
    exact absurd (f.toHom.map_rel
      (starGraph_adj.mpr ⟨Fin.ne_of_val_ne (by simp :
        ((0 : Fin (r + 1)) : ℕ) ≠ ((⟨1, by omega⟩ : Fin (r + 1)) : ℕ)), Or.inl rfl⟩)) (by simp)
  obtain ⟨G, hG, hcc⟩ := exists_free_copyCount_eq_generalizedExtremalNumber
    (H := (⊤ : SimpleGraph (Fin t))) ⟨⊥, hbot⟩
  rw [← hcc]
  simpa [Fintype.card_fin] using copyCount_top_le_of_free_starGraph G ht hr hG

private lemma cast_choose_lt_div_mul_choose {a r t : ℕ} (ht : 3 ≤ t) (hta : t ≤ a) (har : a < r) :
    (a.choose t : ℝ) < ((a : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (((t - 1 : ℕ) : ℝ) - 1) ≤ ((a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast; linarith [show (t : ℝ) ≤ a by exact_mod_cast hta]
  have h2 : (((t - 1 : ℕ) : ℝ) - 1) ≤ ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; linarith [show (t : ℝ) ≤ r by exact_mod_cast (hta.trans har.le)]
  have hstrict : ((a - 1).choose (t - 1) : ℝ) < ((r - 1).choose (t - 1) : ℝ) := by
    rw [← genChoose_natCast, ← genChoose_natCast]
    exact strictMonoOn_genChoose (by omega : 1 ≤ t - 1) (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2)
      (by rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ r)]
          exact sub_lt_sub_right (by exact_mod_cast har) _)
  calc (a.choose t : ℝ)
      = (a : ℝ) * ((a.choose t : ℝ) / (a : ℝ)) := by field_simp
    _ = (a : ℝ) * (((a - 1).choose (t - 1) : ℝ) / (t : ℝ)) := by
        rw [choose_pred_div_eq (by omega) hta]
    _ < (a : ℝ) * (((r - 1).choose (t - 1) : ℝ) / (t : ℝ)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hstrict ht_pos) ha_pos
    _ = ((a : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
        rw [choose_pred_div_eq (by omega) (hta.trans har.le)]; ring

private lemma sum_card_connectedComponent_supp_eq [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
  simpa [Fintype.card_sigma] using
    (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm

private lemma card_cliqueFinset_induce_of_isClique {G : SimpleGraph V} {S : Set V} [Fintype S]
    [DecidableEq S] [DecidableRel (G.induce S).Adj] (hcl : G.IsClique S) (t : ℕ) :
    #((G.induce S).cliqueFinset t) = (Fintype.card S).choose t := by
  have heq : (G.induce S).cliqueFinset t = univ.powersetCard t := by
    ext T
    rw [mem_cliqueFinset_iff, mem_powersetCard, (G.induce S).isNClique_iff]
    exact ⟨fun h ↦ ⟨subset_univ T, h.2⟩, fun ⟨_, hc⟩ ↦
      ⟨fun a _ b _ hab ↦ hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab), hc⟩⟩
  rw [heq, card_powersetCard, card_univ]

private lemma card_supp_le_of_isClique_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hdeg : ∀ v : V, G.degree v ≤ r - 1)
    {C : G.ConnectedComponent} (hcl : G.IsClique C.supp) : C.supp.ncard ≤ r := by
  classical
  obtain ⟨v, hv⟩ := C.nonempty_supp
  have hsub : C.supp.toFinset.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
    rcases mem_erase.mp hw with ⟨hwv, hwC⟩
    exact (G.mem_neighborFinset v w).mpr (hcl hv (Set.mem_toFinset.mp hwC) hwv.symm)
  have hle := card_le_card hsub
  rw [card_erase_of_mem (Set.mem_toFinset.mpr hv), Set.toFinset_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, card_neighborFinset_eq_degree] at hle
  have hdv := hdeg v
  omega

/-- **Corollary 5.4 (`cor:woodn`), equality characterization (`3 ≤ t ≤ r`)**: for any graph `G`
with `∀ v, G.degree v ≤ r - 1`, `G.copyCount K_t = (n / r) * r.choose t` iff `r ∣ n` and `G` is
a disjoint union of copies of `K_r`. -/
theorem copyCount_top_eq_of_degree_le_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hdeg : ∀ v : V, G.degree v ≤ r - 1) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ↔
      r ∣ Fintype.card V ∧
        Nonempty (G ≃g cliqueUnion (fun _ : Fin (Fintype.card V / r) ↦ r)) := by
  classical
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hch_pos : (0 : ℝ) < ((r - 1).choose (t - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine (Iff.trans ?_ (nonempty_iso_cliqueUnion_const_iff G hr1).symm)
  refine ⟨fun heq C ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [G.copyCount_top_eq_card_cliqueFinset t] at heq
    have hlow : ∀ T ∈ G.cliqueFinset t, 1 / ((r - 1).choose (t - 1) : ℝ) ≤
        1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) := fun T hT ↦ by
      have hsup_ge := sub_one_le_sup_degree_of_mem_cliqueFinset (by omega : 1 ≤ t) hT
      have hpos : (0 : ℝ) < ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hsup_ge)
      exact one_div_le_one_div_of_le hpos
        (Nat.cast_le.mpr (Nat.choose_le_choose _ (Finset.sup_le fun v _ ↦ hdeg v)))
    have hconst : (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ) =
        ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 1).choose (t - 1) : ℝ)) := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hmid1 : ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 1).choose (t - 1) : ℝ)) ≤
        ∑ T ∈ G.cliqueFinset t, 1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) :=
      sum_le_sum hlow
    have hmid2 := sum_cliqueFinset_inv_choose_sup_degree_le G (by omega : 1 ≤ t) (t := t)
    have hend : (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) := by
      have hpred := choose_pred_div_eq (by omega : 1 ≤ t) htr
      rw [div_eq_iff hch_pos.ne', heq]
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp at hpred ⊢
      rw [show (t : ℝ) * (r.choose t : ℝ) * (Fintype.card V : ℝ) =
        ((t : ℝ) * (r.choose t : ℝ)) * (Fintype.card V : ℝ) by ring, ← hpred]
    have heq_sum : ∑ T ∈ G.cliqueFinset t,
        1 / ((T.sup fun v ↦ G.degree v).choose (t - 1) : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) := by linarith
    obtain ⟨k, ns, hns, ⟨φ⟩⟩ := (sum_cliqueFinset_inv_choose_sup_degree_eq_iff G ht).mp heq_sum
    have hcomp_all : ∀ D : G.ConnectedComponent, G.IsClique D.supp ∧ t ≤ D.supp.ncard :=
      (nonempty_iso_cliqueUnion_iff G).mp ⟨k, ns, hns, ⟨φ⟩⟩
    obtain ⟨hclC, hgeC⟩ := hcomp_all C
    refine ⟨hclC, le_antisymm (card_supp_le_of_isClique_degree_le hr1 hdeg hclC) ?_⟩
    by_contra! hlt_r
    have hterm_le : ∀ D : G.ConnectedComponent,
        (#((G.induce D.supp).cliqueFinset t) : ℝ) ≤
          ((Fintype.card D.supp : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := fun D ↦ by
      obtain ⟨hclD, hgeD⟩ := hcomp_all D
      have hfc : Fintype.card D.supp = D.supp.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hle_r := hfc ▸ card_supp_le_of_isClique_degree_le hr1 hdeg hclD
      rw [card_cliqueFinset_induce_of_isClique hclD t]
      rcases eq_or_lt_of_le hle_r with heq_r | hlt_r'
      · rw [heq_r, div_self hr_pos.ne', one_mul]
      · exact (cast_choose_lt_div_mul_choose ht (hfc ▸ hgeD) hlt_r').le
    have hterm_lt : (#((G.induce C.supp).cliqueFinset t) : ℝ) <
        ((Fintype.card C.supp : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
      have hfc : Fintype.card C.supp = C.supp.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [card_cliqueFinset_induce_of_isClique hclC t]
      exact cast_choose_lt_div_mul_choose ht (hfc ▸ hgeC) (hfc ▸ hlt_r)
    have hstrict := sum_lt_sum (fun D _ ↦ hterm_le D) ⟨C, mem_univ C, hterm_lt⟩
    rw [← Nat.cast_sum, ← G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ t)]
      at hstrict
    have hsum_v : ∑ D : G.ConnectedComponent,
        ((Fintype.card D.supp : ℝ) / (r : ℝ)) * (r.choose t : ℝ) =
        ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
      simp_rw [div_eq_mul_inv, mul_assoc, ← sum_mul, ← Nat.cast_sum,
        sum_card_connectedComponent_supp_eq G]
    linarith
  · rw [G.copyCount_top_eq_card_cliqueFinset t,
      G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ t)]
    have hterm_cl : ∀ D : G.ConnectedComponent,
        #((G.induce D.supp).cliqueFinset t) = r.choose t := fun D ↦ by
      obtain ⟨hclD, hcardD⟩ := hcomp D
      have hfc : Fintype.card D.supp = r := by
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [card_cliqueFinset_induce_of_isClique hclD t, hfc]
    have hcardV : Fintype.card V = Fintype.card G.ConnectedComponent * r := by
      rw [← sum_card_connectedComponent_supp_eq G]
      have hfc : ∀ D : G.ConnectedComponent, Fintype.card D.supp = r := fun D ↦ by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, (hcomp D).2]
      simp [hfc]
    simp only [hterm_cl, sum_const, card_univ, smul_eq_mul, Nat.cast_mul, hcardV]
    rw [mul_div_cancel_right₀ _ hr_pos.ne']

/-- **Corollary 5.4 (`cor:woodn`), `S_r`-free equality characterization (`3 ≤ t ≤ r`)**. -/
theorem copyCount_top_eq_of_free_starGraph_iff [Fintype V] (G : SimpleGraph V)
    {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r)
    (hG : (starGraph (0 : Fin (r + 1))).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ↔
      r ∣ Fintype.card V ∧
        Nonempty (G ≃g cliqueUnion (fun _ : Fin (Fintype.card V / r) ↦ r)) := by
  classical
  exact copyCount_top_eq_of_degree_le_iff G ht htr
    ((starGraph_free_iff_forall_degree_le G (by omega)).mp hG)

/-- Counterexample for `cor:woodn` equality when `r < t`: at `t = 3, r = 2`,
`G = (⊥ : SimpleGraph (Fin 2))` satisfies `S_2`-freeness, `2 ∣ 2`, and equality `0 = (2/2) * 0`,
yet is not isomorphic to `K_2`. -/
theorem bot_fin_two_woodn_lt_counterexample :
    (starGraph (0 : Fin 3)).Free (⊥ : SimpleGraph (Fin 2)) ∧
      2 ∣ Fintype.card (Fin 2) ∧
      ((⊥ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((Fintype.card (Fin 2) : ℝ) / (2 : ℝ)) * ((2 : ℕ).choose 3 : ℝ) ∧
      ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g
        cliqueUnion (fun _ : Fin (Fintype.card (Fin 2) / 2) ↦ 2)) := by
  have hfree : (starGraph (0 : Fin 3)).Free (⊥ : SimpleGraph (Fin 2)) := by
    rw [starGraph_free_iff_forall_degree_le _ (by omega)]; intro v; simp
  have hcc : ((⊥ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) = 0 := by
    rw [(⊥ : SimpleGraph (Fin 2)).copyCount_top_eq_card_cliqueFinset 3]
    have hemp : ((⊥ : SimpleGraph (Fin 2)).cliqueFinset 3) = ∅ := by decide
    rw [hemp, card_empty, Nat.cast_zero]
  refine ⟨hfree, by decide, by rw [hcc]; norm_num, fun ⟨e⟩ ↦ ?_⟩
  let u₀ : Σ _ : Fin (Fintype.card (Fin 2) / 2), Fin 2 := ⟨⟨0, by decide⟩, 0⟩
  let u₁ : Σ _ : Fin (Fintype.card (Fin 2) / 2), Fin 2 := ⟨⟨0, by decide⟩, 1⟩
  have hadj : (⊥ : SimpleGraph (Fin 2)).Adj (e.symm u₀) (e.symm u₁) :=
    e.symm.map_rel_iff.mpr (cliqueUnion_adj.mpr ⟨by decide, rfl⟩)
  simp at hadj

/-- Universal negation showing sharpness of `t ≤ r` in `copyCount_top_eq_of_free_starGraph_iff`. -/
theorem not_forall_copyCount_top_eq_woodn_of_lt :
    ¬ ∀ (n r t : ℕ) (G : SimpleGraph (Fin n)),
      3 ≤ t → 1 ≤ r → (starGraph (0 : Fin (r + 1))).Free G →
        ((G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
            ((Fintype.card (Fin n) : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ↔
          r ∣ Fintype.card (Fin n) ∧
            Nonempty (G ≃g cliqueUnion (fun _ : Fin (Fintype.card (Fin n) / r) ↦ r))) := by
  intro h
  obtain ⟨hfree, _, heq, hnot⟩ := bot_fin_two_woodn_lt_counterexample
  exact hnot ((h 2 2 3 ⊥ le_rfl (by omega) hfree).mp heq).2

/-- **Corollary 5.5 (`cor:woodm`), degree-bound form**: for `2 ≤ t` and any finite graph `G`
with `∀ v, G.degree v ≤ r - 1`, `G.copyCount K_t ≤ (#G.edgeFinset / r.choose 2) * r.choose t`. -/
theorem copyCount_top_le_edges_of_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r t : ℕ} (ht : 2 ≤ t) (hdeg : ∀ v : V, G.degree v ≤ r - 1) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
  classical
  by_cases htr : t ≤ r
  · rw [G.copyCount_top_eq_card_cliqueFinset t]
    have hch_pos : (0 : ℝ) < ((r - 2).choose (t - 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlow : ∀ T ∈ G.cliqueFinset t, 1 / ((r - 2).choose (t - 2) : ℝ) ≤
        1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) := fun T hT ↦ by
      have hsup_ge := sub_one_le_sup_degree_of_mem_cliqueFinset (by omega : 1 ≤ t) hT
      have hsup_le : T.sup (fun v ↦ G.degree v) ≤ r - 1 := Finset.sup_le fun v _ ↦ hdeg v
      have hpos : (0 : ℝ) < (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
    have hsum : (#(G.cliqueFinset t) : ℝ) / ((r - 2).choose (t - 2) : ℝ) ≤
        (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by
      calc (#(G.cliqueFinset t) : ℝ) / ((r - 2).choose (t - 2) : ℝ)
          = ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 2).choose (t - 2) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ T ∈ G.cliqueFinset t,
              1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) := sum_le_sum hlow
        _ ≤ (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) :=
            sum_cliqueFinset_inv_choose_sub_one_sup_degree_le G ht
    have hmul := (div_le_iff₀ hch_pos).mp hsum
    calc (#(G.cliqueFinset t) : ℝ)
        ≤ (#G.edgeFinset : ℝ) * (((r - 2).choose (t - 2) : ℝ) / (t.choose 2 : ℝ)) :=
          hmul.trans_eq (by ring)
      _ = ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
          rw [choose_sub_two_div_eq ht htr]; ring
  · push Not at htr
    rw [G.copyCount_top_eq_card_cliqueFinset t,
      cliqueFinset_eq_empty_of_degree_le_lt (by omega) htr (.inr ht) hdeg, card_empty,
      Nat.cast_zero]
    positivity

/-- **Corollary 5.5 (`cor:woodm`), `S_r`-free form**: for `2 ≤ t`, `1 ≤ r`, and any `S_r`-free
finite graph `G`, `G.copyCount K_t ≤ (#G.edgeFinset / r.choose 2) * r.choose t`. -/
theorem copyCount_top_le_edges_of_free_starGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hG : (starGraph (0 : Fin (r + 1))).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) :=
  copyCount_top_le_edges_of_degree_le G ht ((starGraph_free_iff_forall_degree_le G hr).mp hG)

/-- Generalized edge Turán corollary of `cor:woodm`:
`mex(m, K_t, S_r) ≤ (m / r.choose 2) * r.choose t` for `2 ≤ t`, `1 ≤ r`. -/
theorem generalizedEdgeExtremalNumber_top_starGraph_le (m : ℕ) {r t : ℕ} (ht : 2 ≤ t)
    (hr : 1 ≤ r) :
    (generalizedEdgeExtremalNumber m (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (r + 1))) : ℝ) ≤
      ((m : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
  rw [generalizedEdgeExtremalNumber_def]
  set S := {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m ∧
    (starGraph (0 : Fin (r + 1))).Free G ∧ G.copyCount (⊤ : SimpleGraph (Fin t)) = k}
  by_cases hne : S.Nonempty
  · have hH : ∀ w : Fin t, ∃ w', (⊤ : SimpleGraph (Fin t)).Adj w w' := fun w ↦
      if hw : w.val = 0 then ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, hw]⟩
      else ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, hw]⟩
    obtain ⟨n, G, hmG, hFG, hcc⟩ := Nat.sSup_mem (s := S) hne
      (bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj hH m
        (starGraph (0 : Fin (r + 1))))
    classical
    have hm_fin : #G.edgeFinset = m := by
      rw [← hmG, Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
    rw [← hcc, ← hm_fin]
    exact copyCount_top_le_edges_of_free_starGraph G ht hr hFG
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

private lemma cast_choose_lt_edge_div_mul_choose {a r t : ℕ} (ht : 3 ≤ t) (hta : t ≤ a)
    (har : a < r) :
    (a.choose t : ℝ) < ((a.choose 2 : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
  have ha2_pos : (0 : ℝ) < (a.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ht2_pos : (0 : ℝ) < (t.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 : (((t - 2 : ℕ) : ℝ) - 1) ≤ ((a - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_sub (by omega : 2 ≤ a)]
    push_cast; linarith [show (t : ℝ) ≤ a by exact_mod_cast hta]
  have h2 : (((t - 2 : ℕ) : ℝ) - 1) ≤ ((r - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_sub (by omega : 2 ≤ r)]
    push_cast; linarith [show (t : ℝ) ≤ r by exact_mod_cast (hta.trans har.le)]
  have hstrict : ((a - 2).choose (t - 2) : ℝ) < ((r - 2).choose (t - 2) : ℝ) := by
    rw [← genChoose_natCast, ← genChoose_natCast]
    exact strictMonoOn_genChoose (by omega : 1 ≤ t - 2) (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2)
      (by rw [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_sub (by omega : 2 ≤ r)]
          exact sub_lt_sub_right (by exact_mod_cast har) _)
  calc (a.choose t : ℝ)
      = (a.choose 2 : ℝ) * ((a.choose t : ℝ) / (a.choose 2 : ℝ)) := by field_simp
    _ = (a.choose 2 : ℝ) * (((a - 2).choose (t - 2) : ℝ) / (t.choose 2 : ℝ)) := by
        rw [choose_sub_two_div_eq (by omega) hta]
    _ < (a.choose 2 : ℝ) * (((r - 2).choose (t - 2) : ℝ) / (t.choose 2 : ℝ)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hstrict ht2_pos) ha2_pos
    _ = ((a.choose 2 : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
        rw [choose_sub_two_div_eq (by omega) (hta.trans har.le)]; ring

private lemma card_edgeFinset_eq_card_cliqueFinset_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #G.edgeFinset = #(G.cliqueFinset 2) := by
  rw [← G.copyCount_top_fin_two, G.copyCount_top_eq_card_cliqueFinset 2]

private lemma sum_card_edgeFinset_connectedComponent_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, #(G.induce C.supp).edgeFinset = #G.edgeFinset := by
  classical
  simp_rw [card_edgeFinset_eq_card_cliqueFinset_two]
  exact (G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ 2)).symm

/-- **Corollary 5.5 (`cor:woodm`), equality characterization (`3 ≤ t ≤ r`)**: for any graph `G`
with `∀ v, G.degree v ≤ r - 1`, `G.copyCount K_t = (#G.edgeFinset / r.choose 2) * r.choose t`
iff `r.choose 2 ∣ #G.edgeFinset` and `G` is a disjoint union of copies of `K_r` together with
isolated vertices. -/
theorem copyCount_top_eq_edges_of_degree_le_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r)
    (hdeg : ∀ v : V, G.degree v ≤ r - 1) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) ↔
      r.choose 2 ∣ #G.edgeFinset ∧ ∃ m₀ : ℕ, Nonempty
        (G ≃g (cliqueUnion (fun _ : Fin (#G.edgeFinset / r.choose 2) ↦ r) ⊕g
          (⊥ : SimpleGraph (Fin m₀)))) := by
  classical
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hr2 : 2 ≤ r := by omega
  have hr2_pos : (0 : ℝ) < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr2)
  have hch_pos : (0 : ℝ) < ((r - 2).choose (t - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine (Iff.trans ?_ (nonempty_iso_cliqueUnion_const_sum_bot_iff G hr2).symm)
  refine ⟨fun heq C ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [G.copyCount_top_eq_card_cliqueFinset t] at heq
    have hlow : ∀ T ∈ G.cliqueFinset t, 1 / ((r - 2).choose (t - 2) : ℝ) ≤
        1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) := fun T hT ↦ by
      have hsup_ge := sub_one_le_sup_degree_of_mem_cliqueFinset (by omega : 1 ≤ t) hT
      have hsup_le : T.sup (fun v ↦ G.degree v) ≤ r - 1 := Finset.sup_le fun v _ ↦ hdeg v
      have hpos : (0 : ℝ) < (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
    have hconst : (#(G.cliqueFinset t) : ℝ) / ((r - 2).choose (t - 2) : ℝ) =
        ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 2).choose (t - 2) : ℝ)) := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hmid1 : ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 2).choose (t - 2) : ℝ)) ≤
        ∑ T ∈ G.cliqueFinset t, 1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) :=
      sum_le_sum hlow
    have hmid2 := sum_cliqueFinset_inv_choose_sub_one_sup_degree_le G (by omega : 2 ≤ t) (t := t)
    have hend : (#(G.cliqueFinset t) : ℝ) / ((r - 2).choose (t - 2) : ℝ) =
        (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by
      have hsub := choose_sub_two_div_eq (by omega : 2 ≤ t) htr
      rw [div_eq_iff hch_pos.ne', heq]
      have ht2_pos : (0 : ℝ) < (t.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      field_simp at hsub ⊢
      rw [show (t.choose 2 : ℝ) * (r.choose t : ℝ) * (#G.edgeFinset : ℝ) =
        ((t.choose 2 : ℝ) * (r.choose t : ℝ)) * (#G.edgeFinset : ℝ) by ring, ← hsub]
    have heq_sum : ∑ T ∈ G.cliqueFinset t,
        1 / (((T.sup fun v ↦ G.degree v) - 1).choose (t - 2) : ℝ) =
        (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by linarith
    obtain ⟨k, m₀, ns, hns, ⟨φ⟩⟩ :=
      (sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_iff G ht).mp heq_sum
    have hcomp_all : ∀ D : G.ConnectedComponent,
        D.supp.ncard = 1 ∨ (G.IsClique D.supp ∧ t ≤ D.supp.ncard) :=
      (nonempty_iso_cliqueUnion_sum_bot_iff G).mp ⟨k, m₀, ns, hns, ⟨φ⟩⟩
    rcases hcomp_all C with h1 | ⟨hclC, hgeC⟩
    · exact Or.inl h1
    · right; refine ⟨hclC, le_antisymm (card_supp_le_of_isClique_degree_le (by omega) hdeg hclC) ?_⟩
      by_contra! hlt_r
      have hterm_le : ∀ D : G.ConnectedComponent,
          (#((G.induce D.supp).cliqueFinset t) : ℝ) ≤
            ((#(G.induce D.supp).edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) :=
          fun D ↦ by
        rcases hcomp_all D with hD1 | ⟨hclD, hgeD⟩
        · have hfc1 : Fintype.card D.supp = 1 := by
            rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hedge0 : #(G.induce D.supp).edgeFinset = 0 := by
            have := (G.induce D.supp).card_edgeFinset_le_card_choose_two
            rw [hfc1] at this; exact Nat.eq_zero_of_le_zero this
          have hcl0 : #((G.induce D.supp).cliqueFinset t) = 0 := by
            by_contra hne
            obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
            have hle := card_le_univ S
            rw [(mem_cliqueFinset_iff.mp hS).card_eq, hfc1] at hle; omega
          rw [hcl0, hedge0]; simp
        · have hfc : Fintype.card D.supp = D.supp.ncard := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hle_r := hfc ▸ card_supp_le_of_isClique_degree_le (by omega) hdeg hclD
          rw [card_cliqueFinset_induce_of_isClique hclD t, card_edgeFinset_eq_card_cliqueFinset_two,
            card_cliqueFinset_induce_of_isClique hclD 2]
          rcases eq_or_lt_of_le hle_r with heq_r | hlt_r'
          · rw [heq_r, div_self hr2_pos.ne', one_mul]
          · exact (cast_choose_lt_edge_div_mul_choose ht (hfc ▸ hgeD) hlt_r').le
      have hterm_lt : (#((G.induce C.supp).cliqueFinset t) : ℝ) <
          ((#(G.induce C.supp).edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
        have hfc : Fintype.card C.supp = C.supp.ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rw [card_cliqueFinset_induce_of_isClique hclC t, card_edgeFinset_eq_card_cliqueFinset_two,
          card_cliqueFinset_induce_of_isClique hclC 2]
        exact cast_choose_lt_edge_div_mul_choose ht (hfc ▸ hgeC) (hfc ▸ hlt_r)
      have hstrict := sum_lt_sum (fun D _ ↦ hterm_le D) ⟨C, mem_univ C, hterm_lt⟩
      rw [← Nat.cast_sum, ← G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ t)]
        at hstrict
      have hsum_e : ∑ D : G.ConnectedComponent,
          ((#(G.induce D.supp).edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) =
          ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
        simp_rw [div_eq_mul_inv, mul_assoc, ← sum_mul, ← Nat.cast_sum,
          sum_card_edgeFinset_connectedComponent_eq G]
      linarith
  · rw [G.copyCount_top_eq_card_cliqueFinset t,
      G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ t), Nat.cast_sum]
    have hsum_e : ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) =
        ∑ D : G.ConnectedComponent,
          ((#(G.induce D.supp).edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
      simp_rw [div_eq_mul_inv, mul_assoc, ← sum_mul, ← Nat.cast_sum,
        sum_card_edgeFinset_connectedComponent_eq G]
    rw [hsum_e]
    refine sum_congr rfl fun D _ ↦ ?_
    rcases hcomp D with h1 | ⟨hclD, hcardD⟩
    · have hfc1 : Fintype.card D.supp = 1 := by
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hedge0 : #(G.induce D.supp).edgeFinset = 0 := by
        have := (G.induce D.supp).card_edgeFinset_le_card_choose_two
        rw [hfc1] at this; exact Nat.eq_zero_of_le_zero this
      have hcl0 : #((G.induce D.supp).cliqueFinset t) = 0 := by
        by_contra hne
        obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hle := card_le_univ S
        rw [(mem_cliqueFinset_iff.mp hS).card_eq, hfc1] at hle; omega
      rw [hcl0, hedge0]; simp
    · have hfc : Fintype.card D.supp = r := by
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [card_cliqueFinset_induce_of_isClique hclD t, card_edgeFinset_eq_card_cliqueFinset_two,
        card_cliqueFinset_induce_of_isClique hclD 2, hfc, div_self hr2_pos.ne', one_mul]

/-- **Corollary 5.5 (`cor:woodm`), `S_r`-free equality characterization (`3 ≤ t ≤ r`)**. -/
theorem copyCount_top_eq_edges_of_free_starGraph_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r)
    (hG : (starGraph (0 : Fin (r + 1))).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) ↔
      r.choose 2 ∣ #G.edgeFinset ∧ ∃ m₀ : ℕ, Nonempty
        (G ≃g (cliqueUnion (fun _ : Fin (#G.edgeFinset / r.choose 2) ↦ r) ⊕g
          (⊥ : SimpleGraph (Fin m₀)))) :=
  copyCount_top_eq_edges_of_degree_le_iff G ht htr
    ((starGraph_free_iff_forall_degree_le G (by omega)).mp hG)

/-- First `r < t` counterexample for `cor:woodm`: at `t = 4, r = 3`, `K_2` (`1` edge) is
`S_3`-free and attains equality `0 = (1/3) * 0`, yet `¬ 3.choose 2 ∣ 1`. -/
theorem top_fin_two_woodm_lt_counterexample :
    (starGraph (0 : Fin 4)).Free (⊤ : SimpleGraph (Fin 2)) ∧
      #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) =
        ((#(⊤ : SimpleGraph (Fin 2)).edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ)) *
          ((3 : ℕ).choose 4 : ℝ) ∧
      ¬ (3 : ℕ).choose 2 ∣ #(⊤ : SimpleGraph (Fin 2)).edgeFinset := by
  have hfree : (starGraph (0 : Fin 4)).Free (⊤ : SimpleGraph (Fin 2)) := by
    rintro ⟨f⟩; have hle := Fintype.card_le_of_injective f f.injective; simp at hle
  have hedge : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  have hcc : ((⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) = 0 := by
    rw [(⊤ : SimpleGraph (Fin 2)).copyCount_top_eq_card_cliqueFinset 4]
    have hemp : ((⊤ : SimpleGraph (Fin 2)).cliqueFinset 4) = ∅ := by decide
    rw [hemp, card_empty, Nat.cast_zero]
  refine ⟨hfree, hedge, by rw [hcc, hedge]; norm_num, by rw [hedge]; decide⟩

private lemma not_sum_bot_reachable_inl_inr {α β : Type*} {G : SimpleGraph α} {a : α} {b : β} :
    ¬ (G ⊕g (⊥ : SimpleGraph β)).Reachable (.inl a) (.inr b) := by
  rintro ⟨p⟩
  have haux : ∀ {x y : α ⊕ β} (q : (G ⊕g (⊥ : SimpleGraph β)).Walk x y),
      (∃ a', x = .inl a') → ∃ a'', y = .inl a'' := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons u v w hadj _ ih =>
      rintro ⟨a', rfl⟩
      cases v with
      | inl v' => exact ih ⟨v', rfl⟩
      | inr _ => simp at hadj
  obtain ⟨_, h⟩ := haux p ⟨a, rfl⟩
  cases h

/-- Second `r < t` counterexample for `cor:woodm`: at `t = 4, r = 3`, `P_4` (`3` edges,
connected) is `S_3`-free, satisfies `3.choose 2 ∣ 3`, and attains equality `0 = (3/3) * 0`, yet
is not isomorphic to `K_3 ⊕g ⊥_{m₀}`. -/
theorem pathGraph_four_woodm_lt_counterexample :
    (starGraph (0 : Fin 4)).Free (pathGraph 4) ∧
      (3 : ℕ).choose 2 ∣ #(pathGraph 4).edgeFinset ∧
      ((pathGraph 4).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) =
        ((#(pathGraph 4).edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ)) *
          ((3 : ℕ).choose 4 : ℝ) ∧
      ¬ ∃ m₀ : ℕ, Nonempty (pathGraph 4 ≃g
        (cliqueUnion (fun _ : Fin (#(pathGraph 4).edgeFinset / (3 : ℕ).choose 2) ↦ 3) ⊕g
          (⊥ : SimpleGraph (Fin m₀)))) := by
  have hfree : (starGraph (0 : Fin 4)).Free (pathGraph 4) := by
    rw [starGraph_free_iff_forall_degree_le _ (by omega)]; decide
  have hedge : #(pathGraph 4).edgeFinset = 3 := by decide
  have hcc : ((pathGraph 4).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) = 0 := by
    rw [(pathGraph 4).copyCount_top_eq_card_cliqueFinset 4]
    have hemp : ((pathGraph 4).cliqueFinset 4) = ∅ := by decide
    rw [hemp, card_empty, Nat.cast_zero]
  refine ⟨hfree, by rw [hedge]; decide, by rw [hcc, hedge]; norm_num, fun ⟨m₀, ⟨e⟩⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin, Fintype.card_sum, card_cliqueUnion_verts, hedge] at hcard
  simp [sum_const, Fintype.card_fin] at hcard
  have hm₀ : m₀ = 1 := by omega
  subst hm₀
  have hconn : (pathGraph 4).Connected := Connected.mk fun u v ↦ by
    have hr0 : ∀ w : Fin 4, (pathGraph 4).Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact .rfl
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : (pathGraph 4).Adj 0 1)).trans
          (Adj.reachable (by decide : (pathGraph 4).Adj 1 2))
      · exact ((Adj.reachable (by decide : (pathGraph 4).Adj 0 1)).trans
          (Adj.reachable (by decide : (pathGraph 4).Adj 1 2))).trans
          (Adj.reachable (by decide : (pathGraph 4).Adj 2 3))
    exact (hr0 u).symm.trans (hr0 v)
  let x : (Σ _ : Fin (#(pathGraph 4).edgeFinset / (3 : ℕ).choose 2), Fin 3) ⊕ Fin 1 :=
    .inl ⟨⟨0, by rw [hedge]; decide⟩, 0⟩
  let y : (Σ _ : Fin (#(pathGraph 4).edgeFinset / (3 : ℕ).choose 2), Fin 3) ⊕ Fin 1 := .inr 0
  obtain ⟨p⟩ := hconn.preconnected (e.symm x) (e.symm y)
  have hreach : (cliqueUnion (fun _ : Fin (#(pathGraph 4).edgeFinset / (3 : ℕ).choose 2) ↦ 3) ⊕g
      (⊥ : SimpleGraph (Fin 1))).Reachable x y :=
    ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
  exact not_sum_bot_reachable_inl_inr hreach

/-- Universal negation showing sharpness of `t ≤ r` in
`copyCount_top_eq_edges_of_free_starGraph_iff`. -/
theorem not_forall_copyCount_top_eq_woodm_of_lt :
    ¬ ∀ (n r t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      3 ≤ t → 1 ≤ r → (starGraph (0 : Fin (r + 1))).Free G →
        ((G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
            ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) ↔
          r.choose 2 ∣ #G.edgeFinset ∧ ∃ m₀ : ℕ, Nonempty
            (G ≃g (cliqueUnion (fun _ : Fin (#G.edgeFinset / r.choose 2) ↦ r) ⊕g
              (⊥ : SimpleGraph (Fin m₀))))) := by
  intro h
  obtain ⟨hfree, _, heq, hnot⟩ := top_fin_two_woodm_lt_counterexample
  exact hnot ((h 2 3 4 ⊤ (by omega) (by omega) hfree).mp heq).1

/-! ### 3. Non-Vacuity Benchmark Witnesses -/

/-- Simultaneous benchmark witness on `2 K_3` (`6` vertices, `6` edges, `t = r = 3`): `2 K_3` is
`S_3`-free and attains equality in `cor:starcliquen`, `cor:starcliquem`, `cor:woodn`, and
`cor:woodm`. -/
theorem cliqueUnion_two_three_starCorollaries_witness :
    (starGraph (0 : Fin 4)).Free (cliqueUnion (fun _ : Fin 2 ↦ 3)) ∧
      #((cliqueUnion (fun _ : Fin 2 ↦ 3)).cliqueFinset 3) = 2 ∧
      ∑ T ∈ (cliqueUnion (fun _ : Fin 2 ↦ 3)).cliqueFinset 3,
          1 / ((T.sup fun v ↦ (cliqueUnion (fun _ : Fin 2 ↦ 3)).degree v).choose (3 - 1) : ℝ) =
        (Fintype.card (Σ _ : Fin 2, Fin 3) : ℝ) / (3 : ℝ) ∧
      ∑ T ∈ (cliqueUnion (fun _ : Fin 2 ↦ 3)).cliqueFinset 3,
          1 / (((T.sup fun v ↦ (cliqueUnion (fun _ : Fin 2 ↦ 3)).degree v) - 1).choose
            (3 - 2) : ℝ) =
        (#(cliqueUnion (fun _ : Fin 2 ↦ 3)).edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ) ∧
      ((cliqueUnion (fun _ : Fin 2 ↦ 3)).copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((Fintype.card (Σ _ : Fin 2, Fin 3) : ℝ) / (3 : ℝ)) * ((3 : ℕ).choose 3 : ℝ) ∧
      ((cliqueUnion (fun _ : Fin 2 ↦ 3)).copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        (#(cliqueUnion (fun _ : Fin 2 ↦ 3)).edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ) *
          ((3 : ℕ).choose 3 : ℝ) := by
  have hcardV : Fintype.card (Σ _ : Fin 2, Fin 3) = 6 := by decide
  have hedge : #(cliqueUnion (fun _ : Fin 2 ↦ 3)).edgeFinset = 6 := by
    rw [card_edgeFinset_cliqueUnion]; decide
  have hfree : (starGraph (0 : Fin 4)).Free (cliqueUnion (fun _ : Fin 2 ↦ 3)) := by
    rw [starGraph_free_iff_forall_degree_le _ (by omega)]
    intro v; rw [degree_cliqueUnion]
  have heq_n := (sum_cliqueFinset_inv_choose_sup_degree_eq_iff
    (cliqueUnion (fun _ : Fin 2 ↦ 3)) le_rfl).mpr
    ⟨2, fun _ ↦ 3, fun _ ↦ le_rfl, ⟨Iso.refl⟩⟩
  have heq_m := (sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_iff
    (cliqueUnion (fun _ : Fin 2 ↦ 3)) le_rfl).mpr
    ⟨2, 0, fun _ ↦ 3, fun _ ↦ le_rfl,
      ⟨{ toEquiv := (Equiv.sumEmpty _ (Fin 0)).symm, map_rel_iff' := fun {_ _} ↦ by simp }⟩⟩
  have heq_wn := (copyCount_top_eq_of_free_starGraph_iff
    (cliqueUnion (fun _ : Fin 2 ↦ 3)) le_rfl le_rfl hfree).mpr
    ⟨by rw [hcardV]; decide, by
      rw [show Fintype.card (Σ _ : Fin 2, Fin 3) / 3 = 2 by rw [hcardV]]
      exact ⟨Iso.refl⟩⟩
  have heq_wm := (copyCount_top_eq_edges_of_free_starGraph_iff
    (cliqueUnion (fun _ : Fin 2 ↦ 3)) le_rfl le_rfl hfree).mpr
    ⟨by rw [hedge]; decide, 0, by
      rw [show #(cliqueUnion (fun _ : Fin 2 ↦ 3)).edgeFinset / (3 : ℕ).choose 2 = 2 by
        rw [hedge]; decide]
      exact ⟨{ toEquiv := (Equiv.sumEmpty _ (Fin 0)).symm, map_rel_iff' := fun {_ _} ↦ by simp }⟩⟩
  have hcl : #((cliqueUnion (fun _ : Fin 2 ↦ 3)).cliqueFinset 3) = 2 := by
    rw [← (cliqueUnion (fun _ : Fin 2 ↦ 3)).copyCount_top_eq_card_cliqueFinset 3]
    have hr : ((cliqueUnion (fun _ : Fin 2 ↦ 3)).copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((2 : ℕ) : ℝ) := by
      rw [heq_wn, hcardV]; norm_num
    exact_mod_cast hr
  exact ⟨hfree, hcl, heq_n, heq_m, heq_wn, heq_wm⟩

/-- Isolated-vertex equality witness on `2 K_3 ⊕g K_1` (`t = r = 3`): attains equality in
`cor:starcliquem` and `cor:woodm`. -/
theorem cliqueUnion_two_three_sum_bot_one_woodm_witness :
    (starGraph (0 : Fin 4)).Free
        (cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))) ∧
      #(cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).edgeFinset = 6 ∧
      ∑ T ∈ (cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).cliqueFinset 3,
          1 / (((T.sup fun v ↦
            (cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).degree v) - 1).choose
              (3 - 2) : ℝ) =
        (#(cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).edgeFinset : ℝ) /
          ((3 : ℕ).choose 2 : ℝ) ∧
      ((cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).copyCount
          (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        (#(cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).edgeFinset : ℝ) /
          ((3 : ℕ).choose 2 : ℝ) * ((3 : ℕ).choose 3 : ℝ) := by
  have hedge : #(cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).edgeFinset = 6 := by
    rw [card_edgeFinset_sum, card_edgeFinset_cliqueUnion]; decide
  have hfree : (starGraph (0 : Fin 4)).Free
      (cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))) := by
    rw [starGraph_free_iff_forall_degree_le _ (by omega)]
    rintro (v | v)
    · rw [degree_sum_inl, degree_cliqueUnion]
    · rw [degree_sum_inr]; simp
  have heq_m := (sum_cliqueFinset_inv_choose_sub_one_sup_degree_eq_iff
    (cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))) le_rfl).mpr
    ⟨2, 1, fun _ ↦ 3, fun _ ↦ le_rfl, ⟨Iso.refl⟩⟩
  have heq_wm := (copyCount_top_eq_edges_of_free_starGraph_iff
    (cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))) le_rfl le_rfl hfree).mpr
    ⟨by rw [hedge]; decide, 1, by
      rw [show #(cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))).edgeFinset /
        (3 : ℕ).choose 2 = 2 by rw [hedge]; decide]
      exact ⟨Iso.refl⟩⟩
  refine ⟨hfree, hedge, ?_, heq_wm⟩
  convert heq_m

end WoodCorollaries

end Papers.arxiv_2301_05678
