module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Dhannya, N. S. Narayanaswamy, K. K.
   Nisha, "Exactly Hittable Interval Graphs", arXiv:2301.00387,
   https://arxiv.org/abs/2301.00387, DOI: https://doi.org/10.46298/dmtcs.10762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00387.CanonicalEquiv

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Range

/-!
# Forbidden Necessary Condition, Section 3 True Lemmas, `isEHIG`, and Theorem 3 (`arXiv:2301.00387`)

This module formalizes all true results from Section 3, Section 3.1, Section 3.2, and Theorem 3 of
S. M. Dhannya, N. S. Narayanaswamy, and K. K. Nisha, *Exactly Hittable Interval Graphs*
(`arXiv:2301.00387`):

* **Lemma (`lem:necFbIntGraph`, `main.tex:261-266`)**: Every graph containing a forbidden
  structure from $\mathcal{F}$ as an induced subgraph admits no ordered clique partition
  (`not_hasOrderedCliquePartition_of_containsForbiddenStructure`), hence is not an `EHIG`
  (`lem_necFbIntGraph`) and admits no exactly hittable linear-order interval representation
  (`not_linearOrder_eh_of_containsForbiddenStructure`).
* **Observation (`obs:lastclique`, `main.tex:275-282`)**: For any vertex `v` in an interval graph
  with clique ordering `Q`, both `rightCliqueIdx hQ v` (`obs_lastclique`) and
  `leftCliqueIdx hQ v` (`obs_firstclique`) belong to every (minimum) maximal-clique cover of
  `N[v]`.
* **Observation (`obs:minCCindSet`, `main.tex:378-380`)**: Every clique in a minimum clique cover
  contains a vertex unique to that clique (`obs_minCliqueCover_unique_vertex`, and
  `minMaximalCliqueCoverOf_unique_vertex` for `C(N[v])`).
* **Lemma (`lem:forbonefour`, `main.tex:386-393`)**: In any $\mathcal{F}$-free finite interval
  graph, every vertex `v` satisfies `|C(N[v])| ≤ 3` (`lem_closedNeighborhood_cliqueCover_le_three`).
* **Observation (`obs:ccatleast2`, `main.tex:442-452`)**: Every vertex belonging to at least two
  maximal cliques satisfies `|C(N[v])| ≥ 2` (`obs_cliqueCover_ge_two_of_lt`).
* **Section 3.1 Recognition Algorithm `isEHIG` (`sec:algoEHIG`, `main.tex:628-640`)**:
  A computable exact hitting set decider `decideExactHittingSet` on any discrete interval model
  (equivalently testing MMSC optimum `1`, `isExactlyHittable_iff_hasMMSCBound_one`), combined
  with `canonicalIntervalModel` and Theorem 2 (`thm_ehig_iff_canonical_eh`) to yield the verified
  recognition algorithm `isEHIG` (`lem_isEHIG_iff`).
* **Lemma (`lem:PropEH`, `main.tex:644-652`) and Theorem 3 (`thm:Hierarchy`, `main.tex:128-130`)**:
  Strict containment hierarchy `Proper Interval Graphs ⊊ EHIG ⊊ Interval Graphs`
  (`properIntervalGraph_is_ehig`, `lem_proper_strictly_contained_ehig`, `thm_hierarchy`),
  witnessed by `K_{1,3}` (`starGraph 3`, Figure 5) and `K_{1,4}` (`starGraph 4`, Figure 1(i)).
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

/-! ### 1. Forbidden Structures Prevent Exact Hittability (`lem:necFbIntGraph`) -/

section ForbiddenNecessary

variable {V : Type*} {G : SimpleGraph V}

/-- Along any embedded path `p : pathGraph k ↪g H`, an ordered clique partition changes by at most
`1` per step, so `|part (p i) - part (p j)| ≤ |i - j|`. -/
private lemma orderedCliquePartition_path_lip {W : Type*} {H : SimpleGraph W} {m k : ℕ}
    (P : OrderedCliquePartition H m) (p : pathGraph k ↪g H) :
    ∀ {i j : Fin k}, (i : ℕ) ≤ (j : ℕ) →
      (P.part (p i) : ℕ) ≤ (P.part (p j) : ℕ) + ((j : ℕ) - (i : ℕ)) ∧
      (P.part (p j) : ℕ) ≤ (P.part (p i) : ℕ) + ((j : ℕ) - (i : ℕ)) := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have haux : ∀ d (a : ℕ) (ha : a + d < k),
      (P.part (p ⟨a, by omega⟩) : ℕ) ≤ (P.part (p ⟨a + d, ha⟩) : ℕ) + d ∧
      (P.part (p ⟨a + d, ha⟩) : ℕ) ≤ (P.part (p ⟨a, by omega⟩) : ℕ) + d := by
    intro d
    induction d with
    | zero => intro a ha; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ r ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a (by omega)
      have hadj_path : (pathGraph k).Adj ⟨a + r, by omega⟩ ⟨a + r + 1, ha⟩ := by
        rw [pathGraph_adj]; left; rfl
      have hadj_H : H.Adj (p ⟨a + r, by omega⟩) (p ⟨a + r + 1, ha⟩) :=
        p.map_rel_iff.mpr hadj_path
      have hs1 := P.dist_le_one hadj_H
      have hs2 := P.dist_le_one hadj_H.symm
      have heq : (⟨a + (r + 1), ha⟩ : Fin k) = ⟨a + r + 1, ha⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
      omega
  have hj_eq : j = ⟨(i : ℕ) + d, by have := j.isLt; omega⟩ := Fin.ext hd
  obtain ⟨h1, h2⟩ := haux d (i : ℕ) (by have := j.isLt; omega)
  rw [← hj_eq] at h1 h2
  have hd_eq : (j : ℕ) - (i : ℕ) = d := by omega
  rw [hd_eq]
  exact ⟨h1, h2⟩

/-- Any graph containing a forbidden structure from $\mathcal{F}$ admits no ordered clique
partition. -/
theorem not_hasOrderedCliquePartition_of_containsForbiddenStructure
    (hF : ContainsForbiddenStructure G) : ¬ HasOrderedCliquePartition G := by
  classical
  intro hP
  obtain ⟨m, ⟨P⟩⟩ := hasOrderedCliquePartition_iff.mp hP
  obtain ⟨S, hSF⟩ := containsForbiddenStructure_iff.mp hF
  obtain ⟨_, k, hk, p, X, hXind, hXnbr, hXcard⟩ := inForbiddenFamily_iff.mp hSF
  let PS : OrderedCliquePartition (G.induce S) m :=
    { part := fun v ↦ P.part v.1
      adj_of_eq := fun u v hne hEq ↦ P.adj_of_eq (Subtype.coe_ne_coe.mpr hne) hEq
      dist_le_one := fun _ _ hadj ↦ P.dist_le_one hadj }
  have hU_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let a : ℕ := (Finset.univ : Finset (Fin k)).inf' hU_ne (fun i ↦ (PS.part (p i) : ℕ))
  let b : ℕ := (Finset.univ : Finset (Fin k)).sup' hU_ne (fun i ↦ (PS.part (p i) : ℕ))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hU_ne (fun i ↦ (PS.part (p i) : ℕ))
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hU_ne (fun i ↦ (PS.part (p i) : ℕ))
  have hb_le : b ≤ a + (k - 1) := by
    have ha_eq : a = (PS.part (p i₀) : ℕ) := hi₀
    have hb_eq : b = (PS.part (p j₀) : ℕ) := hj₀
    rw [ha_eq, hb_eq]
    rcases le_total (i₀ : ℕ) (j₀ : ℕ) with hle | hle
    · have hlip := (orderedCliquePartition_path_lip PS p hle).2
      have := j₀.isLt; omega
    · have hlip := (orderedCliquePartition_path_lip PS p hle).1
      have := i₀.isLt; omega
  -- Every `x ∈ X` has `PS.part x ∈ [a - 1, b + 1] ⊆ [a - 1, a + k]`, giving `≤ k + 2` values.
  have hx_range : ∀ x ∈ X, a ≤ (PS.part x : ℕ) + 1 ∧ (PS.part x : ℕ) + 1 - a < k + 2 := by
    intro x hx
    obtain ⟨_, v, ⟨i, rfl⟩, hadj⟩ := mem_openNeighborhoodSet_iff.mp (hXnbr x hx)
    have h1 := PS.dist_le_one hadj
    have h2 := PS.dist_le_one hadj.symm
    have hia : a ≤ (PS.part (p i) : ℕ) :=
      Finset.inf'_le (f := fun j ↦ (PS.part (p j) : ℕ)) (Finset.mem_univ i)
    have hib : (PS.part (p i) : ℕ) ≤ b :=
      Finset.le_sup' (f := fun j ↦ (PS.part (p j) : ℕ)) (Finset.mem_univ i)
    omega
  let f : X → Fin (k + 2) := fun x ↦ ⟨(PS.part x.1 : ℕ) + 1 - a, (hx_range x.1 x.2).2⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : (PS.part x.1 : ℕ) + 1 - a = (PS.part y.1 : ℕ) + 1 - a := congrArg Fin.val hxy
    have hx1 := (hx_range x.1 x.2).1
    have hy1 := (hx_range y.1 y.2).1
    have hpart_eq : PS.part x.1 = PS.part y.1 := Fin.ext (by omega)
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    exact hXind x.2 y.2 hne' (PS.adj_of_eq hne' hpart_eq)
  have hle_card : Fintype.card X ≤ Fintype.card (Fin (k + 2)) :=
    Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_fin] at hle_card
  omega

/-- General linear-order strengthening of `lem:necFbIntGraph`: no finite graph containing a
forbidden structure from $\mathcal{F}$ admits an exactly hittable interval representation over
*any* linear order `T`. -/
theorem not_linearOrder_eh_of_containsForbiddenStructure [Finite V]
    (hF : ContainsForbiddenStructure G) {T : Type*} [LinearOrder T]
    (M : LinearOrderIntervalModel G T) : ¬ FamilyIsExactlyHittable M.interval := by
  intro hEH
  obtain ⟨S, hS⟩ := familyIsExactlyHittable_iff.mp hEH
  exact not_hasOrderedCliquePartition_of_containsForbiddenStructure hF
    (hasOrderedCliquePartition_of_linearOrderIntervalModel M S hS)

/-- **Lemma (`lem:necFbIntGraph`, `main.tex:261-266`)**: If an interval graph `G` contains a
forbidden structure `F ∈ ℱ` as an induced subgraph, then `G` is not an Exactly Hittable Interval
Graph. -/
theorem lem_necFbIntGraph [Finite V] (hInt : IsIntervalGraph G)
    (hF : ContainsForbiddenStructure G) : ¬ IsExactlyHittableIntervalGraph G := fun hEH ↦
  not_hasOrderedCliquePartition_of_containsForbiddenStructure hF
    ((ehig_iff_hasOrderedCliquePartition hInt).mp hEH)

end ForbiddenNecessary

/-! ### 2. True Section 3 Observations and Lemmas (`obs:lastclique`, `obs:minCCindSet`,
`lem:forbonefour`, `obs:ccatleast2`) -/

section SectionThreeTrueResults

variable {V : Type*} {G : SimpleGraph V}

/-- Every maximal-clique cover of `N[v]` contains `rightCliqueIdx hQ v`. -/
theorem rightCliqueIdx_mem_of_isMaximalCliqueCoverOf [Finite V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) {I : Finset (Fin t)}
    (hI : IsMaximalCliqueCoverOf Q (closedNeighborhoodSet G v) I) :
    rightCliqueIdx hQ v ∈ I := by
  obtain ⟨hsub, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hI
  by_contra hnot
  let j := rightCliqueIdx hQ v
  have hmem_v : v ∈ Q j := rightCliqueIdx_mem hQ v
  by_cases hij : leftCliqueIdx hQ v = j
  · obtain ⟨k, hkI, hvk⟩ := Set.mem_iUnion₂.mp (hcov (self_mem_closedNeighborhoodSet G v))
    have hle1 : leftCliqueIdx hQ v ≤ k := leftCliqueIdx_le_of_mem hQ hvk
    have hle2 : k ≤ j := le_rightCliqueIdx_of_mem hQ hvk
    have hk_eq : k = j := le_antisymm hle2 (hij ▸ hle1)
    exact hnot (by change j ∈ I; rw [← hk_eq]; exact hkI)
  · have hlt : leftCliqueIdx hQ v < j :=
      lt_of_le_of_ne (leftCliqueIdx_le_rightCliqueIdx hQ v) hij
    have hj_pos : 0 < (j : ℕ) := by have := (leftCliqueIdx hQ v).isLt; omega
    let jm : Fin t := ⟨(j : ℕ) - 1, by omega⟩
    have hjm_lt : jm < j := by change (j : ℕ) - 1 < (j : ℕ); omega
    have hex_u : ∃ u ∈ Q j, u ∉ Q jm := by
      by_contra hall
      push Not at hall
      have hEq : Q j = Q jm := (hQ.maximal j).eq_of_le (hQ.isClique jm) hall
      exact hjm_lt.ne' (hQ.injective hEq)
    obtain ⟨u, huj, hunot⟩ := hex_u
    have hu_nbr : u ∈ closedNeighborhoodSet G v := by
      rw [mem_closedNeighborhoodSet_iff]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hQ.isClique j hmem_v huj (Ne.symm huv))
    obtain ⟨k, hkI, huk⟩ := Set.mem_iUnion₂.mp (hcov hu_nbr)
    have hvk : v ∈ Q k := (clique_subset_closedNeighborhood_iff hQ).mp (hsub k hkI)
    have hk_lt : k < j := lt_of_le_of_ne (le_rightCliqueIdx_of_mem hQ hvk)
      (fun h ↦ hnot (by change j ∈ I; rw [← h]; exact hkI))
    have hk_le_jm : k ≤ jm := by
      change (k : ℕ) ≤ (j : ℕ) - 1
      have : (k : ℕ) < (j : ℕ) := hk_lt
      omega
    exact hunot (hQ.consecutive u hk_le_jm hjm_lt.le huk huj)

/-- Symmetric counterpart of `obs:lastclique`: every maximal-clique cover of `N[v]` contains
`leftCliqueIdx hQ v`. -/
theorem leftCliqueIdx_mem_of_isMaximalCliqueCoverOf [Finite V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) {I : Finset (Fin t)}
    (hI : IsMaximalCliqueCoverOf Q (closedNeighborhoodSet G v) I) :
    leftCliqueIdx hQ v ∈ I := by
  obtain ⟨hsub, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hI
  by_contra hnot
  let i := leftCliqueIdx hQ v
  have hmem_v : v ∈ Q i := leftCliqueIdx_mem hQ v
  by_cases hij : i = rightCliqueIdx hQ v
  · obtain ⟨k, hkI, hvk⟩ := Set.mem_iUnion₂.mp (hcov (self_mem_closedNeighborhoodSet G v))
    have hle1 : i ≤ k := leftCliqueIdx_le_of_mem hQ hvk
    have hle2 : k ≤ rightCliqueIdx hQ v := le_rightCliqueIdx_of_mem hQ hvk
    have hk_eq : k = i := le_antisymm (hij ▸ hle2) hle1
    exact hnot (by change i ∈ I; rw [← hk_eq]; exact hkI)
  · have hlt : i < rightCliqueIdx hQ v :=
      lt_of_le_of_ne (leftCliqueIdx_le_rightCliqueIdx hQ v) hij
    have hi1_lt : (i : ℕ) + 1 < t := by have := (rightCliqueIdx hQ v).isLt; omega
    let ip : Fin t := ⟨(i : ℕ) + 1, hi1_lt⟩
    have hi_lt_ip : i < ip := by change (i : ℕ) < (i : ℕ) + 1; omega
    have hex_u : ∃ u ∈ Q i, u ∉ Q ip := by
      by_contra hall
      push Not at hall
      have hEq : Q i = Q ip := (hQ.maximal i).eq_of_le (hQ.isClique ip) hall
      exact hi_lt_ip.ne (hQ.injective hEq)
    obtain ⟨u, hui, hunot⟩ := hex_u
    have hu_nbr : u ∈ closedNeighborhoodSet G v := by
      rw [mem_closedNeighborhoodSet_iff]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hQ.isClique i hmem_v hui (Ne.symm huv))
    obtain ⟨k, hkI, huk⟩ := Set.mem_iUnion₂.mp (hcov hu_nbr)
    have hvk : v ∈ Q k := (clique_subset_closedNeighborhood_iff hQ).mp (hsub k hkI)
    have hi_lt_k : i < k := lt_of_le_of_ne (leftCliqueIdx_le_of_mem hQ hvk)
      (fun h ↦ hnot (by change i ∈ I; rw [h]; exact hkI))
    have hip_le_k : ip ≤ k := by
      change (i : ℕ) + 1 ≤ (k : ℕ)
      have : (i : ℕ) < (k : ℕ) := hi_lt_k
      omega
    exact hunot (hQ.consecutive u hi_lt_ip.le hip_le_k hui huk)

/-- **Observation (`obs:lastclique`, `main.tex:275-282`)**: If `Q_i, ..., Q_j` are the maximal
cliques containing vertex `v`, then `Q_j ∈ C(N[v])` for any minimum maximal-clique cover
`C(N[v])` of `N[v]`. -/
theorem obs_lastclique [Finite V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) {I : Finset (Fin t)}
    (hI : IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v) I) :
    rightCliqueIdx hQ v ∈ I :=
  rightCliqueIdx_mem_of_isMaximalCliqueCoverOf hQ v
    (isMinMaximalCliqueCoverOf_iff.mp hI).1

/-- **Observation (`obs:ccatleast2`, `main.tex:442-452`)**: Every vertex `v` belonging to at least
two maximal cliques (in particular, every non-final vertex of a progressing path `P`) satisfies
`|C(N[v])| ≥ 2`. -/
theorem obs_cliqueCover_ge_two_of_lt [Finite V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) (hlt : leftCliqueIdx hQ v < rightCliqueIdx hQ v)
    {I : Finset (Fin t)} (hI : IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v) I) :
    2 ≤ I.card := by
  have hcov := (isMinMaximalCliqueCoverOf_iff.mp hI).1
  have h1 := leftCliqueIdx_mem_of_isMaximalCliqueCoverOf hQ v hcov
  have h2 := rightCliqueIdx_mem_of_isMaximalCliqueCoverOf hQ v hcov
  have hsub : ({leftCliqueIdx hQ v, rightCliqueIdx hQ v} : Finset (Fin t)) ⊆ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hlt.ne] at hcard

/-- **Observation (`obs:minCCindSet`, `main.tex:378-380`)**: For every clique `C` in a minimum
clique cover `K` of a graph `G` (in particular, any perfect graph), there exists a vertex `u ∈ C`
that does not belong to any other clique in `K`. -/
theorem obs_minCliqueCover_unique_vertex {K : Finset (Set V)} (hK : IsMinCliqueCover G K)
    {C : Set V} (hC : C ∈ K) : ∃ u ∈ C, ∀ C' ∈ K, u ∈ C' → C' = C := by
  classical
  obtain ⟨hcov, hmin⟩ := isMinCliqueCover_iff.mp hK
  obtain ⟨hcl, hcover⟩ := isCliqueCover_iff.mp hcov
  by_contra hnot
  push Not at hnot
  let K' : Finset (Set V) := K.erase C
  have hcov' : IsCliqueCover G K' := by
    rw [isCliqueCover_iff]
    refine ⟨fun D hD ↦ hcl D (Finset.mem_of_mem_erase hD), fun v ↦ ?_⟩
    obtain ⟨D, hDK, hvD⟩ := hcover v
    by_cases hDC : D = C
    · subst hDC
      obtain ⟨C', hC'K, hvC', hC'ne⟩ := hnot v hvD
      exact ⟨C', Finset.mem_erase.mpr ⟨hC'ne, hC'K⟩, hvC'⟩
    · exact ⟨D, Finset.mem_erase.mpr ⟨hDC, hDK⟩, hvD⟩
  have hle := hmin K' hcov'
  have hlt : K'.card < K.card := Finset.card_erase_lt_of_mem hC
  omega

/-- Neighborhood analogue of `obs:minCCindSet`: every clique in a minimum maximal-clique cover
`C(S)` contains a vertex of `S` unique to that clique. -/
theorem minMaximalCliqueCoverOf_unique_vertex {t : ℕ} {Q : Fin t → Set V} {S : Set V}
    {I : Finset (Fin t)} (hI : IsMinMaximalCliqueCoverOf Q S I) {k : Fin t} (hk : k ∈ I) :
    ∃ u ∈ S, u ∈ Q k ∧ ∀ k' ∈ I, u ∈ Q k' → k' = k := by
  classical
  obtain ⟨hcov, hmin⟩ := isMinMaximalCliqueCoverOf_iff.mp hI
  obtain ⟨hsub, hcover⟩ := isMaximalCliqueCoverOf_iff.mp hcov
  by_contra hnot
  push Not at hnot
  let I' : Finset (Fin t) := I.erase k
  have hcov' : IsMaximalCliqueCoverOf Q S I' := by
    rw [isMaximalCliqueCoverOf_iff]
    refine ⟨fun j hj ↦ hsub j (Finset.mem_of_mem_erase hj), fun u hu ↦ ?_⟩
    obtain ⟨j, hjI, huj⟩ := Set.mem_iUnion₂.mp (hcover hu)
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨k', hk'I, huk', hk'ne⟩ := hnot u hu huj
      exact Set.mem_iUnion₂.mpr ⟨k', Finset.mem_erase.mpr ⟨hk'ne, hk'I⟩, huk'⟩
    · exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, hjI⟩, huj⟩
  have hle := hmin I' hcov'
  have hlt : I'.card < I.card := Finset.card_erase_lt_of_mem hk
  omega

/-- Greedy interval clique-cover / independent-set duality on subsets of `N[v]`: any finite subset
`S ⊆ N[v]` admits an independent set `A ⊆ S` and a maximal-clique cover `I` of `S` inside `N[v]`
with `I.card ≤ A.card`. -/
private lemma exists_cover_le_indepSet_in_closedNbr [Finite V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) (S : Finset V)
    (hS : ∀ w ∈ S, w ∈ closedNeighborhoodSet G v) :
    ∃ (A : Finset V) (I : Finset (Fin t)),
      A ⊆ S ∧ G.IsIndepSet (A : Set V) ∧
      (∀ k ∈ I, Q k ⊆ closedNeighborhoodSet G v) ∧
      (∀ w ∈ S, ∃ k ∈ I, w ∈ Q k) ∧
      I.card ≤ A.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, ∅, Finset.Subset.refl _, by simp, by simp, by simp, le_rfl⟩
    · obtain ⟨u, huS, hu_min⟩ := Finset.exists_mem_eq_inf' hSne (rightCliqueIdx hQ)
      let k : Fin t := min (rightCliqueIdx hQ u) (rightCliqueIdx hQ v)
      have hu_nbr : u ∈ closedNeighborhoodSet G v := hS u huS
      have huv_share : leftCliqueIdx hQ u ≤ rightCliqueIdx hQ v ∧
          leftCliqueIdx hQ v ≤ rightCliqueIdx hQ u := by
        rcases mem_closedNeighborhoodSet_iff.mp hu_nbr with rfl | hadj
        · exact ⟨leftCliqueIdx_le_rightCliqueIdx hQ u, leftCliqueIdx_le_rightCliqueIdx hQ u⟩
        · obtain ⟨r, hvr, hur⟩ := hQ.exists_mem_of_adj hadj
          exact ⟨(leftCliqueIdx_le_of_mem hQ hur).trans (le_rightCliqueIdx_of_mem hQ hvr),
            (leftCliqueIdx_le_of_mem hQ hvr).trans (le_rightCliqueIdx_of_mem hQ hur)⟩
      have huQk : u ∈ Q k := by
        rw [mem_clique_iff_between_endpoints hQ]
        exact ⟨le_min (leftCliqueIdx_le_rightCliqueIdx hQ u) huv_share.1, min_le_left _ _⟩
      have hvQk : v ∈ Q k := by
        rw [mem_clique_iff_between_endpoints hQ]
        exact ⟨le_min huv_share.2 (leftCliqueIdx_le_rightCliqueIdx hQ v), min_le_right _ _⟩
      let S' : Finset V := S.filter (fun w ↦ w ∉ Q k)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hu_not_S' : u ∉ S' := by simp [S', huQk]
      have hS'_lt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card ⟨hS'_sub, fun h ↦ hu_not_S' (h huS)⟩
      obtain ⟨A', I', hA'sub, hA'ind, hI'sub, hI'cov, hle'⟩ :=
        ih S'.card hS'_lt S' (fun w hw ↦ hS w (hS'_sub hw)) rfl
      have hu_disj : ∀ w ∈ S', u ≠ w ∧ ¬ G.Adj u w := by
        intro w hwS'
        have hwS : w ∈ S := (Finset.mem_filter.mp hwS').1
        have hwNot : w ∉ Q k := (Finset.mem_filter.mp hwS').2
        have hru_le_rw : rightCliqueIdx hQ u ≤ rightCliqueIdx hQ w := by
          rw [← hu_min]; exact Finset.inf'_le (f := rightCliqueIdx hQ) hwS
        have hk_le_rw : k ≤ rightCliqueIdx hQ w := (min_le_left _ _).trans hru_le_rw
        have hk_lt_lw : k < leftCliqueIdx hQ w := by
          by_contra hge
          push Not at hge
          exact hwNot ((mem_clique_iff_between_endpoints hQ).mpr ⟨hge, hk_le_rw⟩)
        have hlw_le_rv : leftCliqueIdx hQ w ≤ rightCliqueIdx hQ v := by
          rcases mem_closedNeighborhoodSet_iff.mp (hS w hwS) with rfl | hadj
          · exact leftCliqueIdx_le_rightCliqueIdx hQ w
          · obtain ⟨r, hvr, hwr⟩ := hQ.exists_mem_of_adj hadj
            exact (leftCliqueIdx_le_of_mem hQ hwr).trans (le_rightCliqueIdx_of_mem hQ hvr)
        have hru_lt_lw : rightCliqueIdx hQ u < leftCliqueIdx hQ w := by
          dsimp only [k] at hk_lt_lw
          rcases min_cases (rightCliqueIdx hQ u) (rightCliqueIdx hQ v) with ⟨hk_eq, _⟩ | ⟨hk_eq, _⟩
          · rwa [hk_eq] at hk_lt_lw
          · rw [hk_eq] at hk_lt_lw
            exact absurd (lt_of_lt_of_le hk_lt_lw hlw_le_rv) (lt_irrefl _)
        have hne : u ≠ w := fun h ↦ by
          subst h; exact not_lt_of_ge (leftCliqueIdx_le_rightCliqueIdx hQ u) hru_lt_lw
        refine ⟨hne, fun hadj ↦ ?_⟩
        obtain ⟨r, hur, hwr⟩ := hQ.exists_mem_of_adj hadj
        have h1 := le_rightCliqueIdx_of_mem hQ hur
        have h2 := leftCliqueIdx_le_of_mem hQ hwr
        exact not_lt_of_ge (h2.trans h1) hru_lt_lw
      refine ⟨insert u A', insert k I', ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset huS (hA'sub.trans hS'_sub)
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact absurd rfl hxy
        · exact (hu_disj y (hA'sub hy')).2
        · intro hadj; exact (hu_disj x (hA'sub hx')).2 hadj.symm
        · exact hA'ind hx' hy' hxy
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact (clique_subset_closedNeighborhood_iff hQ).mpr hvQk
        · exact hI'sub j hj'
      · intro w hwS
        by_cases hwQk : w ∈ Q k
        · exact ⟨k, Finset.mem_insert_self _ _, hwQk⟩
        · obtain ⟨j, hjI', hwj⟩ := hI'cov w (Finset.mem_filter.mpr ⟨hwS, hwQk⟩)
          exact ⟨j, Finset.mem_insert_of_mem hjI', hwj⟩
      · have hu_not_A' : u ∉ A' := fun h ↦ hu_not_S' (hA'sub h)
        rw [Finset.card_insert_of_notMem hu_not_A']
        exact (Finset.card_insert_le k I').trans (Nat.add_le_add_right hle' 1)

/-- **Lemma (`lem:forbonefour`, `main.tex:386-393`)**: In any finite $\mathcal{F}$-free interval
graph with maximal-clique ordering `Q`, every vertex `v` satisfies `|C(N[v])| ≤ 3`. -/
theorem lem_closedNeighborhood_cliqueCover_le_three [Finite V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (hFfree : ¬ ContainsForbiddenStructure G) (v : V)
    {I : Finset (Fin t)} (hI : IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v) I) :
    I.card ≤ 3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter (fun w ↦ w ∈ closedNeighborhoodSet G v)
  obtain ⟨A, I₀, hAsub, hAind, hI₀sub, hI₀cov, hI₀le⟩ :=
    exists_cover_le_indepSet_in_closedNbr hQ v S (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  have hI₀_isCov : IsMaximalCliqueCoverOf Q (closedNeighborhoodSet G v) I₀ :=
    isMaximalCliqueCoverOf_iff.mpr ⟨hI₀sub, fun w hw ↦ by
      obtain ⟨k, hkI, hwk⟩ := hI₀cov w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
      exact Set.mem_iUnion₂.mpr ⟨k, hkI, hwk⟩⟩
  have hI_le_A : I.card ≤ A.card :=
    ((isMinMaximalCliqueCoverOf_iff.mp hI).2 I₀ hI₀_isCov).trans hI₀le
  by_contra hgt
  have hA_ge4 : 4 ≤ A.card := by omega
  have hv_not_A : v ∉ A := by
    intro hvA
    have hA_sub_sing : A ⊆ {v} := by
      intro w hwA
      rw [Finset.mem_singleton]
      by_contra hne
      have hw_nbr : w ∈ closedNeighborhoodSet G v := (Finset.mem_filter.mp (hAsub hwA)).2
      rcases mem_closedNeighborhoodSet_iff.mp hw_nbr with rfl | hadj
      · exact hne rfl
      · exact hAind hvA hwA (Ne.symm hne) hadj
    have := Finset.card_le_card hA_sub_sing
    simp only [Finset.card_singleton] at this
    omega
  have hInt : IsIntervalGraph G := (isIntervalGraph_iff_exists_cliqueOrdering G).mpr ⟨t, Q, hQ⟩
  apply hFfree
  rw [containsForbiddenStructure_iff_of_isIntervalGraph hInt]
  let p : pathGraph 1 ↪g G :=
    { toFun := fun _ ↦ v
      inj' := fun a b _ ↦ Fin.ext (by omega)
      map_rel_iff' := fun {a b} ↦ by
        have ha : a = 0 := Fin.ext (by omega)
        have hb : b = 0 := Fin.ext (by omega)
        subst ha hb
        simp }
  refine ⟨1, le_rfl, p, A, hAind, fun w hwA ↦ ?_, by omega⟩
  rw [mem_openNeighborhoodSet_iff]
  have hw_ne : w ≠ v := fun h ↦ hv_not_A (h ▸ hwA)
  refine ⟨?_, v, ⟨0, rfl⟩, ?_⟩
  · rintro ⟨i, hi⟩
    exact hw_ne hi.symm
  · rcases mem_closedNeighborhoodSet_iff.mp (Finset.mem_filter.mp (hAsub hwA)).2 with h | hadj
    · exact absurd h hw_ne
    · exact hadj

end SectionThreeTrueResults

/-! ### 3. Section 3.1: Computable Recognition Algorithm `isEHIG` and MMSC Equivalence -/

section RecognitionAlgorithm

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Minimum Maximum Set Coverage (MMSC) feasibility at multiplicity bound `k` (`main.tex:630`):
an interval model admits a hitting set `S ⊆ Fin n` hitting every interval at least once and at
most `k` times. -/
def IntervalModel.HasMMSCBound (M : IntervalModel G n) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), ∀ v : V,
    1 ≤ (S.filter (fun x ↦ (M.interval v).left ≤ x ∧ x ≤ (M.interval v).right)).card ∧
    (S.filter (fun x ↦ (M.interval v).left ≤ x ∧ x ≤ (M.interval v).right)).card ≤ k

theorem IntervalModel.hasMMSCBound_iff {M : IntervalModel G n} {k : ℕ} :
    M.HasMMSCBound k ↔
      ∃ S : Finset (Fin n), ∀ v : V,
        1 ≤ (S.filter (fun x ↦ (M.interval v).left ≤ x ∧ x ≤ (M.interval v).right)).card ∧
        (S.filter (fun x ↦ (M.interval v).left ≤ x ∧ x ≤ (M.interval v).right)).card ≤ k :=
  Iff.rfl

/-- An interval model is exactly hittable if and only if its MMSC optimum is at most `1`
(`main.tex:630, 633`). -/
theorem isExactlyHittable_iff_hasMMSCBound_one (M : IntervalModel G n) :
    M.IsExactlyHittable ↔ M.HasMMSCBound 1 := by
  classical
  rw [IntervalModel.isExactlyHittable_iff, IntervalModel.hasMMSCBound_iff]
  constructor
  · rintro ⟨S, hS⟩
    let Sf : Finset (Fin n) := Finset.univ.filter (· ∈ S)
    refine ⟨Sf, fun v ↦ ?_⟩
    obtain ⟨x, ⟨hxS, hxv⟩, huniq⟩ := IntervalModel.isExactHittingSet_iff.mp hS v
    have hfil : Sf.filter (fun y ↦ (M.interval v).left ≤ y ∧ y ≤ (M.interval v).right) = {x} := by
      ext y
      simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hyS, hyv⟩ ↦ huniq y ⟨hyS, (DiscreteInterval.mem_toSet).mpr hyv⟩,
        fun h ↦ h ▸ ⟨hxS, (DiscreteInterval.mem_toSet).mp hxv⟩⟩
    rw [hfil, Finset.card_singleton]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨Sf, hSf⟩
    refine ⟨(Sf : Set (Fin n)), IntervalModel.isExactHittingSet_iff.mpr fun v ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hSf v
    have hcard :
        (Sf.filter (fun y ↦ (M.interval v).left ≤ y ∧ y ≤ (M.interval v).right)).card = 1 :=
      le_antisymm h2 h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx_mem : x ∈ Sf.filter (fun y ↦ (M.interval v).left ≤ y ∧ y ≤ (M.interval v).right) := by
      rw [hx]; simp
    obtain ⟨hxS, hxv⟩ := Finset.mem_filter.mp hx_mem
    refine ⟨x, ⟨hxS, (DiscreteInterval.mem_toSet).mpr hxv⟩, fun y ⟨hyS, hyv⟩ ↦ ?_⟩
    have hy_mem : y ∈ ({x} : Finset (Fin n)) :=
      hx ▸ Finset.mem_filter.mpr ⟨hyS, (DiscreteInterval.mem_toSet).mp hyv⟩
    exact Finset.mem_singleton.mp hy_mem

/-- Computable step predicate on sentinel-augmented positions `0, 1, ..., n + 1`:
`validGap M a b = true` iff placing consecutive hitting points at `a - 1` (none if `a = 0`) and
`b - 1` (none if `b = n + 1`) leaves no interval completely missed between them and hits no
interval at both `a - 1` and `b - 1`. -/
def validGap [Fintype V] (M : IntervalModel G n) (a b : ℕ) : Bool :=
  decide (∀ v : V,
    ¬ (a < (M.interval v).left.val + 1 ∧ (M.interval v).right.val + 1 < b) ∧
    ¬ (1 ≤ a ∧ b ≤ n ∧ (M.interval v).left.val + 1 ≤ a ∧
        b ≤ (M.interval v).right.val + 1))

/-- Computable dynamic-programming reachability predicate on `0, ..., n + 1` deciding whether
position `b` is reachable from `0` via `validGap` transitions. -/
def dpReach [Fintype V] (M : IntervalModel G n) : ℕ → Bool
  | 0 => true
  | b + 1 => (List.finRange (b + 1)).any fun a ↦ dpReach M a.val && validGap M a.val (b + 1)
termination_by b => b
decreasing_by exact a.isLt

/-- Computable exact hitting set decision procedure on any finite discrete interval model `M`. -/
def decideExactHittingSet [Fintype V] (M : IntervalModel G n) : Bool :=
  dpReach M (n + 1)

private lemma validGap_eq_true_iff [Fintype V] (M : IntervalModel G n) (a b : ℕ) :
    validGap M a b = true ↔
      ∀ v : V,
        ¬ (a < (M.interval v).left.val + 1 ∧ (M.interval v).right.val + 1 < b) ∧
        ¬ (1 ≤ a ∧ b ≤ n ∧ (M.interval v).left.val + 1 ≤ a ∧
            b ≤ (M.interval v).right.val + 1) := by
  unfold validGap
  exact decide_eq_true_iff

/-- Prefix exact-hitting invariant at sentinel position `b ≤ n + 1`. -/
private def PartialExactHit (M : IntervalModel G n) (b : ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ p ∈ S, p.val + 1 ≤ b) ∧
  (∀ (_ : 1 ≤ b) (hbn : b ≤ n), (⟨b - 1, by omega⟩ : Fin n) ∈ S) ∧
  (∀ v : V, (M.interval v).right.val + 1 < b → ∃! p, p ∈ S ∧ p ∈ (M.interval v).toSet) ∧
  (∀ v : V, ∀ p₁ ∈ S, ∀ p₂ ∈ S,
    p₁ ∈ (M.interval v).toSet → p₂ ∈ (M.interval v).toSet → p₁ = p₂)

private lemma dpReach_eq_true_iff [Fintype V] (M : IntervalModel G n) :
    ∀ b ≤ n + 1, dpReach M b = true ↔ ∃ S : Finset (Fin n), PartialExactHit M b S := by
  classical
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hbn
    cases b with
    | zero =>
      simp only [dpReach, true_iff]
      refine ⟨∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim, fun h1 _ ↦ by omega,
        fun _ hr ↦ by omega, fun _ _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | succ b =>
      simp only [dpReach, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      constructor
      · rintro ⟨a, hreach, hgap⟩
        obtain ⟨Sa, hSa1, hSa2, hSa3, hSa4⟩ := (ih a.val a.isLt (by omega)).mp hreach
        have hgap' := (validGap_eq_true_iff M a.val (b + 1)).mp hgap
        by_cases hbn' : b + 1 ≤ n
        · let pt : Fin n := ⟨b, by omega⟩
          let S : Finset (Fin n) := insert pt Sa
          refine ⟨S, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · dsimp only [pt]; omega
            · have := hSa1 p hp'; have := a.isLt; omega
          · intro _ _
            exact Finset.mem_insert_self pt Sa
          · intro v hv
            have hex : ∃ p, p ∈ S ∧ p ∈ (M.interval v).toSet := by
              by_cases hra : (M.interval v).right.val + 1 < a.val
              · obtain ⟨p, ⟨hpSa, hpv⟩, _⟩ := hSa3 v hra
                exact ⟨p, Finset.mem_insert_of_mem hpSa, hpv⟩
              · have hl_le : (M.interval v).left.val + 1 ≤ a.val := by
                  by_contra hlt
                  exact (hgap' v).1 ⟨by omega, hv⟩
                have ha_pos : 1 ≤ a.val := by omega
                let pa : Fin n := ⟨a.val - 1, by have := a.isLt; omega⟩
                have hpa_mem : pa ∈ Sa := hSa2 ha_pos (by have := a.isLt; omega)
                refine ⟨pa, Finset.mem_insert_of_mem hpa_mem, ?_⟩
                rw [DiscreteInterval.mem_toSet]
                change (M.interval v).left.val ≤ a.val - 1 ∧ a.val - 1 ≤ (M.interval v).right.val
                omega
            obtain ⟨p, hpS, hpv⟩ := hex
            refine ⟨p, ⟨hpS, hpv⟩, fun q ⟨hqS, hqv⟩ ↦ ?_⟩
            rcases Finset.mem_insert.mp hqS with rfl | hqSa <;>
              rcases Finset.mem_insert.mp hpS with rfl | hpSa
            · rfl
            · exfalso
              have hp1 := hSa1 p hpSa
              rw [DiscreteInterval.mem_toSet] at hpv hqv
              have hlp : (M.interval v).left.val ≤ p.val := hpv.1
              have hrb : b ≤ (M.interval v).right.val := hqv.2
              exact (hgap' v).2 ⟨by omega, hbn', by omega, by omega⟩
            · exfalso
              have hq1 := hSa1 q hqSa
              rw [DiscreteInterval.mem_toSet] at hpv hqv
              have hlq : (M.interval v).left.val ≤ q.val := hqv.1
              have hrb : b ≤ (M.interval v).right.val := hpv.2
              exact (hgap' v).2 ⟨by omega, hbn', by omega, by omega⟩
            · exact hSa4 v q hqSa p hpSa hqv hpv
          · intro v p₁ hp₁ p₂ hp₂ hv₁ hv₂
            rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
              rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
            · rfl
            · exfalso
              have h2 := hSa1 p₂ hp₂'
              rw [DiscreteInterval.mem_toSet] at hv₁ hv₂
              have hlp : (M.interval v).left.val ≤ p₂.val := hv₂.1
              have hrb : b ≤ (M.interval v).right.val := hv₁.2
              exact (hgap' v).2 ⟨by omega, hbn', by omega, by omega⟩
            · exfalso
              have h1 := hSa1 p₁ hp₁'
              rw [DiscreteInterval.mem_toSet] at hv₁ hv₂
              have hlp : (M.interval v).left.val ≤ p₁.val := hv₁.1
              have hrb : b ≤ (M.interval v).right.val := hv₂.2
              exact (hgap' v).2 ⟨by omega, hbn', by omega, by omega⟩
            · exact hSa4 v p₁ hp₁' p₂ hp₂' hv₁ hv₂
        · refine ⟨Sa, fun p hp ↦ by have := hSa1 p hp; have := a.isLt; omega,
            fun _ hle ↦ by omega, ?_, hSa4⟩
          intro v hv
          by_cases hra : (M.interval v).right.val + 1 < a.val
          · exact hSa3 v hra
          · have hl_le : (M.interval v).left.val + 1 ≤ a.val := by
              by_contra hlt
              exact (hgap' v).1 ⟨by omega, hv⟩
            have ha_pos : 1 ≤ a.val := by omega
            let pa : Fin n := ⟨a.val - 1, by have := a.isLt; omega⟩
            have hpa_mem : pa ∈ Sa := hSa2 ha_pos (by have := a.isLt; omega)
            have hpa_hit : pa ∈ (M.interval v).toSet := by
              rw [DiscreteInterval.mem_toSet]
              change (M.interval v).left.val ≤ a.val - 1 ∧ a.val - 1 ≤ (M.interval v).right.val
              omega
            exact ⟨pa, ⟨hpa_mem, hpa_hit⟩, fun q ⟨hqS, hqv⟩ ↦ hSa4 v q hqS pa hpa_mem hqv hpa_hit⟩
      · rintro ⟨S, hS1, hS2, hS3, hS4⟩
        let Sprev : Finset (Fin n) := S.filter (fun p ↦ p.val + 1 < b + 1)
        rcases Sprev.eq_empty_or_nonempty with hEmp | hNe
        · refine ⟨⟨0, Nat.succ_pos b⟩, (ih 0 (Nat.succ_pos b) (by omega)).mpr
            ⟨∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim, fun h1 _ ↦ by omega,
              fun _ hr ↦ by omega, fun _ _ hp ↦ (Finset.notMem_empty _ hp).elim⟩, ?_⟩
          rw [validGap_eq_true_iff]
          intro v
          refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun ⟨ha, _⟩ ↦ by dsimp only at ha; omega⟩
          obtain ⟨p, ⟨hpS, hpv⟩, _⟩ := hS3 v hr
          rw [DiscreteInterval.mem_toSet] at hpv
          have hpr : p.val ≤ (M.interval v).right.val := hpv.2
          have hp_prev : p ∈ Sprev := Finset.mem_filter.mpr ⟨hpS, by omega⟩
          rw [hEmp] at hp_prev
          exact Finset.notMem_empty p hp_prev
        · let pmax : Fin n := Sprev.max' hNe
          have hpmax_mem : pmax ∈ Sprev := Finset.max'_mem Sprev hNe
          have hpmax_S : pmax ∈ S := (Finset.mem_filter.mp hpmax_mem).1
          have hpmax_lt : pmax.val + 1 < b + 1 := (Finset.mem_filter.mp hpmax_mem).2
          let a : ℕ := pmax.val + 1
          have ha_lt : a < b + 1 := hpmax_lt
          have hpart_a : PartialExactHit M a Sprev := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p hp
              have : p ≤ pmax := Finset.le_max' Sprev p hp
              have : p.val ≤ pmax.val := this
              omega
            · intro _ _
              have heq : (⟨a - 1, by omega⟩ : Fin n) = pmax := Fin.ext (by dsimp only [a]; omega)
              rw [heq]; exact hpmax_mem
            · intro v hv
              obtain ⟨p, ⟨hpS, hpv⟩, huniq⟩ := hS3 v (by omega)
              rw [DiscreteInterval.mem_toSet] at hpv
              have hpr : p.val ≤ (M.interval v).right.val := hpv.2
              have hp_prev : p ∈ Sprev := Finset.mem_filter.mpr ⟨hpS, by omega⟩
              exact ⟨p, ⟨hp_prev, hpv⟩, fun q ⟨hqP, hqv⟩ ↦
                huniq q ⟨(Finset.mem_filter.mp hqP).1, hqv⟩⟩
            · intro v p₁ hp₁ p₂ hp₂ hv₁ hv₂
              exact hS4 v p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 hv₁ hv₂
          refine ⟨⟨a, ha_lt⟩, (ih a ha_lt (by omega)).mpr ⟨Sprev, hpart_a⟩, ?_⟩
          rw [validGap_eq_true_iff]
          intro v
          constructor
          · rintro ⟨hl, hr⟩
            dsimp only at hl
            obtain ⟨p, ⟨hpS, hpv⟩, _⟩ := hS3 v hr
            rw [DiscreteInterval.mem_toSet] at hpv
            have hlp : (M.interval v).left.val ≤ p.val := hpv.1
            have hpr : p.val ≤ (M.interval v).right.val := hpv.2
            have hp_prev : p ∈ Sprev := Finset.mem_filter.mpr ⟨hpS, by omega⟩
            have hp_le : p.val ≤ pmax.val := Finset.le_max' Sprev p hp_prev
            omega
          · rintro ⟨_, hbn', hl, hr⟩
            dsimp only at hl
            let pb : Fin n := ⟨b, by omega⟩
            have hpb_S : pb ∈ S := hS2 (Nat.succ_pos b) hbn'
            have hpmax_hit : pmax ∈ (M.interval v).toSet := by
              rw [DiscreteInterval.mem_toSet]
              change (M.interval v).left.val ≤ pmax.val ∧ pmax.val ≤ (M.interval v).right.val
              omega
            have hpb_hit : pb ∈ (M.interval v).toSet := by
              rw [DiscreteInterval.mem_toSet]
              change (M.interval v).left.val ≤ b ∧ b ≤ (M.interval v).right.val
              omega
            have heq := hS4 v pmax hpmax_S pb hpb_S hpmax_hit hpb_hit
            have hval := congrArg Fin.val heq
            dsimp only [pb] at hval
            omega

/-- Soundness and completeness of the computable exact hitting set decision procedure on any
finite discrete interval model. -/
theorem decideExactHittingSet_eq_true_iff [Fintype V] (M : IntervalModel G n) :
    decideExactHittingSet M = true ↔ M.IsExactlyHittable := by
  classical
  rw [decideExactHittingSet, dpReach_eq_true_iff M (n + 1) le_rfl,
    IntervalModel.isExactlyHittable_iff]
  constructor
  · rintro ⟨S, _, _, h3, _⟩
    refine ⟨(S : Set (Fin n)), IntervalModel.isExactHittingSet_iff.mpr fun v ↦ ?_⟩
    exact h3 v (by have := (M.interval v).right.isLt; omega)
  · rintro ⟨S, hS⟩
    let Sf : Finset (Fin n) := Finset.univ.filter (· ∈ S)
    have hmem : ∀ x : Fin n, x ∈ Sf ↔ x ∈ S := fun x ↦ by simp [Sf]
    refine ⟨Sf, fun p _ ↦ by have := p.isLt; omega, fun _ hle ↦ by omega, ?_, ?_⟩
    · intro v _
      obtain ⟨x, ⟨hxS, hxv⟩, huniq⟩ := IntervalModel.isExactHittingSet_iff.mp hS v
      exact ⟨x, ⟨(hmem x).mpr hxS, hxv⟩, fun y ⟨hySf, hyv⟩ ↦ huniq y ⟨(hmem y).mp hySf, hyv⟩⟩
    · intro v p₁ hp₁ p₂ hp₂ hv₁ hv₂
      obtain ⟨x, _, huniq⟩ := IntervalModel.isExactHittingSet_iff.mp hS v
      exact (huniq p₁ ⟨(hmem p₁).mp hp₁, hv₁⟩).trans (huniq p₂ ⟨(hmem p₂).mp hp₂, hv₂⟩).symm

/-- **Algorithm `isEHIG`** (`sec:algoEHIG`, `main.tex:633`): Given an interval graph `G` with a
maximal-clique linear ordering `Q`, build its canonical interval representation `H_G` and decide
whether `H_G` is exactly hittable (equivalently, has MMSC optimum `1`). -/
noncomputable def isEHIG [Fintype V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) : Bool :=
  decideExactHittingSet (canonicalIntervalModel hQ)

/-- **Lemma (`main.tex:635-640`)**: Algorithm `isEHIG` outputs `true` (`yes`) if and only if `G`
is an Exactly Hittable Interval Graph. -/
theorem lem_isEHIG_iff [Fintype V] {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) :
    isEHIG hQ = true ↔ IsExactlyHittableIntervalGraph G := by
  rw [isEHIG, decideExactHittingSet_eq_true_iff, ← thm_ehig_iff_canonical_eh hQ]

end RecognitionAlgorithm

/-! ### 4. Proper Interval Graphs $\subsetneq$ `EHIG` $\subsetneq$ Interval Graphs
(`lem:PropEH` and Theorem 3 `thm:Hierarchy`) -/

section Hierarchy

/-- Greedy right-endpoint exact hitting set on any finite proper family of discrete intervals
(`lem:PropEH`, `main.tex:648`). -/
private lemma proper_finset_exists_exactHittingSet {n : ℕ} (U : Finset (Fin n × Fin n))
    (hvalid : ∀ p ∈ U, p.1 ≤ p.2)
    (hprop : ∀ p ∈ U, ∀ q ∈ U, ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ (p.1 < q.1 ∨ q.2 < p.2))) :
    ∃ S : Set (Fin n),
      (∀ x ∈ S, ∃ p ∈ U, x = p.2) ∧
      (∀ p ∈ U, ∃! x, x ∈ S ∧ p.1 ≤ x ∧ x ≤ p.2) := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ m ih =>
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨∅, fun _ hx ↦ hx.elim, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    · obtain ⟨p₁, hp₁U, hp₁_min⟩ := Finset.exists_mem_eq_inf' hUne Prod.snd
      let r₁ : Fin n := p₁.2
      let U' : Finset (Fin n × Fin n) := U.filter (fun p ↦ r₁ < p.1)
      have hU'_sub : U' ⊆ U := Finset.filter_subset _ _
      have hp₁_not : p₁ ∉ U' := by
        simp only [U', Finset.mem_filter, not_and, not_lt]
        exact fun _ ↦ hvalid p₁ hp₁U
      have hU'_lt : U'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card ⟨hU'_sub, fun h ↦ hp₁_not (h hp₁U)⟩
      obtain ⟨S', hS'_end, hS'_hit⟩ := ih U'.card hU'_lt U'
        (fun p hp ↦ hvalid p (hU'_sub hp))
        (fun p hp q hq ↦ hprop p (hU'_sub hp) q (hU'_sub hq)) rfl
      refine ⟨insert r₁ S', ?_, ?_⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact ⟨p₁, hp₁U, rfl⟩
        · obtain ⟨q, hqU', rfl⟩ := hS'_end x hx'
          exact ⟨q, hU'_sub hqU', rfl⟩
      · intro p hpU
        by_cases hgt : r₁ < p.1
        · have hpU' : p ∈ U' := Finset.mem_filter.mpr ⟨hpU, hgt⟩
          obtain ⟨x, ⟨hxS', hx1, hx2⟩, huniq⟩ := hS'_hit p hpU'
          refine ⟨x, ⟨Set.mem_insert_of_mem r₁ hxS', hx1, hx2⟩, ?_⟩
          rintro y ⟨hy, hy1, hy2⟩
          rcases Set.mem_insert_iff.mp hy with rfl | hy'
          · exact absurd (lt_of_lt_of_le hgt hy1) (lt_irrefl _)
          · exact huniq y ⟨hy', hy1, hy2⟩
        · have hp1_le : p.1 ≤ r₁ := not_lt.mp hgt
          have hr₁_le : r₁ ≤ p.2 := by
            change p₁.2 ≤ p.2
            rw [← hp₁_min]
            exact Finset.inf'_le (f := Prod.snd) hpU
          refine ⟨r₁, ⟨Set.mem_insert r₁ S', hp1_le, hr₁_le⟩, ?_⟩
          rintro y ⟨hy, hy1, hy2⟩
          rcases Set.mem_insert_iff.mp hy with rfl | hy'
          · rfl
          · exfalso
            obtain ⟨q, hqU', rfl⟩ := hS'_end y hy'
            have hqU : q ∈ U := (Finset.mem_filter.mp hqU').1
            have hr₁_lt_q1 : r₁ < q.1 := (Finset.mem_filter.mp hqU').2
            have hp1_lt_q1 : p.1 < q.1 := lt_of_le_of_lt hp1_le hr₁_lt_q1
            exact hprop p hpU q hqU ⟨hp1_lt_q1.le, hy2, Or.inl hp1_lt_q1⟩

/-- Every proper interval graph is an Exactly Hittable Interval Graph (`lem:PropEH`, first part,
`main.tex:648`). -/
theorem properIntervalGraph_is_ehig {V : Type*} {G : SimpleGraph V}
    (hProp : IsProperIntervalGraph G) : IsExactlyHittableIntervalGraph G := by
  classical
  obtain ⟨n, M, hMprop⟩ := isProperIntervalGraph_iff.mp hProp
  let U : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ ∃ v : V,
      (M.interval v).left = p.1 ∧ (M.interval v).right = p.2
  have hvalid : ∀ p ∈ U, p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨v, hl, hr⟩ := (Finset.mem_filter.mp hp).2
    rw [← hl, ← hr]
    exact (M.interval v).left_le_right
  have hpropU : ∀ p ∈ U, ∀ q ∈ U, ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ (p.1 < q.1 ∨ q.2 < p.2)) := by
    rintro p hp q hq ⟨h1, h2, hstrict⟩
    obtain ⟨u, hlu, hru⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨v, hlv, hrv⟩ := (Finset.mem_filter.mp hq).2
    apply (IntervalModel.isProper_iff.mp hMprop) v u
    refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · rw [DiscreteInterval.mem_toSet] at hx ⊢
      exact ⟨(hlu.trans_le h1).trans (hlv ▸ hx.1), (hrv ▸ hx.2).trans (h2.trans_eq hru.symm)⟩
    · rcases hstrict with hlt | hlt
      · have hx : p.1 ∈ (M.interval u).toSet := by
          rw [DiscreteInterval.mem_toSet, hlu, hru]
          exact ⟨le_rfl, hvalid p hp⟩
        have hxv := (DiscreteInterval.mem_toSet).mp (hsub hx)
        rw [hlv] at hxv
        exact not_lt_of_ge hxv.1 hlt
      · have hx : p.2 ∈ (M.interval u).toSet := by
          rw [DiscreteInterval.mem_toSet, hlu, hru]
          exact ⟨hvalid p hp, le_rfl⟩
        have hxv := (DiscreteInterval.mem_toSet).mp (hsub hx)
        rw [hrv] at hxv
        exact not_lt_of_ge hxv.2 hlt
  obtain ⟨S, _, hShit⟩ := proper_finset_exists_exactHittingSet U hvalid hpropU
  rw [isExactlyHittableIntervalGraph_iff]
  refine ⟨n, M, IntervalModel.isExactlyHittable_iff.mpr
    ⟨S, IntervalModel.isExactHittingSet_iff.mpr fun v ↦ ?_⟩⟩
  have hvU : ((M.interval v).left, (M.interval v).right) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, rfl⟩
  obtain ⟨x, ⟨hxS, hx1, hx2⟩, huniq⟩ := hShit _ hvU
  refine ⟨x, ⟨hxS, (DiscreteInterval.mem_toSet).mpr ⟨hx1, hx2⟩⟩, fun y ⟨hyS, hyv⟩ ↦ ?_⟩
  exact huniq y ⟨hyS, (DiscreteInterval.mem_toSet).mp hyv⟩

/-- The star graph $K_{1,k}$ on `Fin (k + 1)` with center `0` and leaves `1, ..., k`. -/
def starGraph (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

theorem starGraph_adj {k : ℕ} {i j : Fin (k + 1)} :
    (starGraph k).Adj i j ↔ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) :=
  Iff.rfl

/-- Explicit Figure 5 (`fig:K13`, `main.tex:654-691`) exactly hittable interval model of $K_{1,3}$:
`u = [1, 3]`, `a = [0, 1]`, `b = [2, 2]`, `c = [3, 4]`, hit uniquely by `{0, 2, 4}`. -/
def clawIntervalModel : IntervalModel (starGraph 3) 5 where
  interval
    | ⟨0, _⟩ => ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide⟩
    | ⟨1, _⟩ => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩
    | ⟨2, _⟩ => ⟨⟨2, by omega⟩, ⟨2, by omega⟩, by decide⟩
    | ⟨3, _⟩ => ⟨⟨3, by omega⟩, ⟨4, by omega⟩, by decide⟩
  adj_iff u v hne := by
    rw [DiscreteInterval.inter_nonempty_iff, starGraph_adj]
    fin_cases u <;> fin_cases v <;> simp_all

/-- $K_{1,3}$ (`starGraph 3`) is an Exactly Hittable Interval Graph (Figure 5, `main.tex:651`). -/
theorem starGraph_three_is_ehig : IsExactlyHittableIntervalGraph (starGraph 3) := by
  rw [isExactlyHittableIntervalGraph_iff]
  refine ⟨5, clawIntervalModel, IntervalModel.isExactlyHittable_iff.mpr
    ⟨{⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩},
      IntervalModel.isExactHittingSet_iff.mpr fun v ↦ ?_⟩⟩
  fin_cases v
  · refine ⟨⟨2, by omega⟩, by simp [clawIntervalModel, DiscreteInterval.mem_toSet], ?_⟩
    intro y hy; fin_cases y <;> simp [clawIntervalModel, DiscreteInterval.mem_toSet] at hy ⊢
  · refine ⟨⟨0, by omega⟩, by simp [clawIntervalModel, DiscreteInterval.mem_toSet], ?_⟩
    intro y hy; fin_cases y <;> simp [clawIntervalModel, DiscreteInterval.mem_toSet] at hy ⊢
  · refine ⟨⟨2, by omega⟩, by simp [clawIntervalModel, DiscreteInterval.mem_toSet], ?_⟩
    intro y hy; fin_cases y <;> simp [clawIntervalModel, DiscreteInterval.mem_toSet] at hy ⊢
  · refine ⟨⟨4, by omega⟩, by simp [clawIntervalModel, DiscreteInterval.mem_toSet], ?_⟩
    intro y hy; fin_cases y <;> simp [clawIntervalModel, DiscreteInterval.mem_toSet] at hy ⊢

/-- $K_{1,3}$ (`starGraph 3`) is not a proper interval graph (`main.tex:650`). -/
theorem starGraph_three_not_proper : ¬ IsProperIntervalGraph (starGraph 3) := by
  intro hProp
  obtain ⟨n, M, hMprop⟩ := isProperIntervalGraph_iff.mp hProp
  -- Two non-adjacent leaves have disjoint intervals, so one lies strictly left of the other.
  have hsep : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
      (M.interval a).right < (M.interval b).left ∨ (M.interval b).right < (M.interval a).left := by
    intro a b ha hb hab
    have hnot : ¬ (starGraph 3).Adj a b := by simp [starGraph_adj, ha, hb]
    rw [M.adj_iff_le hab] at hnot
    by_cases h1 : (M.interval a).left ≤ (M.interval b).right
    · exact Or.inl (not_le.mp fun h2 ↦ hnot ⟨h1, h2⟩)
    · exact Or.inr (not_le.mp h1)
  -- If three leaves satisfy `r a < l b ≤ r b < l c`, then `I b ⊂ I 0`, contradicting `M.IsProper`.
  have hmid_contra : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (M.interval a).right < (M.interval b).left →
      (M.interval b).right < (M.interval c).left → False := by
    intro a b c ha hb hc hab hbc
    have hadj_a : (starGraph 3).Adj 0 a := by simp [starGraph_adj, ha]
    have hadj_c : (starGraph 3).Adj 0 c := by simp [starGraph_adj, hc]
    have h0a := (M.adj_iff_le ha.symm).mp hadj_a
    have h0c := (M.adj_iff_le hc.symm).mp hadj_c
    have hlu_lt_lb : (M.interval 0).left < (M.interval b).left := lt_of_le_of_lt h0a.1 hab
    have hrb_lt_ru : (M.interval b).right < (M.interval 0).right := lt_of_lt_of_le hbc h0c.2
    apply (IntervalModel.isProper_iff.mp hMprop) b 0
    refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · rw [DiscreteInterval.mem_toSet] at hx ⊢
      exact ⟨hlu_lt_lb.le.trans hx.1, hx.2.trans hrb_lt_ru.le⟩
    · have hx : (M.interval 0).left ∈ (M.interval 0).toSet := by
        rw [DiscreteInterval.mem_toSet]
        exact ⟨le_rfl, (M.interval 0).left_le_right⟩
      have hxb := (DiscreteInterval.mem_toSet).mp (hsub hx)
      exact not_lt_of_ge hxb.1 hlu_lt_lb
  have h12 := hsep 1 2 (by decide) (by decide) (by decide)
  have h13 := hsep 1 3 (by decide) (by decide) (by decide)
  have h23 := hsep 2 3 (by decide) (by decide) (by decide)
  rcases h12 with h12 | h21 <;> rcases h13 with h13 | h31 <;> rcases h23 with h23 | h32
  · exact hmid_contra 1 2 3 (by decide) (by decide) (by decide) h12 h23
  · exact hmid_contra 1 3 2 (by decide) (by decide) (by decide) h13 h32
  · exact not_lt_of_ge ((M.interval 1).left_le_right.trans
      (h12.le.trans ((M.interval 2).left_le_right.trans h23.le)))
      (lt_of_le_of_lt (M.interval 3).left_le_right h31)
  · exact hmid_contra 3 1 2 (by decide) (by decide) (by decide) h31 h12
  · exact hmid_contra 2 1 3 (by decide) (by decide) (by decide) h21 h13
  · exact not_lt_of_ge ((M.interval 2).left_le_right.trans
      (h21.le.trans ((M.interval 1).left_le_right.trans h13.le)))
      (lt_of_le_of_lt (M.interval 3).left_le_right h32)
  · exact hmid_contra 2 3 1 (by decide) (by decide) (by decide) h23 h31
  · exact hmid_contra 3 2 1 (by decide) (by decide) (by decide) h32 h21

/-- **Lemma (`lem:PropEH`, `main.tex:644-652`)**: The class of Proper Interval Graphs is strictly
contained in the class of Exactly Hittable Interval Graphs (`EHIG`). -/
theorem lem_proper_strictly_contained_ehig.{u} :
    (∀ {V : Type u} (G : SimpleGraph V),
      IsProperIntervalGraph G → IsExactlyHittableIntervalGraph G) ∧
    ∃ (G : SimpleGraph (Fin 4)),
      IsExactlyHittableIntervalGraph G ∧ ¬ IsProperIntervalGraph G :=
  ⟨fun _ h ↦ properIntervalGraph_is_ehig h, starGraph 3,
    starGraph_three_is_ehig, starGraph_three_not_proper⟩

/-- Explicit interval model of $K_{1,4}$ (`starGraph 4`, Figure 1(i)):
`0 ↦ [0, 3]` and leaves `1..4 ↦ [0,0], [1,1], [2,2], [3,3]`. -/
def k14IntervalModel : IntervalModel (starGraph 4) 4 where
  interval
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by decide⟩
    | ⟨1, _⟩ => ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by decide⟩
    | ⟨2, _⟩ => ⟨⟨1, by omega⟩, ⟨1, by omega⟩, by decide⟩
    | ⟨3, _⟩ => ⟨⟨2, by omega⟩, ⟨2, by omega⟩, by decide⟩
    | ⟨4, _⟩ => ⟨⟨3, by omega⟩, ⟨3, by omega⟩, by decide⟩
  adj_iff u v hne := by
    rw [DiscreteInterval.inter_nonempty_iff, starGraph_adj]
    fin_cases u <;> fin_cases v <;> simp_all

/-- $K_{1,4}$ (`starGraph 4`) is an interval graph. -/
theorem starGraph_four_is_intervalGraph : IsIntervalGraph (starGraph 4) :=
  isIntervalGraph_iff.mpr ⟨4, ⟨k14IntervalModel⟩⟩

/-- $K_{1,4}$ (`starGraph 4`) belongs to the forbidden family $\mathcal{F}$ (Figure 1(i)), hence
is not an `EHIG`. -/
theorem starGraph_four_not_ehig : ¬ IsExactlyHittableIntervalGraph (starGraph 4) := by
  have hF : ContainsForbiddenStructure (starGraph 4) := by
    rw [containsForbiddenStructure_iff_of_isIntervalGraph starGraph_four_is_intervalGraph]
    let p : pathGraph 1 ↪g starGraph 4 :=
      { toFun := fun _ ↦ 0
        inj' := fun a b _ ↦ Fin.ext (by omega)
        map_rel_iff' := fun {a b} ↦ by
          have ha : a = 0 := Fin.ext (by omega)
          have hb : b = 0 := Fin.ext (by omega)
          subst ha hb
          simp }
    refine ⟨1, le_rfl, p, {1, 2, 3, 4}, ?_, ?_, by decide⟩
    · intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp [starGraph_adj] at hne ⊢
    · intro x hx
      rw [mem_openNeighborhoodSet_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        refine ⟨by rintro ⟨i, hi⟩; exact absurd (show (0 : Fin 5) = _ from hi) (by decide),
          0, ⟨0, rfl⟩, by simp [starGraph_adj]⟩
  exact lem_necFbIntGraph starGraph_four_is_intervalGraph hF

/-- **Theorem 3 (`thm:Hierarchy`, `main.tex:128-130`)**: The strict inclusion hierarchy
`Proper Interval Graphs ⊊ EHIG ⊊ Interval Graphs`. -/
theorem thm_hierarchy.{u} :
    (∀ {V : Type u} (G : SimpleGraph V),
      IsProperIntervalGraph G → IsExactlyHittableIntervalGraph G) ∧
    (∃ (G : SimpleGraph (Fin 4)),
      IsExactlyHittableIntervalGraph G ∧ ¬ IsProperIntervalGraph G) ∧
    (∀ {V : Type u} (G : SimpleGraph V),
      IsExactlyHittableIntervalGraph G → IsIntervalGraph G) ∧
    (∃ (G : SimpleGraph (Fin 5)),
      IsIntervalGraph G ∧ ¬ IsExactlyHittableIntervalGraph G) :=
  ⟨fun _ h ↦ properIntervalGraph_is_ehig h,
   ⟨starGraph 3, starGraph_three_is_ehig, starGraph_three_not_proper⟩,
   fun _ h ↦ h.isIntervalGraph,
   ⟨starGraph 4, starGraph_four_is_intervalGraph, starGraph_four_not_ehig⟩⟩

end Hierarchy

end Papers.arxiv_2301_00387
