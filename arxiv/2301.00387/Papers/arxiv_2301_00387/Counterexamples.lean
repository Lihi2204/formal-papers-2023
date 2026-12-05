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

public import Papers.arxiv_2301_00387.ForbiddenAndAlgorithm

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Refuted Claims of `arXiv:2301.00387` and Joint Non-Vacuity Witnesses

This module proves unconditional, standard-Lean-axioms counterexamples refuting the false claims
in `main.tex` (`arXiv:2301.00387`) under all standing hypotheses
(finite, connected, twin-free, interval, and $\mathcal{F}$-free), together with non-degenerate
joint non-vacuity witnesses for the paper's true results:

1. **Theorem 1 (`thm:EHInterGraphs`, `main.tex:104-106`)**: Refuted by the 9-vertex connected,
   twin-free, $\mathcal{F}$-free interval graph `counterexampleG9` (`not_thm_EHInterGraphs`,
   `not_thm_EHInterGraphs_connected_twinFree`), which admits no ordered clique partition and hence
   no exactly hittable interval representation over *any* linear order.
2. **Algorithm 1 (`algo:constructP`, `main.tex:339-369`)**: Refuted by the 6-vertex connected,
   twin-free, $\mathcal{F}$-free `EHIG` `counterexampleG6` (`algo1_stalls_on_G6`), where every
   valid initialization yields `Q_r^1 ≠ Q_t` and every candidate in `Q_r^1 \ Q_{r'}^1` terminates
   again at `Q_r^1`, stalling the while loop.
3. **Lemma (`lem:forbtwofive`, `main.tex:396-398`) and Lemma (`claim:forbgeneral`,
   `main.tex:455-457`)**: Refuted by the 6-vertex connected, twin-free, $\mathcal{F}$-free `EHIG`
   double star `doubleStarS22` (`not_lem_forbtwofive`, `not_claim_forbgeneral`), on which
   Algorithm 1 terminates cleanly with path `P = [1, 3]` and both `|C(N[1])| = 3` and
   `|C(N[3])| = 3`.
4. **Claim (`main.tex:521-523`, `|K_{i-1} ∩ K_i ∩ K_{i+1}| ≤ 1`)**: Refuted by the 7-vertex
   connected, twin-free, $\mathcal{F}$-free `EHIG` `counterexampleG7`
   (`not_claim_triple_inter_le_one`), on which Algorithm 1 terminates cleanly with ordered clique
   cover `K = [Q_0, Q_2, Q_3, Q_4]` satisfying `|K_1 ∩ K_2 ∩ K_3| = |{3, 4}| = 2 > 1`.
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

/-! ### 1. Generic Helper for Explicit Finite Interval Graphs -/

section IntervalGraphHelper

/-- Graph defined directly from explicit discrete interval endpoints `L, R : Fin m → Fin n`. -/
def graphOfIntervals {m n : ℕ} (L R : Fin m → Fin n) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ L u ≤ R v ∧ L v ≤ R u
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem graphOfIntervals_adj {m n : ℕ} {L R : Fin m → Fin n} {u v : Fin m} :
    (graphOfIntervals L R).Adj u v ↔ u ≠ v ∧ L u ≤ R v ∧ L v ≤ R u :=
  Iff.rfl

private instance instDecidableRelGraphOfIntervals {m n : ℕ} {L R : Fin m → Fin n} :
    DecidableRel (graphOfIntervals L R).Adj := fun u v ↦ by
  unfold graphOfIntervals
  infer_instance

/-- Canonical `IntervalModel` witnessing `IsIntervalGraph (graphOfIntervals L R)`. -/
def intervalModelOfIntervals {m n : ℕ} (L R : Fin m → Fin n) (hLR : ∀ v, L v ≤ R v) :
    IntervalModel (graphOfIntervals L R) n where
  interval v := ⟨L v, R v, hLR v⟩
  adj_iff u v hne := by
    rw [DiscreteInterval.inter_nonempty_iff, graphOfIntervals_adj]
    simp [hne]

theorem isIntervalGraph_ofIntervals {m n : ℕ} (L R : Fin m → Fin n) (hLR : ∀ v, L v ≤ R v) :
    IsIntervalGraph (graphOfIntervals L R) :=
  isIntervalGraph_iff.mpr ⟨n, ⟨intervalModelOfIntervals L R hLR⟩⟩

/-- Every clique coloring `c : V → Fin k` forces any independent set `X : Finset V` to have
cardinality at most `k`. -/
private lemma indepSet_card_le_of_cliqueColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : V → Fin k) (hc : ∀ u v : V, u ≠ v → c u = c v → G.Adj u v)
    {X : Finset V} (hX : G.IsIndepSet (X : Set V)) : X.card ≤ k := by
  have hinj : Function.Injective (fun x : X ↦ c x.1) := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    exact hX x.2 y.2 hne' (hc x.1 y.1 hne' hxy)
  have hle := Fintype.card_le_of_injective _ hinj
  simpa using hle

/-- Twin-freeness criterion suitable for finite decidable graphs: every pair of distinct vertices
differs in closed neighborhood at some witness vertex. -/
private lemma isTwinFree_of_closedNbr_witness {V : Type*} {G : SimpleGraph V}
    (h : ∀ u v : V, u ≠ v →
      ∃ w : V, (w = u ∨ G.Adj u w) ∧ ¬ (w = v ∨ G.Adj v w) ∨
               ¬ (w = u ∨ G.Adj u w) ∧ (w = v ∨ G.Adj v w)) : IsTwinFree G := by
  rw [isTwinFree_iff]
  intro u v hEq
  by_contra hne
  obtain ⟨w, hw⟩ := h u v hne
  have hiff : w ∈ closedNeighborhoodSet G u ↔ w ∈ closedNeighborhoodSet G v := by rw [hEq]
  rw [mem_closedNeighborhoodSet_iff, mem_closedNeighborhoodSet_iff] at hiff
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

/-- Helper to verify `IsCliqueOrdering` on `graphOfIntervals L R` from fast point-level decidable
conditions (using the Helly property of intervals instead of subset enumeration). -/
private lemma isCliqueOrdering_of_intervals {m n t : ℕ} (hm : 0 < m)
    {L R : Fin m → Fin n} (hLR : ∀ v, L v ≤ R v) {Q : Fin t → Set (Fin m)}
    (Qdec : Fin t → Fin m → Bool)
    (hQdec : ∀ i v, v ∈ Q i ↔ Qdec i v = true)
    (hinj : ∀ i j : Fin t, (∀ v : Fin m, Qdec i v = Qdec j v) → i = j)
    (hcl : ∀ i : Fin t, ∀ u v : Fin m, Qdec i u = true → Qdec i v = true → u ≠ v →
      (graphOfIntervals L R).Adj u v)
    (hmax : ∀ i : Fin t, ∀ u : Fin m, Qdec i u = false →
      ∃ v : Fin m, Qdec i v = true ∧ ¬ (graphOfIntervals L R).Adj u v)
    (hsurj_pt : ∀ x : Fin n,
      (∀ u : Fin m, ¬ (L u ≤ x ∧ x ≤ R u) →
        ∃ v : Fin m, L v ≤ x ∧ x ≤ R v ∧ ¬ (graphOfIntervals L R).Adj u v) →
      ∃ i : Fin t, ∀ v : Fin m, (L v ≤ x ∧ x ≤ R v) ↔ Qdec i v = true)
    (hconsec : ∀ (v : Fin m) (i j k : Fin t),
      i ≤ j → j ≤ k → Qdec i v = true → Qdec k v = true → Qdec j v = true) :
    IsCliqueOrdering (graphOfIntervals L R) t Q where
  injective := fun i j hEq ↦ hinj i j fun v ↦ by
    have hiff : v ∈ Q i ↔ v ∈ Q j := by rw [hEq]
    rw [hQdec, hQdec] at hiff
    cases h1 : Qdec i v <;> cases h2 : Qdec j v <;> simp_all
  maximal := fun i ↦ by
    refine ⟨fun u hu v hv hne ↦ hcl i u v ((hQdec i u).mp hu) ((hQdec i v).mp hv) hne, ?_⟩
    intro C hC hsub u huC
    by_contra huNot
    have hfalse : Qdec i u = false := by
      cases h : Qdec i u
      · rfl
      · exact absurd ((hQdec i u).mpr h) huNot
    obtain ⟨v, hvQ, hnotAdj⟩ := hmax i u hfalse
    have hvC : v ∈ C := hsub ((hQdec i v).mpr hvQ)
    have huv : u ≠ v := fun h ↦ huNot (h ▸ (hQdec i v).mpr hvQ)
    exact hnotAdj (hC huC hvC huv)
  surj_maximal := fun C hC ↦ by
    classical
    let S : Finset (Fin m) := Finset.univ.filter (· ∈ C)
    have hSne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hCemp : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hEmp] at this
        exact Finset.notMem_empty v this
      let v₀ : Fin m := ⟨0, hm⟩
      have hEq := hC.eq_of_le (by simp : (graphOfIntervals L R).IsClique ({v₀} : Set (Fin m)))
        (by simp [hCemp])
      have : v₀ ∈ C := hEq ▸ Set.mem_singleton v₀
      simp [hCemp] at this
    let x : Fin n := S.sup' hSne L
    obtain ⟨v₀, hv₀S, hv₀L⟩ := Finset.exists_mem_eq_sup' hSne L
    have hv₀C : v₀ ∈ C := (Finset.mem_filter.mp hv₀S).2
    let Cx : Set (Fin m) := {v : Fin m | L v ≤ x ∧ x ≤ R v}
    have hCx_cl : (graphOfIntervals L R).IsClique Cx := fun u hu v hv hne ↦
      ⟨hne, hu.1.trans hv.2, hv.1.trans hu.2⟩
    have hC_sub_Cx : C ⊆ Cx := by
      intro v hvC
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC⟩
      refine ⟨Finset.le_sup' (f := L) hvS, ?_⟩
      dsimp only [x]
      rw [hv₀L]
      by_cases hvv₀ : v = v₀
      · exact hvv₀ ▸ hLR v
      · exact (hC.prop hv₀C hvC (Ne.symm hvv₀)).2.1
    have hC_eq_Cx : C = Cx := hC.eq_of_le hCx_cl hC_sub_Cx
    have hx_max : ∀ u : Fin m, ¬ (L u ≤ x ∧ x ≤ R u) →
        ∃ v : Fin m, L v ≤ x ∧ x ≤ R v ∧ ¬ (graphOfIntervals L R).Adj u v := by
      intro u huNot
      have huC : u ∉ C := by rw [hC_eq_Cx]; exact huNot
      by_contra hall
      push Not at hall
      have hcl' : (graphOfIntervals L R).IsClique (insert u C) := by
        intro a ha b hb hne
        rcases Set.mem_insert_iff.mp ha with rfl | haC <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbC
        · exact absurd rfl hne
        · have hbCx : L b ≤ x ∧ x ≤ R b := by rwa [hC_eq_Cx] at hbC
          exact hall b hbCx.1 hbCx.2
        · have haCx : L a ≤ x ∧ x ≤ R a := by rwa [hC_eq_Cx] at haC
          exact (hall a haCx.1 haCx.2).symm
        · exact hC.prop haC hbC hne
      have hEq := hC.eq_of_le hcl' (Set.subset_insert u C)
      exact huC (hEq ▸ Set.mem_insert u C)
    obtain ⟨i, hi⟩ := hsurj_pt x hx_max
    refine ⟨i, Set.ext fun v ↦ ?_⟩
    rw [hQdec, ← hi v, hC_eq_Cx]
    rfl
  consecutive := fun v i j k hij hjk hi hk ↦
    (hQdec j v).mpr (hconsec v i j k hij hjk ((hQdec i v).mp hi) ((hQdec k v).mp hk))

end IntervalGraphHelper

/-! ### 2. Counterexample 1: Refutation of Theorem 1 (`thm:EHInterGraphs`, `main.tex:104-106`) -/

section CounterexampleG9

/-- Left endpoints of the 9-vertex counterexample interval graph `G_9` on `Fin 6`. -/
def g9Left : Fin 9 → Fin 6 := ![0, 0, 0, 1, 1, 2, 3, 4, 5]

/-- Right endpoints of the 9-vertex counterexample interval graph `G_9` on `Fin 6`. -/
def g9Right : Fin 9 → Fin 6 := ![0, 1, 4, 2, 5, 3, 4, 5, 5]

/-- The 9-vertex connected, twin-free, $\mathcal{F}$-free interval graph `G_9` refuting
Theorem 1 (`thm:EHInterGraphs`, `main.tex:104-106`). -/
def counterexampleG9 : SimpleGraph (Fin 9) :=
  graphOfIntervals g9Left g9Right

private instance : DecidableRel counterexampleG9.Adj := fun u v ↦ by
  unfold counterexampleG9 graphOfIntervals
  infer_instance

/-- `counterexampleG9` is an interval graph. -/
theorem counterexampleG9_isIntervalGraph : IsIntervalGraph counterexampleG9 :=
  isIntervalGraph_ofIntervals g9Left g9Right (by decide)

/-- `counterexampleG9` is connected (every vertex reaches vertex `2` in at most `2` steps). -/
theorem counterexampleG9_connected : counterexampleG9.Connected := by
  have hreach2 : ∀ v : Fin 9, counterexampleG9.Reachable v 2 := by
    intro v
    have h24 : counterexampleG9.Adj 2 4 := by decide
    have h48 : counterexampleG9.Adj 4 8 := by decide
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide)
    · exact Adj.reachable h24.symm
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable h48.symm).trans (Adj.reachable h24.symm)
  exact Connected.mk fun u v ↦ (hreach2 u).trans (hreach2 v).symm

/-- `counterexampleG9` is twin-free (`obs:imp1`). -/
theorem counterexampleG9_isTwinFree : IsTwinFree counterexampleG9 :=
  isTwinFree_of_closedNbr_witness (by decide)

/-- `counterexampleG9` contains NO induced subgraph from the forbidden family $\mathcal{F}$. -/
theorem counterexampleG9_not_containsForbiddenStructure :
    ¬ ContainsForbiddenStructure counterexampleG9 := by
  rw [containsForbiddenStructure_iff_of_isIntervalGraph counterexampleG9_isIntervalGraph]
  rintro ⟨k, hk, p, X, hXind, hXnbr, hXcard⟩
  -- Global 4-clique cover `{0,1,2}`, `{3,4,5}`, `{6,7}`, `{8}` shows `X.card ≤ 4`.
  let col4 : Fin 9 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 3]
  have hcol4 : ∀ u v : Fin 9, u ≠ v → col4 u = col4 v → counterexampleG9.Adj u v := by decide
  have hX_le4 : X.card ≤ 4 := indepSet_card_le_of_cliqueColoring col4 hcol4 hXind
  have hk1 : k = 1 := by omega
  subst hk1
  -- For `k = 1`, `X ⊆ N(v)` for `v = p 0`, and every `N(v)` is covered by at most 3 cliques.
  let v : Fin 9 := p 0
  let nbrCol : Fin 9 → Fin 9 → Fin 3
    | ⟨2, _⟩ => ![0, 0, 0, 1, 1, 1, 2, 2, 2]
    | ⟨4, _⟩ => ![0, 0, 0, 0, 0, 1, 1, 2, 2]
    | ⟨1, _⟩ => ![0, 0, 0, 1, 1, 1, 1, 1, 1]
    | ⟨3, _⟩ => ![0, 0, 0, 0, 1, 1, 1, 1, 1]
    | ⟨5, _⟩ => ![0, 0, 0, 0, 0, 0, 1, 1, 1]
    | ⟨6, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 1, 1]
    | ⟨7, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, 1]
    | _ => fun _ ↦ 0
  have hnbrCol : ∀ (w x y : Fin 9),
      counterexampleG9.Adj w x → counterexampleG9.Adj w y → x ≠ y →
      nbrCol w x = nbrCol w y → counterexampleG9.Adj x y := by decide
  have hinj : Function.Injective (fun x : X ↦ nbrCol v x.1) := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hax : counterexampleG9.Adj v x.1 := by
      obtain ⟨_, w, ⟨i, rfl⟩, hadj⟩ := mem_openNeighborhoodSet_iff.mp (hXnbr x.1 x.2)
      have hi : i = 0 := Fin.ext (by omega)
      change counterexampleG9.Adj (p 0) x.1
      rw [← hi]; exact hadj
    have hay : counterexampleG9.Adj v y.1 := by
      obtain ⟨_, w, ⟨i, rfl⟩, hadj⟩ := mem_openNeighborhoodSet_iff.mp (hXnbr y.1 y.2)
      have hi : i = 0 := Fin.ext (by omega)
      change counterexampleG9.Adj (p 0) y.1
      rw [← hi]; exact hadj
    exact hXind x.2 y.2 hne' (hnbrCol v x.1 y.1 hax hay hne' hxy)
  have hX_le3 : X.card ≤ 3 := by
    have hle := Fintype.card_le_of_injective _ hinj
    simpa using hle
  omega

/-- `counterexampleG9` admits no ordered clique partition. -/
theorem counterexampleG9_not_hasOrderedCliquePartition :
    ¬ HasOrderedCliquePartition counterexampleG9 := by
  intro hP
  obtain ⟨m, ⟨P⟩⟩ := hasOrderedCliquePartition_iff.mp hP
  have h24 : counterexampleG9.Adj 2 4 := by decide
  have hd24 := P.abs_sub_le_one h24
  by_cases hEq : P.part 2 = P.part 4
  · -- Case 1: `P.part 2 = P.part 4 = c`. Every vertex in `{0, 3, 6, 8}` is adjacent to `2` or `4`,
    -- so all four lie in `{c - 1, c, c + 1}`, impossible since `{0, 3, 6, 8}` is independent.
    let c : ℕ := (P.part 2 : ℕ)
    have h02 := P.abs_sub_le_one (show counterexampleG9.Adj 0 2 by decide)
    have h32 := P.abs_sub_le_one (show counterexampleG9.Adj 3 2 by decide)
    have h62 := P.abs_sub_le_one (show counterexampleG9.Adj 6 2 by decide)
    have h84 := P.abs_sub_le_one (show counterexampleG9.Adj 8 4 by decide)
    have h4c : (P.part 4 : ℕ) = c := congrArg Fin.val hEq.symm
    have hne03 : P.part 0 ≠ P.part 3 := fun h ↦
      (show ¬ counterexampleG9.Adj 0 3 by decide) (P.adj_of_eq (by decide) h)
    have hne06 : P.part 0 ≠ P.part 6 := fun h ↦
      (show ¬ counterexampleG9.Adj 0 6 by decide) (P.adj_of_eq (by decide) h)
    have hne08 : P.part 0 ≠ P.part 8 := fun h ↦
      (show ¬ counterexampleG9.Adj 0 8 by decide) (P.adj_of_eq (by decide) h)
    have hne36 : P.part 3 ≠ P.part 6 := fun h ↦
      (show ¬ counterexampleG9.Adj 3 6 by decide) (P.adj_of_eq (by decide) h)
    have hne38 : P.part 3 ≠ P.part 8 := fun h ↦
      (show ¬ counterexampleG9.Adj 3 8 by decide) (P.adj_of_eq (by decide) h)
    have hne68 : P.part 6 ≠ P.part 8 := fun h ↦
      (show ¬ counterexampleG9.Adj 6 8 by decide) (P.adj_of_eq (by decide) h)
    have v03 : (P.part 0 : ℕ) ≠ (P.part 3 : ℕ) := fun h ↦ hne03 (Fin.ext h)
    have v06 : (P.part 0 : ℕ) ≠ (P.part 6 : ℕ) := fun h ↦ hne06 (Fin.ext h)
    have v08 : (P.part 0 : ℕ) ≠ (P.part 8 : ℕ) := fun h ↦ hne08 (Fin.ext h)
    have v36 : (P.part 3 : ℕ) ≠ (P.part 6 : ℕ) := fun h ↦ hne36 (Fin.ext h)
    have v38 : (P.part 3 : ℕ) ≠ (P.part 8 : ℕ) := fun h ↦ hne38 (Fin.ext h)
    have v68 : (P.part 6 : ℕ) ≠ (P.part 8 : ℕ) := fun h ↦ hne68 (Fin.ext h)
    omega
  · -- Case 2: `|P.part 2 - P.part 4| = 1`. Every vertex in `{1, 5, 7}` is adjacent to both `2`
    -- and `4`, forcing all three into `{P.part 2, P.part 4}`, impossible since `{1, 5, 7}` is
    -- independent of size 3.
    have h12 := P.abs_sub_le_one (show counterexampleG9.Adj 1 2 by decide)
    have h14 := P.abs_sub_le_one (show counterexampleG9.Adj 1 4 by decide)
    have h52 := P.abs_sub_le_one (show counterexampleG9.Adj 5 2 by decide)
    have h54 := P.abs_sub_le_one (show counterexampleG9.Adj 5 4 by decide)
    have h72 := P.abs_sub_le_one (show counterexampleG9.Adj 7 2 by decide)
    have h74 := P.abs_sub_le_one (show counterexampleG9.Adj 7 4 by decide)
    have v24 : (P.part 2 : ℕ) ≠ (P.part 4 : ℕ) := fun h ↦ hEq (Fin.ext h)
    have v15 : (P.part 1 : ℕ) ≠ (P.part 5 : ℕ) := fun h ↦
      (show ¬ counterexampleG9.Adj 1 5 by decide) (P.adj_of_eq (by decide) (Fin.ext h))
    have v17 : (P.part 1 : ℕ) ≠ (P.part 7 : ℕ) := fun h ↦
      (show ¬ counterexampleG9.Adj 1 7 by decide) (P.adj_of_eq (by decide) (Fin.ext h))
    have v57 : (P.part 5 : ℕ) ≠ (P.part 7 : ℕ) := fun h ↦
      (show ¬ counterexampleG9.Adj 5 7 by decide) (P.adj_of_eq (by decide) (Fin.ext h))
    omega

/-- `counterexampleG9` is not an Exactly Hittable Interval Graph (`EHIG`). -/
theorem counterexampleG9_not_ehig : ¬ IsExactlyHittableIntervalGraph counterexampleG9 := fun h ↦
  counterexampleG9_not_hasOrderedCliquePartition
    ((ehig_iff_hasOrderedCliquePartition counterexampleG9_isIntervalGraph).mp h)

/-- Even over *any* linear order `T`, `counterexampleG9` has no exactly hittable interval
representation. -/
theorem counterexampleG9_not_linearOrder_eh {T : Type*} [LinearOrder T]
    (M : LinearOrderIntervalModel counterexampleG9 T) : ¬ FamilyIsExactlyHittable M.interval := by
  intro hEH
  obtain ⟨S, hS⟩ := familyIsExactlyHittable_iff.mp hEH
  exact counterexampleG9_not_hasOrderedCliquePartition
    (hasOrderedCliquePartition_of_linearOrderIntervalModel M S hS)

/-- **Disproof of Theorem 1 (`thm:EHInterGraphs`, `main.tex:104-106`)** under all standing
hypotheses (finite, connected, interval, twin-free): being $\mathcal{F}$-free does not imply
being an `EHIG`. -/
theorem not_thm_EHInterGraphs_connected_twinFree :
    ¬ (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.Connected → IsIntervalGraph G → IsTwinFree G →
      (IsExactlyHittableIntervalGraph G ↔ ¬ ContainsForbiddenStructure G)) := by
  intro hAll
  have hiff := hAll counterexampleG9 counterexampleG9_connected
    counterexampleG9_isIntervalGraph counterexampleG9_isTwinFree
  exact counterexampleG9_not_ehig (hiff.mpr counterexampleG9_not_containsForbiddenStructure)

/-- **Disproof of Theorem 1 (`thm:EHInterGraphs`, `main.tex:104-106`)** as stated literally in the
paper. -/
theorem not_thm_EHInterGraphs :
    ¬ (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      IsIntervalGraph G →
      (IsExactlyHittableIntervalGraph G ↔ ¬ ContainsForbiddenStructure G)) := fun hAll ↦
  not_thm_EHInterGraphs_connected_twinFree fun G _ hInt _ ↦ hAll G hInt

end CounterexampleG9

/-! ### 3. Faithful Specification of Algorithm 1 (`algo:constructP`, `main.tex:339-369`) -/

section AlgorithmOneSpec

variable {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}

/-- Faithful specification of lines 1–7 (initialization) of Algorithm 1 (`algo:constructP`,
`main.tex:348-354`). -/
def IsAlgo1Init (hQ : IsCliqueOrdering G t Q) (ht : 0 < t)
    (v₁ : V) (C₁ : Finset (Fin t)) (r₁ r₁' : Fin t) : Prop :=
  v₁ ∈ Q ⟨0, ht⟩ ∧
  (∀ w ∈ Q ⟨0, ht⟩, rightCliqueIdx hQ w ≤ rightCliqueIdx hQ v₁) ∧
  r₁ = rightCliqueIdx hQ v₁ ∧
  IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v₁) C₁ ∧
  r₁' ∈ C₁ ∧ r₁' < r₁ ∧ ∀ k ∈ C₁, k < r₁ → k ≤ r₁'

theorem isAlgo1Init_iff {hQ : IsCliqueOrdering G t Q} {ht : 0 < t}
    {v₁ : V} {C₁ : Finset (Fin t)} {r₁ r₁' : Fin t} :
    IsAlgo1Init hQ ht v₁ C₁ r₁ r₁' ↔
      v₁ ∈ Q ⟨0, ht⟩ ∧
      (∀ w ∈ Q ⟨0, ht⟩, rightCliqueIdx hQ w ≤ rightCliqueIdx hQ v₁) ∧
      r₁ = rightCliqueIdx hQ v₁ ∧
      IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v₁) C₁ ∧
      r₁' ∈ C₁ ∧ r₁' < r₁ ∧ ∀ k ∈ C₁, k < r₁ → k ≤ r₁' :=
  Iff.rfl

/-- Faithful specification of one while-loop iteration (lines 8–15) of Algorithm 1
(`algo:constructP`, `main.tex:355-364`). -/
def IsAlgo1Step (hQ : IsCliqueOrdering G t Q)
    (r_prev r'_prev : Fin t) (CC_prev : Finset (Fin t))
    (v_next : V) (r_next : Fin t) (CC_next : Finset (Fin t)) (r'_next : Fin t) : Prop :=
  (r_prev : ℕ) + 1 < t ∧
  v_next ∈ Q r_prev ∧ v_next ∉ Q r'_prev ∧
  (∀ w ∈ Q r_prev, w ∉ Q r'_prev → rightCliqueIdx hQ w ≤ rightCliqueIdx hQ v_next) ∧
  r_next = rightCliqueIdx hQ v_next ∧
  (∃ C_seg : Finset (Fin t),
    IsMinMaximalCliqueCoverOf Q
      (⋃ k : Fin t, if r_prev < k ∧ k ≤ r_next then Q k else ∅) C_seg ∧
    CC_next = CC_prev ∪ C_seg) ∧
  r'_next ∈ CC_next ∧ r'_next < r_next ∧ ∀ k ∈ CC_next, k < r_next → k ≤ r'_next

theorem isAlgo1Step_iff {hQ : IsCliqueOrdering G t Q}
    {r_prev r'_prev : Fin t} {CC_prev : Finset (Fin t)}
    {v_next : V} {r_next : Fin t} {CC_next : Finset (Fin t)} {r'_next : Fin t} :
    IsAlgo1Step hQ r_prev r'_prev CC_prev v_next r_next CC_next r'_next ↔
      (r_prev : ℕ) + 1 < t ∧
      v_next ∈ Q r_prev ∧ v_next ∉ Q r'_prev ∧
      (∀ w ∈ Q r_prev, w ∉ Q r'_prev → rightCliqueIdx hQ w ≤ rightCliqueIdx hQ v_next) ∧
      r_next = rightCliqueIdx hQ v_next ∧
      (∃ C_seg : Finset (Fin t),
        IsMinMaximalCliqueCoverOf Q
          (⋃ k : Fin t, if r_prev < k ∧ k ≤ r_next then Q k else ∅) C_seg ∧
        CC_next = CC_prev ∪ C_seg) ∧
      r'_next ∈ CC_next ∧ r'_next < r_next ∧ ∀ k ∈ CC_next, k < r_next → k ≤ r'_next :=
  Iff.rfl

end AlgorithmOneSpec

/-! ### 4. Counterexample 2: Algorithm 1 (`algo:constructP`) Stalls on `counterexampleG6` -/

section CounterexampleG6

/-- Left endpoints of `G_6` on `Fin 4`. -/
def g6Left : Fin 6 → Fin 4 := ![0, 0, 1, 1, 2, 3]

/-- Right endpoints of `G_6` on `Fin 4`. -/
def g6Right : Fin 6 → Fin 4 := ![0, 2, 1, 3, 2, 3]

/-- The 6-vertex connected, twin-free, $\mathcal{F}$-free `EHIG` on which Algorithm 1
(`algo:constructP`, `main.tex:339-369`) stalls without reaching `Q_t`. -/
def counterexampleG6 : SimpleGraph (Fin 6) :=
  graphOfIntervals g6Left g6Right

private instance : DecidableRel counterexampleG6.Adj := fun u v ↦ by
  unfold counterexampleG6 graphOfIntervals
  infer_instance

/-- Explicit linear ordering of the 4 maximal cliques of `counterexampleG6`:
`Q0 = {0,1}`, `Q1 = {1,2,3}`, `Q2 = {1,3,4}`, `Q3 = {3,5}`. -/
def g6CliquesDec : Fin 4 → Fin 6 → Bool
  | ⟨0, _⟩ => ![true, true, false, false, false, false]
  | ⟨1, _⟩ => ![false, true, true, true, false, false]
  | ⟨2, _⟩ => ![false, true, false, true, true, false]
  | ⟨3, _⟩ => ![false, false, false, true, false, true]

/-- Maximal-clique ordering `Q_0, ..., Q_3` of `counterexampleG6`. -/
def g6Cliques (i : Fin 4) : Set (Fin 6) := {v : Fin 6 | g6CliquesDec i v = true}

private instance (i : Fin 4) : DecidablePred (· ∈ g6Cliques i) := fun v ↦ by
  unfold g6Cliques; change Decidable (g6CliquesDec i v = true); infer_instance

theorem counterexampleG6_isIntervalGraph : IsIntervalGraph counterexampleG6 :=
  isIntervalGraph_ofIntervals g6Left g6Right (by decide)

theorem counterexampleG6_connected : counterexampleG6.Connected := by
  have hreach1 : ∀ v : Fin 6, counterexampleG6.Reachable v 1 := by
    intro v
    have h13 : counterexampleG6.Adj 1 3 := by decide
    have h35 : counterexampleG6.Adj 3 5 := by decide
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
    · exact Adj.reachable h13.symm
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable h35.symm).trans (Adj.reachable h13.symm)
  exact Connected.mk fun u v ↦ (hreach1 u).trans (hreach1 v).symm

theorem counterexampleG6_isTwinFree : IsTwinFree counterexampleG6 :=
  isTwinFree_of_closedNbr_witness (by decide)

theorem counterexampleG6_is_ehig : IsExactlyHittableIntervalGraph counterexampleG6 := by
  rw [ehig_iff_hasOrderedCliquePartition counterexampleG6_isIntervalGraph,
    hasOrderedCliquePartition_iff]
  let P : OrderedCliquePartition counterexampleG6 4 :=
    { part := ![0, 1, 1, 2, 2, 3]
      adj_of_eq := by decide
      dist_le_one := by decide }
  exact ⟨4, ⟨P⟩⟩

theorem counterexampleG6_not_containsForbiddenStructure :
    ¬ ContainsForbiddenStructure counterexampleG6 := fun hF ↦
  lem_necFbIntGraph counterexampleG6_isIntervalGraph hF counterexampleG6_is_ehig

theorem counterexampleG6_cliqueOrdering : IsCliqueOrdering counterexampleG6 4 g6Cliques :=
  isCliqueOrdering_of_intervals (by decide) (by decide) g6CliquesDec (fun _ _ ↦ Iff.rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g6_rightCliqueIdx (v : Fin 6) :
    rightCliqueIdx counterexampleG6_cliqueOrdering v = g6Right v := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : v ∈ g6Cliques (rightCliqueIdx counterexampleG6_cliqueOrdering v) :=
      rightCliqueIdx_mem counterexampleG6_cliqueOrdering v
    have hchk : ∀ (v : Fin 6) (i : Fin 4), g6Right v < i → g6CliquesDec i v = false := by decide
    have := hchk v _ hgt
    change g6CliquesDec _ v = true at hmem
    simp [this] at hmem
  · exact le_rightCliqueIdx_of_mem counterexampleG6_cliqueOrdering
      (show g6CliquesDec (g6Right v) v = true by revert v; decide)

/-- **Disproof of progress/termination of Algorithm 1 (`algo:constructP`, `main.tex:339-369`)**:
On the connected, twin-free, $\mathcal{F}$-free `EHIG` `counterexampleG6`, every valid
initialization `(v₁, C₁, r₁, r₁')` has `r₁ = 2 < 3` (while-loop continues), and EVERY candidate
vertex `w ∈ Q_{r₁} \ Q_{r₁'}` satisfies `rightCliqueIdx w = r₁`, so Algorithm 1 makes zero
progress and never reaches `Q_t`. -/
theorem algo1_stalls_on_G6 {v₁ : Fin 6} {C₁ : Finset (Fin 4)} {r₁ r₁' : Fin 4}
    (hinit : IsAlgo1Init counterexampleG6_cliqueOrdering (by decide) v₁ C₁ r₁ r₁') :
    (r₁ : ℕ) + 1 < 4 ∧
    ∀ w ∈ g6Cliques r₁, w ∉ g6Cliques r₁' →
      rightCliqueIdx counterexampleG6_cliqueOrdering w = r₁ := by
  obtain ⟨hv₁Q0, hv₁max, hr₁_eq, hC₁, hr₁'_mem, hr₁'_lt, hr₁'_prev⟩ := isAlgo1Init_iff.mp hinit
  -- `Q 0 = {0, 1}` and `r(0) = 0 < 2 = r(1)`, so `v₁ = 1` and `r₁ = 2`.
  have hv₁_eq : v₁ = 1 := by
    have h1Q0 : (1 : Fin 6) ∈ g6Cliques 0 := by decide
    have hle := hv₁max 1 h1Q0
    rw [g6_rightCliqueIdx, g6_rightCliqueIdx] at hle
    change g6CliquesDec 0 v₁ = true at hv₁Q0
    fin_cases v₁ <;> simp_all [g6CliquesDec, g6Right]
  subst hv₁_eq
  have hr₁_val : r₁ = 2 := by rw [hr₁_eq, g6_rightCliqueIdx]; rfl
  subst hr₁_val
  -- Every maximal clique cover of `N[1] = {0,1,2,3,4}` contains `0, 1, 2` (since `0 ∈ Q0` only,
  -- `2 ∈ Q1` only, `4 ∈ Q2` only), so `r₁' = 1`.
  obtain ⟨hsub, hcov⟩ := isMaximalCliqueCoverOf_iff.mp (isMinMaximalCliqueCoverOf_iff.mp hC₁).1
  have h1_in_C₁ : (1 : Fin 4) ∈ C₁ := by
    have h2nbr : (2 : Fin 6) ∈ closedNeighborhoodSet counterexampleG6 1 :=
      mem_closedNeighborhoodSet_iff.mpr (Or.inr (show counterexampleG6.Adj 1 2 by decide))
    obtain ⟨k, hkC₁, h2k⟩ := Set.mem_iUnion₂.mp (hcov h2nbr)
    have hk_eq : k = 1 := by
      change g6CliquesDec k 2 = true at h2k
      fin_cases k <;> simp [g6CliquesDec] at h2k ⊢
    exact hk_eq ▸ hkC₁
  have hr₁'_eq : r₁' = 1 := by
    have hle := hr₁'_prev 1 h1_in_C₁ (by decide)
    have hlt : (r₁' : ℕ) < 2 := hr₁'_lt
    have hge : 1 ≤ (r₁' : ℕ) := hle
    exact Fin.ext (by omega)
  subst hr₁'_eq
  refine ⟨by decide, fun w hw2 hw1 ↦ ?_⟩
  change g6CliquesDec 2 w = true at hw2
  change ¬ g6CliquesDec 1 w = true at hw1
  rw [g6_rightCliqueIdx]
  fin_cases w <;> simp [g6CliquesDec, g6Right] at hw2 hw1 ⊢

/-- **Universal disproof of Algorithm 1 progress (`algo:constructP`, `main.tex:339-369`)**:
Even on finite, connected, twin-free, $\mathcal{F}$-free `EHIG`s, a valid Algorithm 1
initialization with `Q_r^1 ≠ Q_t` need not admit any candidate in `Q_r^1 \ Q_{r'}^1` whose right
endpoint strictly advances past `Q_r^1`. -/
theorem not_algo1_always_advances :
    ¬ (∀ {V : Type} [Finite V] (G : SimpleGraph V) (t : ℕ) (ht : 0 < t)
      (Q : Fin t → Set V) (hQ : IsCliqueOrdering G t Q),
      G.Connected → IsTwinFree G → ¬ ContainsForbiddenStructure G →
      IsExactlyHittableIntervalGraph G →
      ∀ (v₁ : V) (C₁ : Finset (Fin t)) (r₁ r₁' : Fin t),
        IsAlgo1Init hQ ht v₁ C₁ r₁ r₁' → (r₁ : ℕ) + 1 < t →
        ∃ w ∈ Q r₁, w ∉ Q r₁' ∧ r₁ < rightCliqueIdx hQ w) := by
  intro hAll
  have hC₁ : IsMinMaximalCliqueCoverOf g6Cliques (closedNeighborhoodSet counterexampleG6 1)
      {0, 1, 2} := by
    rw [isMinMaximalCliqueCoverOf_iff]
    refine ⟨isMaximalCliqueCoverOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i hi w hw
      rw [mem_closedNeighborhoodSet_iff]
      change g6CliquesDec i w = true at hw
      have hchk : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → ∀ u : Fin 6,
          g6CliquesDec j u = true → u = 1 ∨ counterexampleG6.Adj 1 u := by decide
      exact hchk i hi w hw
    · intro w hw
      rw [mem_closedNeighborhoodSet_iff] at hw
      refine Set.mem_iUnion₂.mpr ?_
      fin_cases w
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
    · intro J hJ
      obtain ⟨_, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hJ
      have h0 : (0 : Fin 4) ∈ J := by
        obtain ⟨k, hkJ, h0k⟩ := Set.mem_iUnion₂.mp
          (hcov (mem_closedNeighborhoodSet_iff.mpr
            (Or.inr (show counterexampleG6.Adj 1 0 by decide))))
        change g6CliquesDec k 0 = true at h0k
        have hk0 : k = 0 := by fin_cases k <;> simp [g6CliquesDec] at h0k ⊢
        exact hk0 ▸ hkJ
      have h1 : (1 : Fin 4) ∈ J := by
        obtain ⟨k, hkJ, h2k⟩ := Set.mem_iUnion₂.mp
          (hcov (mem_closedNeighborhoodSet_iff.mpr
            (Or.inr (show counterexampleG6.Adj 1 2 by decide))))
        change g6CliquesDec k 2 = true at h2k
        have hk1 : k = 1 := by fin_cases k <;> simp [g6CliquesDec] at h2k ⊢
        exact hk1 ▸ hkJ
      have h2 : (2 : Fin 4) ∈ J := by
        obtain ⟨k, hkJ, h4k⟩ := Set.mem_iUnion₂.mp
          (hcov (mem_closedNeighborhoodSet_iff.mpr
            (Or.inr (show counterexampleG6.Adj 1 4 by decide))))
        change g6CliquesDec k 4 = true at h4k
        have hk2 : k = 2 := by fin_cases k <;> simp [g6CliquesDec] at h4k ⊢
        exact hk2 ▸ hkJ
      have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ J := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact Finset.card_le_card hsub
  have hinit : IsAlgo1Init counterexampleG6_cliqueOrdering (by decide) 1 {0, 1, 2} 2 1 := by
    rw [isAlgo1Init_iff]
    refine ⟨by decide, fun w hw ↦ ?_, by rw [g6_rightCliqueIdx]; rfl, hC₁,
      by decide, by decide, fun k hk hlt ↦ ?_⟩
    · rw [g6_rightCliqueIdx, g6_rightCliqueIdx]
      change g6CliquesDec 0 w = true at hw
      fin_cases w <;> simp [g6CliquesDec, g6Right] at hw ⊢
    · fin_cases k <;> simp at hk hlt ⊢
  obtain ⟨w, hw2, hw1, hlt⟩ := hAll counterexampleG6 4 (by decide) g6Cliques
    counterexampleG6_cliqueOrdering counterexampleG6_connected counterexampleG6_isTwinFree
    counterexampleG6_not_containsForbiddenStructure counterexampleG6_is_ehig
    1 {0, 1, 2} 2 1 hinit (by decide)
  have heq := (algo1_stalls_on_G6 hinit).2 w hw2 hw1
  exact lt_irrefl _ (heq ▸ hlt)

end CounterexampleG6

/-! ### 5. Counterexample 3: Refutation of `lem:forbtwofive` and `claim:forbgeneral` -/

section CounterexampleS22

/-- Left endpoints of the 6-vertex double star `S_{2,2}` on `Fin 5`. -/
def s22Left : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]

/-- Right endpoints of the 6-vertex double star `S_{2,2}` on `Fin 5`. -/
def s22Right : Fin 6 → Fin 5 := ![0, 2, 1, 4, 3, 4]

/-- The 6-vertex connected, twin-free, $\mathcal{F}$-free `EHIG` double star `S_{2,2}` refuting
Lemma `lem:forbtwofive` (`main.tex:396-398`) and Lemma `claim:forbgeneral` (`main.tex:455-457`). -/
def doubleStarS22 : SimpleGraph (Fin 6) :=
  graphOfIntervals s22Left s22Right

private instance : DecidableRel doubleStarS22.Adj := fun u v ↦ by
  unfold doubleStarS22 graphOfIntervals
  infer_instance

/-- Explicit linear ordering of the 5 maximal cliques of `doubleStarS22`:
`Q0 = {0,1}`, `Q1 = {1,2}`, `Q2 = {1,3}`, `Q3 = {3,4}`, `Q4 = {3,5}`. -/
def s22CliquesDec : Fin 5 → Fin 6 → Bool
  | ⟨0, _⟩ => ![true, true, false, false, false, false]
  | ⟨1, _⟩ => ![false, true, true, false, false, false]
  | ⟨2, _⟩ => ![false, true, false, true, false, false]
  | ⟨3, _⟩ => ![false, false, false, true, true, false]
  | ⟨4, _⟩ => ![false, false, false, true, false, true]

/-- Maximal-clique ordering `Q_0, ..., Q_4` of `doubleStarS22`. -/
def s22Cliques (i : Fin 5) : Set (Fin 6) := {v : Fin 6 | s22CliquesDec i v = true}

private instance (i : Fin 5) : DecidablePred (· ∈ s22Cliques i) := fun v ↦ by
  unfold s22Cliques; change Decidable (s22CliquesDec i v = true); infer_instance

theorem doubleStarS22_isIntervalGraph : IsIntervalGraph doubleStarS22 :=
  isIntervalGraph_ofIntervals s22Left s22Right (by decide)

theorem doubleStarS22_connected : doubleStarS22.Connected := by
  have hreach1 : ∀ v : Fin 6, doubleStarS22.Reachable v 1 := by
    intro v
    have h13 : doubleStarS22.Adj 1 3 := by decide
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
    · exact Adj.reachable h13.symm
    · exact (Adj.reachable (show doubleStarS22.Adj 4 3 by decide)).trans (Adj.reachable h13.symm)
    · exact (Adj.reachable (show doubleStarS22.Adj 5 3 by decide)).trans (Adj.reachable h13.symm)
  exact Connected.mk fun u v ↦ (hreach1 u).trans (hreach1 v).symm

theorem doubleStarS22_isTwinFree : IsTwinFree doubleStarS22 :=
  isTwinFree_of_closedNbr_witness (by decide)

theorem doubleStarS22_is_ehig : IsExactlyHittableIntervalGraph doubleStarS22 := by
  rw [ehig_iff_hasOrderedCliquePartition doubleStarS22_isIntervalGraph,
    hasOrderedCliquePartition_iff]
  let P : OrderedCliquePartition doubleStarS22 4 :=
    { part := ![0, 1, 1, 2, 2, 3]
      adj_of_eq := by decide
      dist_le_one := by decide }
  exact ⟨4, ⟨P⟩⟩

theorem doubleStarS22_not_containsForbiddenStructure :
    ¬ ContainsForbiddenStructure doubleStarS22 := fun hF ↦
  lem_necFbIntGraph doubleStarS22_isIntervalGraph hF doubleStarS22_is_ehig

theorem doubleStarS22_cliqueOrdering : IsCliqueOrdering doubleStarS22 5 s22Cliques :=
  isCliqueOrdering_of_intervals (by decide) (by decide) s22CliquesDec (fun _ _ ↦ Iff.rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma s22_rightCliqueIdx (v : Fin 6) :
    rightCliqueIdx doubleStarS22_cliqueOrdering v = s22Right v := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : v ∈ s22Cliques (rightCliqueIdx doubleStarS22_cliqueOrdering v) :=
      rightCliqueIdx_mem doubleStarS22_cliqueOrdering v
    have hchk : ∀ (v : Fin 6) (i : Fin 5), s22Right v < i → s22CliquesDec i v = false := by decide
    have := hchk v _ hgt
    change s22CliquesDec _ v = true at hmem
    simp [this] at hmem
  · exact le_rightCliqueIdx_of_mem doubleStarS22_cliqueOrdering
      (show s22CliquesDec (s22Right v) v = true by revert v; decide)

/-- The unique minimum maximal-clique cover of `N[1]` in `doubleStarS22` is `{0, 1, 2}` (size 3). -/
theorem doubleStarS22_minCover_v1 :
    IsMinMaximalCliqueCoverOf s22Cliques (closedNeighborhoodSet doubleStarS22 1) {0, 1, 2} := by
  rw [isMinMaximalCliqueCoverOf_iff]
  refine ⟨isMaximalCliqueCoverOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i hi w hw
    rw [mem_closedNeighborhoodSet_iff]
    change s22CliquesDec i w = true at hw
    have hchk : ∀ j : Fin 5, j ∈ ({0, 1, 2} : Finset (Fin 5)) → ∀ u : Fin 6,
        s22CliquesDec j u = true → u = 1 ∨ doubleStarS22.Adj 1 u := by decide
    exact hchk i hi w hw
  · intro w hw
    rw [mem_closedNeighborhoodSet_iff] at hw
    refine Set.mem_iUnion₂.mpr ?_
    fin_cases w
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
    · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
  · intro J hJ
    obtain ⟨_, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hJ
    have h0 : (0 : Fin 5) ∈ J := by
      obtain ⟨k, hkJ, h0k⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_closedNeighborhoodSet_iff.mpr (Or.inr (show doubleStarS22.Adj 1 0 by decide))))
      change s22CliquesDec k 0 = true at h0k
      have hk0 : k = 0 := by fin_cases k <;> simp [s22CliquesDec] at h0k ⊢
      exact hk0 ▸ hkJ
    have h1 : (1 : Fin 5) ∈ J := by
      obtain ⟨k, hkJ, h2k⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_closedNeighborhoodSet_iff.mpr (Or.inr (show doubleStarS22.Adj 1 2 by decide))))
      change s22CliquesDec k 2 = true at h2k
      have hk1 : k = 1 := by fin_cases k <;> simp [s22CliquesDec] at h2k ⊢
      exact hk1 ▸ hkJ
    have h2 : (2 : Fin 5) ∈ J := by
      obtain ⟨k, hkJ, h3k⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_closedNeighborhoodSet_iff.mpr (Or.inr (show doubleStarS22.Adj 1 3 by decide))))
      change s22CliquesDec k 3 = true at h3k
      have hsub := (isMaximalCliqueCoverOf_iff.mp hJ).1 k hkJ
      have h1k : (1 : Fin 6) ∈ s22Cliques k :=
        (clique_subset_closedNeighborhood_iff doubleStarS22_cliqueOrdering).mp hsub
      change s22CliquesDec k 1 = true at h1k
      have hk2 : k = 2 := by fin_cases k <;> simp [s22CliquesDec] at h3k h1k ⊢
      exact hk2 ▸ hkJ
    have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ J := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact Finset.card_le_card hsub

/-- The unique minimum maximal-clique cover of `N[3]` in `doubleStarS22` is `{2, 3, 4}` (size 3). -/
theorem doubleStarS22_minCover_v3 :
    IsMinMaximalCliqueCoverOf s22Cliques (closedNeighborhoodSet doubleStarS22 3) {2, 3, 4} := by
  rw [isMinMaximalCliqueCoverOf_iff]
  refine ⟨isMaximalCliqueCoverOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i hi w hw
    rw [mem_closedNeighborhoodSet_iff]
    change s22CliquesDec i w = true at hw
    have hchk : ∀ j : Fin 5, j ∈ ({2, 3, 4} : Finset (Fin 5)) → ∀ u : Fin 6,
        s22CliquesDec j u = true → u = 3 ∨ doubleStarS22.Adj 3 u := by decide
    exact hchk i hi w hw
  · intro w hw
    rw [mem_closedNeighborhoodSet_iff] at hw
    refine Set.mem_iUnion₂.mpr ?_
    fin_cases w
    · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
    · exact ⟨2, by decide, by decide⟩
    · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  · intro J hJ
    obtain ⟨hsubJ, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hJ
    have h2 : (2 : Fin 5) ∈ J := by
      obtain ⟨k, hkJ, h1k⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_closedNeighborhoodSet_iff.mpr (Or.inr (show doubleStarS22.Adj 3 1 by decide))))
      change s22CliquesDec k 1 = true at h1k
      have h3k : (3 : Fin 6) ∈ s22Cliques k :=
        (clique_subset_closedNeighborhood_iff doubleStarS22_cliqueOrdering).mp (hsubJ k hkJ)
      change s22CliquesDec k 3 = true at h3k
      have hk2 : k = 2 := by fin_cases k <;> simp [s22CliquesDec] at h1k h3k ⊢
      exact hk2 ▸ hkJ
    have h3 : (3 : Fin 5) ∈ J := by
      obtain ⟨k, hkJ, h4k⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_closedNeighborhoodSet_iff.mpr (Or.inr (show doubleStarS22.Adj 3 4 by decide))))
      change s22CliquesDec k 4 = true at h4k
      have hk3 : k = 3 := by fin_cases k <;> simp [s22CliquesDec] at h4k ⊢
      exact hk3 ▸ hkJ
    have h4 : (4 : Fin 5) ∈ J := by
      obtain ⟨k, hkJ, h5k⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_closedNeighborhoodSet_iff.mpr (Or.inr (show doubleStarS22.Adj 3 5 by decide))))
      change s22CliquesDec k 5 = true at h5k
      have hk4 : k = 4 := by fin_cases k <;> simp [s22CliquesDec] at h5k ⊢
      exact hk4 ▸ hkJ
    have hsub : ({2, 3, 4} : Finset (Fin 5)) ⊆ J := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact Finset.card_le_card hsub

/-- Valid terminating 2-vertex Algorithm 1 run on `doubleStarS22`: `v₁ = 1`, `v₂ = 3`, reaching
`Q_4 = Q_t`. -/
theorem doubleStarS22_algo1_run :
    IsAlgo1Init doubleStarS22_cliqueOrdering (by decide) 1 {0, 1, 2} 2 1 ∧
    IsAlgo1Step doubleStarS22_cliqueOrdering 2 1 {0, 1, 2} 3 4 {0, 1, 2, 3, 4} 3 := by
  constructor
  · rw [isAlgo1Init_iff]
    refine ⟨by decide, fun w hw ↦ ?_, by rw [s22_rightCliqueIdx]; rfl,
      doubleStarS22_minCover_v1, by decide, by decide, fun k hk hlt ↦ ?_⟩
    · rw [s22_rightCliqueIdx, s22_rightCliqueIdx]
      change s22CliquesDec 0 w = true at hw
      fin_cases w <;> simp [s22CliquesDec, s22Right] at hw ⊢
    · fin_cases k <;> simp at hk hlt ⊢
  · rw [isAlgo1Step_iff]
    refine ⟨by decide, by decide, by decide, fun w hw2 hw1 ↦ ?_,
      by rw [s22_rightCliqueIdx]; rfl, ?_, by decide, by decide, fun k hk hlt ↦ ?_⟩
    · rw [s22_rightCliqueIdx, s22_rightCliqueIdx]
      change s22CliquesDec 2 w = true at hw2
      change ¬ s22CliquesDec 1 w = true at hw1
      fin_cases w <;> simp [s22CliquesDec, s22Right] at hw2 hw1 ⊢
    · refine ⟨{3, 4}, ?_, by decide⟩
      rw [isMinMaximalCliqueCoverOf_iff]
      refine ⟨isMaximalCliqueCoverOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro i hi w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rcases hi with rfl | rfl <;> simp [hw]
      · intro w hw
        obtain ⟨k, hkw⟩ := Set.mem_iUnion.mp hw
        by_cases hk : (2 : Fin 5) < k ∧ k ≤ 4
        · simp only [hk, and_self, ↓reduceIte] at hkw
          refine Set.mem_iUnion₂.mpr ⟨k, ?_, hkw⟩
          fin_cases k <;> simp at hk ⊢
        · simp only [hk, ↓reduceIte] at hkw; exact hkw.elim
      · intro J hJ
        obtain ⟨_, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hJ
        have h4in : (4 : Fin 6) ∈
            ⋃ k : Fin 5, if (2 : Fin 5) < k ∧ k ≤ 4 then s22Cliques k else ∅ := by
          refine Set.mem_iUnion.mpr ⟨3, ?_⟩
          have hc : (2 : Fin 5) < 3 ∧ (3 : Fin 5) ≤ 4 := by decide
          simp only [hc, and_self, ↓reduceIte]
          decide
        have h5in : (5 : Fin 6) ∈
            ⋃ k : Fin 5, if (2 : Fin 5) < k ∧ k ≤ 4 then s22Cliques k else ∅ := by
          refine Set.mem_iUnion.mpr ⟨4, ?_⟩
          have hc : (2 : Fin 5) < 4 ∧ (4 : Fin 5) ≤ 4 := by decide
          simp only [hc, and_self, ↓reduceIte]
          decide
        obtain ⟨k3, hk3J, h4k3⟩ := Set.mem_iUnion₂.mp (hcov h4in)
        obtain ⟨k4, hk4J, h5k4⟩ := Set.mem_iUnion₂.mp (hcov h5in)
        change s22CliquesDec k3 4 = true at h4k3
        change s22CliquesDec k4 5 = true at h5k4
        have hk3_eq : k3 = 3 := by fin_cases k3 <;> simp [s22CliquesDec] at h4k3 ⊢
        have hk4_eq : k4 = 4 := by fin_cases k4 <;> simp [s22CliquesDec] at h5k4 ⊢
        have hsub : ({3, 4} : Finset (Fin 5)) ⊆ J := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hk3_eq ▸ hk3J
          · exact hk4_eq ▸ hk4J
        exact Finset.card_le_card hsub
    · fin_cases k <;> simp at hk hlt ⊢

/-- **Disproof of Lemma `lem:forbtwofive` (`main.tex:396-398`)**: Even on a connected, twin-free,
$\mathcal{F}$-free `EHIG` where Algorithm 1 terminates cleanly in one step (`P = [v₁, v₂]`),
consecutive path vertices can both satisfy `|C(N[v₁])| = 3` and `|C(N[v₂])| = 3` (violating
`|C(N[v_{i+1}])| ≤ 2`). -/
theorem not_lem_forbtwofive :
    ∃ (G : SimpleGraph (Fin 6)) (t : ℕ) (ht : 0 < t) (Q : Fin t → Set (Fin 6))
      (hQ : IsCliqueOrdering G t Q) (v₁ v₂ : Fin 6) (C₁ C₂ CC₂ : Finset (Fin t))
      (r₁ r₁' r₂ r₂' : Fin t),
      G.Connected ∧ IsTwinFree G ∧ ¬ ContainsForbiddenStructure G ∧
      IsExactlyHittableIntervalGraph G ∧
      IsAlgo1Init hQ ht v₁ C₁ r₁ r₁' ∧
      IsAlgo1Step hQ r₁ r₁' C₁ v₂ r₂ CC₂ r₂' ∧
      (r₂ : ℕ) + 1 = t ∧
      IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v₂) C₂ ∧
      C₁.card = 3 ∧ ¬ C₂.card ≤ 2 :=
  ⟨doubleStarS22, 5, by decide, s22Cliques, doubleStarS22_cliqueOrdering,
    1, 3, {0, 1, 2}, {2, 3, 4}, {0, 1, 2, 3, 4}, 2, 1, 4, 3,
    doubleStarS22_connected, doubleStarS22_isTwinFree,
    doubleStarS22_not_containsForbiddenStructure, doubleStarS22_is_ehig,
    doubleStarS22_algo1_run.1, doubleStarS22_algo1_run.2, by decide,
    doubleStarS22_minCover_v3, by decide, by decide⟩

/-- **Disproof of Lemma `claim:forbgeneral` (`main.tex:455-457`)**: The terminating Algorithm 1
path `P = [1, 3]` on `doubleStarS22` contains two distinct vertices with `|C(N[v])| = 3`. -/
theorem not_claim_forbgeneral :
    ∃ (G : SimpleGraph (Fin 6)) (t : ℕ) (ht : 0 < t) (Q : Fin t → Set (Fin 6))
      (hQ : IsCliqueOrdering G t Q) (v₁ v₂ : Fin 6) (C₁ C₂ CC₂ : Finset (Fin t))
      (r₁ r₁' r₂ r₂' : Fin t),
      G.Connected ∧ IsTwinFree G ∧ ¬ ContainsForbiddenStructure G ∧
      IsExactlyHittableIntervalGraph G ∧
      IsAlgo1Init hQ ht v₁ C₁ r₁ r₁' ∧
      IsAlgo1Step hQ r₁ r₁' C₁ v₂ r₂ CC₂ r₂' ∧
      (r₂ : ℕ) + 1 = t ∧
      v₁ ≠ v₂ ∧
      IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v₁) C₁ ∧
      IsMinMaximalCliqueCoverOf Q (closedNeighborhoodSet G v₂) C₂ ∧
      C₁.card = 3 ∧ C₂.card = 3 :=
  ⟨doubleStarS22, 5, by decide, s22Cliques, doubleStarS22_cliqueOrdering,
    1, 3, {0, 1, 2}, {2, 3, 4}, {0, 1, 2, 3, 4}, 2, 1, 4, 3,
    doubleStarS22_connected, doubleStarS22_isTwinFree,
    doubleStarS22_not_containsForbiddenStructure, doubleStarS22_is_ehig,
    doubleStarS22_algo1_run.1, doubleStarS22_algo1_run.2, by decide,
    by decide, doubleStarS22_minCover_v1, doubleStarS22_minCover_v3, by decide, by decide⟩

end CounterexampleS22

/-! ### 6. Counterexample 4: Refutation of the Triple-Intersection Claim (`main.tex:521-523`) -/

section CounterexampleG7

/-- Left endpoints of `G_7` on `Fin 5`. -/
def g7Left : Fin 7 → Fin 5 := ![0, 0, 0, 1, 2, 3, 4]

/-- Right endpoints of `G_7` on `Fin 5`. -/
def g7Right : Fin 7 → Fin 5 := ![0, 1, 2, 4, 4, 3, 4]

/-- The 7-vertex connected, twin-free, $\mathcal{F}$-free `EHIG` `G_7` refuting the Claim at
`main.tex:521-523` (`|K_{i-1} ∩ K_i ∩ K_{i+1}| ≤ 1`). -/
def counterexampleG7 : SimpleGraph (Fin 7) :=
  graphOfIntervals g7Left g7Right

private instance : DecidableRel counterexampleG7.Adj := fun u v ↦ by
  unfold counterexampleG7 graphOfIntervals
  infer_instance

/-- Explicit linear ordering of the 5 maximal cliques of `counterexampleG7`:
`Q0 = {0,1,2}`, `Q1 = {1,2,3}`, `Q2 = {2,3,4}`, `Q3 = {3,4,5}`, `Q4 = {3,4,6}`. -/
def g7CliquesDec : Fin 5 → Fin 7 → Bool
  | ⟨0, _⟩ => ![true, true, true, false, false, false, false]
  | ⟨1, _⟩ => ![false, true, true, true, false, false, false]
  | ⟨2, _⟩ => ![false, false, true, true, true, false, false]
  | ⟨3, _⟩ => ![false, false, false, true, true, true, false]
  | ⟨4, _⟩ => ![false, false, false, true, true, false, true]

/-- Maximal-clique ordering `Q_0, ..., Q_4` of `counterexampleG7`. -/
def g7Cliques (i : Fin 5) : Set (Fin 7) := {v : Fin 7 | g7CliquesDec i v = true}

private instance (i : Fin 5) : DecidablePred (· ∈ g7Cliques i) := fun v ↦ by
  unfold g7Cliques; change Decidable (g7CliquesDec i v = true); infer_instance

theorem counterexampleG7_isIntervalGraph : IsIntervalGraph counterexampleG7 :=
  isIntervalGraph_ofIntervals g7Left g7Right (by decide)

theorem counterexampleG7_connected : counterexampleG7.Connected := by
  have hreach3 : ∀ v : Fin 7, counterexampleG7.Reachable v 3 := by
    intro v
    have h02 : counterexampleG7.Adj 0 2 := by decide
    have h23 : counterexampleG7.Adj 2 3 := by decide
    fin_cases v
    · exact (Adj.reachable h02).trans (Adj.reachable h23)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable h23
    · exact Reachable.refl 3
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact Connected.mk fun u v ↦ (hreach3 u).trans (hreach3 v).symm

theorem counterexampleG7_isTwinFree : IsTwinFree counterexampleG7 :=
  isTwinFree_of_closedNbr_witness (by decide)

theorem counterexampleG7_is_ehig : IsExactlyHittableIntervalGraph counterexampleG7 := by
  rw [ehig_iff_hasOrderedCliquePartition counterexampleG7_isIntervalGraph,
    hasOrderedCliquePartition_iff]
  let P : OrderedCliquePartition counterexampleG7 3 :=
    { part := ![0, 0, 0, 1, 1, 1, 2]
      adj_of_eq := by decide
      dist_le_one := by decide }
  exact ⟨3, ⟨P⟩⟩

theorem counterexampleG7_not_containsForbiddenStructure :
    ¬ ContainsForbiddenStructure counterexampleG7 := fun hF ↦
  lem_necFbIntGraph counterexampleG7_isIntervalGraph hF counterexampleG7_is_ehig

theorem counterexampleG7_cliqueOrdering : IsCliqueOrdering counterexampleG7 5 g7Cliques :=
  isCliqueOrdering_of_intervals (by decide) (by decide) g7CliquesDec (fun _ _ ↦ Iff.rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g7_rightCliqueIdx (v : Fin 7) :
    rightCliqueIdx counterexampleG7_cliqueOrdering v = g7Right v := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : v ∈ g7Cliques (rightCliqueIdx counterexampleG7_cliqueOrdering v) :=
      rightCliqueIdx_mem counterexampleG7_cliqueOrdering v
    have hchk : ∀ (v : Fin 7) (i : Fin 5), g7Right v < i → g7CliquesDec i v = false := by decide
    have := hchk v _ hgt
    change g7CliquesDec _ v = true at hmem
    simp [this] at hmem
  · exact le_rightCliqueIdx_of_mem counterexampleG7_cliqueOrdering
      (show g7CliquesDec (g7Right v) v = true by revert v; decide)

/-- Valid terminating Algorithm 1 run on `counterexampleG7` producing `K = {0, 2, 3, 4}`. -/
theorem counterexampleG7_algo1_run :
    IsAlgo1Init counterexampleG7_cliqueOrdering (by decide) 2 {0, 2} 2 0 ∧
    IsAlgo1Step counterexampleG7_cliqueOrdering 2 0 {0, 2} 3 4 {0, 2, 3, 4} 3 := by
  constructor
  · rw [isAlgo1Init_iff]
    refine ⟨by decide, fun w hw ↦ ?_, by rw [g7_rightCliqueIdx]; rfl, ?_,
      by decide, by decide, fun k hk hlt ↦ ?_⟩
    · rw [g7_rightCliqueIdx, g7_rightCliqueIdx]
      change g7CliquesDec 0 w = true at hw
      fin_cases w <;> simp [g7CliquesDec, g7Right] at hw ⊢
    · rw [isMinMaximalCliqueCoverOf_iff]
      refine ⟨isMaximalCliqueCoverOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro i hi w hw
        rw [mem_closedNeighborhoodSet_iff]
        change g7CliquesDec i w = true at hw
        have hchk : ∀ j : Fin 5, j ∈ ({0, 2} : Finset (Fin 5)) → ∀ u : Fin 7,
            g7CliquesDec j u = true → u = 2 ∨ counterexampleG7.Adj 2 u := by decide
        exact hchk i hi w hw
      · intro w hw
        rw [mem_closedNeighborhoodSet_iff] at hw
        refine Set.mem_iUnion₂.mpr ?_
        fin_cases w
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
        · exfalso; rcases hw with h | h <;> exact absurd h (by decide)
      · intro J hJ
        obtain ⟨_, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hJ
        have h0 : (0 : Fin 5) ∈ J := by
          obtain ⟨k, hkJ, h0k⟩ := Set.mem_iUnion₂.mp
            (hcov (mem_closedNeighborhoodSet_iff.mpr
              (Or.inr (show counterexampleG7.Adj 2 0 by decide))))
          change g7CliquesDec k 0 = true at h0k
          have hk0 : k = 0 := by fin_cases k <;> simp [g7CliquesDec] at h0k ⊢
          exact hk0 ▸ hkJ
        have h2 : (2 : Fin 5) ∈ J := by
          obtain ⟨k, hkJ, h4k⟩ := Set.mem_iUnion₂.mp
            (hcov (mem_closedNeighborhoodSet_iff.mpr
              (Or.inr (show counterexampleG7.Adj 2 4 by decide))))
          change g7CliquesDec k 4 = true at h4k
          have h2k : (2 : Fin 7) ∈ g7Cliques k :=
            (clique_subset_closedNeighborhood_iff counterexampleG7_cliqueOrdering).mp
              ((isMaximalCliqueCoverOf_iff.mp hJ).1 k hkJ)
          change g7CliquesDec k 2 = true at h2k
          have hk2 : k = 2 := by fin_cases k <;> simp [g7CliquesDec] at h4k h2k ⊢
          exact hk2 ▸ hkJ
        have hsub : ({0, 2} : Finset (Fin 5)) ⊆ J := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact Finset.card_le_card hsub
    · fin_cases k <;> simp at hk hlt ⊢
  · rw [isAlgo1Step_iff]
    refine ⟨by decide, by decide, by decide, fun w hw2 hw0 ↦ ?_,
      by rw [g7_rightCliqueIdx]; rfl, ?_, by decide, by decide, fun k hk hlt ↦ ?_⟩
    · rw [g7_rightCliqueIdx, g7_rightCliqueIdx]
      change g7CliquesDec 2 w = true at hw2
      change ¬ g7CliquesDec 0 w = true at hw0
      fin_cases w <;> simp [g7CliquesDec, g7Right] at hw2 hw0 ⊢
    · refine ⟨{3, 4}, ?_, by decide⟩
      rw [isMinMaximalCliqueCoverOf_iff]
      refine ⟨isMaximalCliqueCoverOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro i hi w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rcases hi with rfl | rfl <;> simp [hw]
      · intro w hw
        obtain ⟨k, hkw⟩ := Set.mem_iUnion.mp hw
        by_cases hk : (2 : Fin 5) < k ∧ k ≤ 4
        · simp only [hk, and_self, ↓reduceIte] at hkw
          refine Set.mem_iUnion₂.mpr ⟨k, ?_, hkw⟩
          fin_cases k <;> simp at hk ⊢
        · simp only [hk, ↓reduceIte] at hkw; exact hkw.elim
      · intro J hJ
        obtain ⟨_, hcov⟩ := isMaximalCliqueCoverOf_iff.mp hJ
        have h5in : (5 : Fin 7) ∈
            ⋃ k : Fin 5, if (2 : Fin 5) < k ∧ k ≤ 4 then g7Cliques k else ∅ := by
          refine Set.mem_iUnion.mpr ⟨3, ?_⟩
          have hc : (2 : Fin 5) < 3 ∧ (3 : Fin 5) ≤ 4 := by decide
          simp only [hc, and_self, ↓reduceIte]
          decide
        have h6in : (6 : Fin 7) ∈
            ⋃ k : Fin 5, if (2 : Fin 5) < k ∧ k ≤ 4 then g7Cliques k else ∅ := by
          refine Set.mem_iUnion.mpr ⟨4, ?_⟩
          have hc : (2 : Fin 5) < 4 ∧ (4 : Fin 5) ≤ 4 := by decide
          simp only [hc, and_self, ↓reduceIte]
          decide
        obtain ⟨k3, hk3J, h5k3⟩ := Set.mem_iUnion₂.mp (hcov h5in)
        obtain ⟨k4, hk4J, h6k4⟩ := Set.mem_iUnion₂.mp (hcov h6in)
        change g7CliquesDec k3 5 = true at h5k3
        change g7CliquesDec k4 6 = true at h6k4
        have hk3_eq : k3 = 3 := by fin_cases k3 <;> simp [g7CliquesDec] at h5k3 ⊢
        have hk4_eq : k4 = 4 := by fin_cases k4 <;> simp [g7CliquesDec] at h6k4 ⊢
        have hsub : ({3, 4} : Finset (Fin 5)) ⊆ J := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hk3_eq ▸ hk3J
          · exact hk4_eq ▸ hk4J
        exact Finset.card_le_card hsub
    · fin_cases k <;> simp at hk hlt ⊢

/-- **Disproof of the Claim at `main.tex:521-523`** (`|K_{i-1} ∩ K_i ∩ K_{i+1}| ≤ 1`):
On the connected, twin-free, $\mathcal{F}$-free `EHIG` `counterexampleG7`, Algorithm 1 terminates
cleanly with ordered clique cover `K = [Q_0, Q_2, Q_3, Q_4]` (`α' = 4`), yet the three
consecutive cliques `K_1 = Q_2`, `K_2 = Q_3`, `K_3 = Q_4` share the two distinct vertices `3` and
`4`, so `|K_1 ∩ K_2 ∩ K_3| ≥ 2 > 1`. -/
theorem not_claim_triple_inter_le_one :
    ∃ (G : SimpleGraph (Fin 7)) (t : ℕ) (ht : 0 < t) (Q : Fin t → Set (Fin 7))
      (hQ : IsCliqueOrdering G t Q) (v₁ v₂ : Fin 7) (C₁ CC₂ : Finset (Fin t))
      (r₁ r₁' r₂ r₂' : Fin t) (K : Fin 4 → Fin t),
      G.Connected ∧ IsTwinFree G ∧ ¬ ContainsForbiddenStructure G ∧
      IsExactlyHittableIntervalGraph G ∧
      IsAlgo1Init hQ ht v₁ C₁ r₁ r₁' ∧
      IsAlgo1Step hQ r₁ r₁' C₁ v₂ r₂ CC₂ r₂' ∧
      (r₂ : ℕ) + 1 = t ∧
      StrictMono K ∧ (∀ i : Fin 4, K i ∈ CC₂) ∧ (∀ j ∈ CC₂, ∃ i : Fin 4, K i = j) ∧
      ∃ u v : Fin 7, u ≠ v ∧
        u ∈ Q (K 1) ∩ Q (K 2) ∩ Q (K 3) ∧
        v ∈ Q (K 1) ∩ Q (K 2) ∩ Q (K 3) := by
  refine ⟨counterexampleG7, 5, by decide, g7Cliques, counterexampleG7_cliqueOrdering,
    2, 3, {0, 2}, {0, 2, 3, 4}, 2, 0, 4, 3, ![0, 2, 3, 4],
    counterexampleG7_connected, counterexampleG7_isTwinFree,
    counterexampleG7_not_containsForbiddenStructure, counterexampleG7_is_ehig,
    counterexampleG7_algo1_run.1, counterexampleG7_algo1_run.2, by decide,
    ?_, ?_, ?_, 3, 4, by decide, ⟨⟨by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide⟩, by decide⟩⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro i; fin_cases i <;> decide
  · intro j hj
    fin_cases j <;> simp at hj
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

end CounterexampleG7

/-! ### 7. Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Graphs -/

section NonVacuity

/-- Non-degenerate joint witness for Theorem 2, `isEHIG`, and the strict separation
`EHIG \ Proper`: `starGraph 3` (`K_{1,3}`, 4 vertices) is connected, interval, $\mathcal{F}$-free,
`EHIG`, not proper, and its canonical interval representation is exactly hittable. -/
theorem nonvacuity_ehig_non_proper :
    ∃ (G : SimpleGraph (Fin 4)) (t : ℕ) (Q : Fin t → Set (Fin 4)) (hQ : IsCliqueOrdering G t Q),
      G.Connected ∧ IsIntervalGraph G ∧ ¬ ContainsForbiddenStructure G ∧
      IsExactlyHittableIntervalGraph G ∧ ¬ IsProperIntervalGraph G ∧
      (canonicalIntervalModel hQ).IsExactlyHittable ∧ isEHIG hQ = true := by
  have hInt : IsIntervalGraph (starGraph 3) := starGraph_three_is_ehig.isIntervalGraph
  obtain ⟨t, Q, hQ⟩ := (isIntervalGraph_iff_exists_cliqueOrdering (starGraph 3)).mp hInt
  have hconn : (starGraph 3).Connected := Connected.mk fun u v ↦ by
    have h0 : ∀ w : Fin 4, (starGraph 3).Reachable w 0 := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; exact Reachable.refl 0
      · exact Adj.reachable (by simp [starGraph_adj, hw])
    exact (h0 u).trans (h0 v).symm
  refine ⟨starGraph 3, t, Q, hQ, hconn, hInt,
    fun hF ↦ lem_necFbIntGraph hInt hF starGraph_three_is_ehig,
    starGraph_three_is_ehig, starGraph_three_not_proper,
    (thm_ehig_iff_canonical_eh hQ).mp starGraph_three_is_ehig,
    (lem_isEHIG_iff hQ).mpr starGraph_three_is_ehig⟩

/-- Non-degenerate joint witness for proper interval graphs (`lem:PropEH` / Theorem 3):
the 4-vertex path `pathGraph 4` is connected, twin-free, proper interval, and hence `EHIG`. -/
theorem nonvacuity_proper_interval :
    ∃ (G : SimpleGraph (Fin 4)),
      G.Connected ∧ IsTwinFree G ∧ IsProperIntervalGraph G ∧ IsExactlyHittableIntervalGraph G := by
  let L' : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let R' : Fin 4 → Fin 5 := ![1, 2, 3, 4]
  let G : SimpleGraph (Fin 4) := graphOfIntervals L' R'
  let hM : IntervalModel G 5 := intervalModelOfIntervals L' R' (by decide)
  have hProp : IsProperIntervalGraph G := by
    rw [isProperIntervalGraph_iff]
    refine ⟨5, hM, IntervalModel.isProper_iff.mpr fun u v hssub ↦ ?_⟩
    obtain ⟨hsub, hnot⟩ := hssub
    apply hnot
    have hchk : ∀ a b : Fin 4,
        (∀ x : Fin 5, L' a ≤ x ∧ x ≤ R' a → L' b ≤ x ∧ x ≤ R' b) → a = b := by decide
    have heq : u = v := hchk u v fun x hx ↦
      (DiscreteInterval.mem_toSet).mp (hsub ((DiscreteInterval.mem_toSet).mpr hx))
    subst heq
    exact Set.Subset.rfl
  have hconn : G.Connected := by
    have h01 : G.Adj 0 1 := by decide
    have h12 : G.Adj 1 2 := by decide
    have h23 : G.Adj 2 3 := by decide
    have hreach0 : ∀ v : Fin 4, G.Reachable v 0 := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact Adj.reachable h01.symm
      · exact (Adj.reachable h12.symm).trans (Adj.reachable h01.symm)
      · exact (Adj.reachable h23.symm).trans
          ((Adj.reachable h12.symm).trans (Adj.reachable h01.symm))
    exact Connected.mk fun u v ↦ (hreach0 u).trans (hreach0 v).symm
  have htf : IsTwinFree G := isTwinFree_of_closedNbr_witness (by decide)
  exact ⟨G, hconn, htf, hProp, properIntervalGraph_is_ehig hProp⟩

/-- Non-degenerate joint witness for Observation 1 Part 2 (`obs:UGEHH` on connected chordal graphs):
`starGraph 3` (`K_{1,3}`, 4 vertices) is connected and chordal, hence has an exactly hittable
subtree intersection model. -/
theorem nonvacuity_connected_chordal :
    ∃ (G : SimpleGraph (Fin 4)),
      G.Connected ∧ G.IsChordal ∧
      ∃ (I : Type) (T : SimpleGraph I) (S : Fin 4 → T.Subgraph),
        SubtreeModelIsExactlyHittable G S := by
  have hconn : (starGraph 3).Connected := Connected.mk fun u v ↦ by
    have h0 : ∀ w : Fin 4, (starGraph 3).Reachable w 0 := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; exact Reachable.refl 0
      · exact Adj.reachable (by simp [starGraph_adj, hw])
    exact (h0 u).trans (h0 v).symm
  have hchordal : (starGraph 3).IsChordal := by
    intro v c hc hlen
    exfalso
    have hadj01 := (starGraph_adj).mp (c.adj_getVert_succ (i := 0) (by omega))
    have hadj12 := (starGraph_adj).mp (c.adj_getVert_succ (i := 1) (by omega))
    have hadj23 := (starGraph_adj).mp (c.adj_getVert_succ (i := 2) (by omega))
    have hadj34 := (starGraph_adj).mp (c.adj_getVert_succ (i := 3) (by omega))
    have hnodup := hc.support_nodup
    have htail_len : c.support.tail.length = c.length := by simp
    have hsupp_get : ∀ {a b : Fin 4} (w : (starGraph 3).Walk a b) (i : ℕ) (hi : i < w.length + 1),
        w.support[i]'(by simpa using hi) = w.getVert i := by
      intro a b w
      induction w with
      | nil =>
        intro i hi
        have : i = 0 := by simp at hi; omega
        subst this; rfl
      | cons _ rest ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j => exact ih j (by simp at hi ⊢; omega)
    have htail_get : ∀ i (hi : i < c.length),
        (c.support.tail)[i]'(by omega) = c.getVert (i + 1) := fun i hi ↦ by
      rw [List.getElem_tail]
      exact hsupp_get c (i + 1) (by omega)
    have hne13 : c.getVert 1 ≠ c.getVert 3 := by
      rw [← htail_get 0 (by omega), ← htail_get 2 (by omega)]
      intro hEq
      have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
      omega
    have hne24 : c.getVert 2 ≠ c.getVert 4 := by
      rw [← htail_get 1 (by omega), ← htail_get 3 (by omega)]
      intro hEq
      have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
      omega
    rcases hadj01 with ⟨h0, h1ne⟩ | ⟨h1, _⟩
    · rcases hadj12 with ⟨h1', _⟩ | ⟨h2, _⟩
      · exact h1ne h1'
      · rcases hadj23 with ⟨_, h3ne⟩ | ⟨_, h2ne⟩
        · rcases hadj34 with ⟨h3', _⟩ | ⟨h4, _⟩
          · exact h3ne h3'
          · exact hne24 (h2.trans h4.symm)
        · exact h2ne h2
    · rcases hadj12 with ⟨_, h2ne⟩ | ⟨_, h1ne⟩
      · rcases hadj23 with ⟨h2', _⟩ | ⟨h3, _⟩
        · exact h2ne h2'
        · exact hne13 (h1.trans h3.symm)
      · exact h1ne h1
  exact ⟨starGraph 3, hconn, hchordal,
    obs_connected_chordal_exactlyHittable_subtreeModel hconn hchordal⟩

end NonVacuity

end Papers.arxiv_2301_00387
