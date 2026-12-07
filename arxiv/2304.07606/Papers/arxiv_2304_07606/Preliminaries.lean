module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2304_07606.Defs

import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Preliminary Characterizations and Singleton Coalition Graphs for Minimum Degree at Most One

Formalizes Section 2 (Preliminaries) of "Singleton Coalition Graph Chains" by Davood Bakhshesh,
Michael A. Henning, and Dinabandhu Pradhan (`arXiv:2304.07606v1`).

## Main declarations

- **Minimum degree zero**: `isSingletonPartitionGraph_bot_sum_top`,
  `isSingletonPartitionGraph_iff_of_minDegree_zero`,
  `coalitionNumber_eq_card_iff_of_minDegree_zero`.
- **Minimum degree one with a unique universal vertex**:
  `isSingletonPartitionGraph_pendantCompleteGraph`,
  `isSingletonPartitionGraph_iff_of_minDegree_one_unique_universal`,
  `coalitionNumber_eq_card_iff_of_minDegree_one_unique_universal`.
- **Minimum degree one with no universal vertex (`\mathcal{F}_1`)**: `IsInF1.nonempty`,
  `IsInF1.not_isUniversal`, `IsInF1.graphMinDegree_eq_one`, `IsInF1.isSingletonPartitionGraph`,
  `isSingletonPartitionGraph_iff_isInF1`, `disconnected_isInF1_iso`.
- **Singleton coalition graphs of `\mathcal{F}_1` (`\mathcal{H}_1`)**:
  `isInH1_singletonCoalitionGraph_of_isInF1`, `IsInH1.nonempty`, `IsInH1.not_isUniversal`,
  `IsInH1.exists_degree_summary`.

## Source correspondence

Formalizes Section 2 of `arXiv:2304.07606v1` (`Singleton_Coalition_15_April_2023.tex`,
lines 263--339):
- Theorem 1 (lines 267--270): `coalitionNumber_eq_card_iff_of_minDegree_zero`,
  `isSingletonPartitionGraph_iff_of_minDegree_zero`.
- Theorem 2 (lines 274--277): `coalitionNumber_eq_card_iff_of_minDegree_one_unique_universal`,
  `isSingletonPartitionGraph_iff_of_minDegree_one_unique_universal`.
- Section 2 remark (line 288, disconnected $\mathcal{F}_1$ graphs): `disconnected_isInF1_iso`.
- Theorem 3 (lines 291--294): `isSingletonPartitionGraph_iff_isInF1`.
- Theorem 4 (lines 332--335): `isInH1_singletonCoalitionGraph_of_isInF1`.

## Formalization Notes

`isSingletonPartitionGraph_iff_of_minDegree_zero` and
`coalitionNumber_eq_card_iff_of_minDegree_zero` (Theorem 1,
`Singleton_Coalition_15_April_2023.tex:267-270`) add `[Nonempty V]` to guard Mathlib's totalized
`SimpleGraph.minDegree` on empty vertex types (where `minDegree = 0` vacuously) and match the
standing graph-theory convention $n \ge 1$.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Minimum Degree Zero -/

section MinDegreeZero

variable {V : Type*}

/-- The disjoint sum `K_1 ∪ K_m` is an SP-graph for every `m : ℕ`. -/
lemma isSingletonPartitionGraph_bot_sum_top (m : ℕ) :
    IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin m))) := by
  rw [isSingletonPartitionGraph_iff_forall]
  intro u
  cases m with
  | zero =>
    refine Or.inl fun w hne ↦ ?_
    rcases u with u | u <;> rcases w with w | w
    · exact absurd (congrArg Sum.inl (Subsingleton.elim u w)) hne
    · exact w.elim0
    · exact u.elim0
    · exact u.elim0
  | succ k =>
    let H := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (k + 1)))
    have hnu : ∀ v : Fin 1 ⊕ Fin (k + 1), ¬ H.IsUniversal v := by
      intro v hv
      rcases v with a | i
      · have hne : (Sum.inl a : Fin 1 ⊕ Fin (k + 1)) ≠ Sum.inr 0 := by simp
        exact by simpa [H] using hv hne
      · have hne : (Sum.inr i : Fin 1 ⊕ Fin (k + 1)) ≠ Sum.inl 0 := by simp
        exact by simpa [H] using hv hne
    have hcoal : ∀ i : Fin (k + 1),
        H.IsCoalition ({Sum.inl 0} : Set (Fin 1 ⊕ Fin (k + 1))) ({Sum.inr i} : Set _) := by
      intro i
      rw [observation_one (hnu _) (hnu _)]
      intro v
      rcases v with a | j
      · refine ⟨Sum.inl 0, Or.inl rfl, ?_⟩
        rw [mem_closedNeighborSet, Subsingleton.elim a 0]
        exact Or.inl rfl
      · by_cases hij : j = i
        · refine ⟨Sum.inr i, Or.inr rfl, ?_⟩
          rw [mem_closedNeighborSet, hij]
          exact Or.inl rfl
        · refine ⟨Sum.inr i, Or.inr rfl, ?_⟩
          rw [mem_closedNeighborSet]
          exact Or.inr (by simp [H, hij])
    rcases u with a | i
    · obtain rfl := Subsingleton.elim a 0
      exact Or.inr ⟨Sum.inr 0, hcoal 0⟩
    · exact Or.inr ⟨Sum.inl 0, (hcoal i).symm⟩

/-- A nonempty finite graph with minimum degree `0` is an SP-graph if and only if it is
isomorphic to `K_1 ∪ K_{n-1}`. -/
theorem isSingletonPartitionGraph_iff_of_minDegree_zero [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hmd : graphMinDegree G = 0) :
    IsSingletonPartitionGraph G ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g
        (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))) := by
  refine ⟨fun hsp ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · classical
    rw [graphMinDegree_eq, minDegree_eq_zero_iff] at hmd
    obtain ⟨q, hq⟩ := hmd
    have hadj_ne : ∀ u w : V, u ≠ q → w ≠ q → u ≠ w → G.Adj u w := by
      intro u w huq hwq huw
      have hnu : ¬ G.IsUniversal u := fun hu ↦ hq u (hu huq).symm
      rcases (isSingletonPartitionGraph_iff_forall G).mp hsp u with hu | ⟨v, hcoal⟩
      · exact absurd hu hnu
      · have hvq : v = q := by
          by_contra hvne
          have hqnot : q ∉ ({u} ∪ {v} : Set V) := by
            simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
            exact ⟨huq.symm, fun h ↦ hvne h.symm⟩
          obtain ⟨z, _, hqz⟩ := hcoal.isDominatingSet_union q hqnot
          exact hq z hqz
        rw [hvq] at hcoal
        have hwnot : w ∉ ({u} ∪ {q} : Set V) := by
          simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
          exact ⟨huw.symm, hwq⟩
        obtain ⟨z, hz, hwz⟩ := hcoal.isDominatingSet_union w hwnot
        simp only [Set.mem_union, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hwz.symm
        · exact absurd hwz.symm (hq w)
    have hcard_ne : Fintype.card {v : V // v ≠ q} = Fintype.card V - 1 := by
      have : Fintype.card {v : V // v = q} = 1 := Fintype.card_unique
      simp
    let eRest : {v : V // v ≠ q} ≃ Fin (Fintype.card V - 1) :=
      Fintype.equivFinOfCardEq hcard_ne
    refine ⟨{
      toFun := fun v ↦ if h : v = q then Sum.inl 0 else Sum.inr (eRest ⟨v, h⟩)
      invFun := fun
        | Sum.inl _ => q
        | Sum.inr i => (eRest.symm i).1
      left_inv := fun v ↦ by
        by_cases h : v = q
        · simp [h]
        · simp [h]
      right_inv := fun s ↦ by
        rcases s with a | i
        · simp [Subsingleton.elim a 0]
        · have hne : (eRest.symm i).1 ≠ q := (eRest.symm i).2
          simp [hne]
      map_rel_iff' := by
        intro u v
        by_cases hu : u = q <;> by_cases hv : v = q
        · rw [hu, hv]; simp
        · rw [hu]
          simp only [Equiv.coe_fn_mk, ↓reduceDIte, hv, sum_adj, false_iff]
          exact hq v
        · rw [hv]
          simp only [Equiv.coe_fn_mk, hu, ↓reduceDIte, sum_adj, false_iff]
          exact fun h ↦ hq u h.symm
        · simp only [Equiv.coe_fn_mk, hu, ↓reduceDIte, hv, sum_adj, top_adj, ne_eq,
            EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
          refine ⟨fun h ↦ hadj_ne u v hu hv h, fun hadj heq ↦ ?_⟩
          subst heq
          exact G.loopless.irrefl u hadj }⟩
  · exact (isSingletonPartitionGraph_iff_of_iso e).mpr (isSingletonPartitionGraph_bot_sum_top _)

/-- A nonempty finite graph with minimum degree `0` has coalition number `|V|` if and only if it
is isomorphic to `K_1 ∪ K_{n-1}`. -/
theorem coalitionNumber_eq_card_iff_of_minDegree_zero [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hmd : graphMinDegree G = 0) :
    G.coalitionNumber = Fintype.card V ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g
        (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))) := by
  rw [← isSingletonPartitionGraph_iff_coalitionNumber]
  exact isSingletonPartitionGraph_iff_of_minDegree_zero G hmd

end MinDegreeZero

/-! ### 2. Minimum Degree One with a Unique Universal Vertex -/

section MinDegreeOneUniqueUniversal

variable {V : Type*}

/-- For `n ≥ 3`, the graph obtained from `K_1 ∪ K_{n-1}` by adding one edge between the isolated
vertex and a vertex of `K_{n-1}` is an SP-graph. -/
lemma isSingletonPartitionGraph_pendantCompleteGraph {n : ℕ} (hn : 3 ≤ n) :
    IsSingletonPartitionGraph (pendantCompleteGraph n) := by
  rw [isSingletonPartitionGraph_iff_forall]
  let G := pendantCompleteGraph n
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have hv₁_univ : G.IsUniversal v₁ := by
    intro w hne
    refine (pendantCompleteGraph_adj_iff n v₁ w).mpr ⟨hne, ?_⟩
    by_cases hw0 : w.1 = 0
    · exact Or.inr (Or.inr ⟨rfl, hw0⟩)
    · exact Or.inl ⟨by simp [v₁], by omega⟩
  have hnu_v₀ : ¬ G.IsUniversal v₀ := by
    intro h
    have hadj := h (show v₀ ≠ v₂ by simp [v₀, v₂, Fin.ext_iff])
    rw [pendantCompleteGraph_adj_iff] at hadj
    simp [v₀, v₂] at hadj
  have hnu_ge2 : ∀ u : Fin n, 2 ≤ u.1 → ¬ G.IsUniversal u := by
    intro u hu h
    have hne : u ≠ v₀ := fun heq ↦ by simp [v₀, Fin.ext_iff] at heq; omega
    have hadj := h hne
    rw [pendantCompleteGraph_adj_iff] at hadj
    simp [v₀] at hadj
    omega
  have hcoal_pair : ∀ u : Fin n, 2 ≤ u.1 →
      G.IsCoalition ({u} : Set (Fin n)) ({v₀} : Set (Fin n)) := by
    intro u hu
    rw [observation_one (hnu_ge2 u hu) hnu_v₀]
    intro z
    by_cases hzv : z = v₀
    · subst hzv
      exact ⟨v₀, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
    · by_cases hzu : z = u
      · rw [hzu]; exact ⟨u, Or.inl rfl, by simp [mem_closedNeighborSet]⟩
      · by_cases hz1 : z = v₁
        · rw [hz1]
          refine ⟨v₀, Or.inr rfl, ?_⟩
          rw [mem_closedNeighborSet]
          exact Or.inr ((pendantCompleteGraph_adj_iff n v₁ v₀).mpr
            ⟨by simp [v₁, v₀, Fin.ext_iff], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
        · refine ⟨u, Or.inl rfl, ?_⟩
          rw [mem_closedNeighborSet]
          have hz0 : z.1 ≠ 0 := fun h0 ↦ hzv (Fin.ext h0)
          exact Or.inr ((pendantCompleteGraph_adj_iff n z u).mpr
            ⟨hzu, Or.inl ⟨by omega, by omega⟩⟩)
  intro u
  rcases eq_or_ne u v₁ with rfl | hu₁
  · exact Or.inl hv₁_univ
  · by_cases hu₀ : u = v₀
    · subst hu₀
      exact Or.inr ⟨v₂, (hcoal_pair v₂ (by simp [v₂])).symm⟩
    · have hu0 : u.1 ≠ 0 := fun h0 ↦ hu₀ (Fin.ext h0)
      have hu1 : u.1 ≠ 1 := fun h1 ↦ hu₁ (Fin.ext h1)
      exact Or.inr ⟨v₀, hcoal_pair u (by omega)⟩

private def finSumEquiv (n : ℕ) (hn : 2 ≤ n) :
    Fin 1 ⊕ (Fin 1 ⊕ Fin (n - 2)) ≃ Fin n where
  toFun
    | Sum.inl _ => ⟨1, by omega⟩
    | Sum.inr (Sum.inl _) => ⟨0, by omega⟩
    | Sum.inr (Sum.inr i) => ⟨i.1 + 2, by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then Sum.inr (Sum.inl 0)
    else if h1 : k.1 = 1 then Sum.inl 0
    else Sum.inr (Sum.inr ⟨k.1 - 2, by have := k.isLt; omega⟩)
  left_inv := by
    rintro (a | (a | i))
    · obtain rfl := Subsingleton.elim a 0; simp
    · obtain rfl := Subsingleton.elim a 0; simp
    · have h1 : i.1 + 2 ≠ 1 := by omega
      simp [h1]
  right_inv k := by
    by_cases h0 : k.1 = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : k.1 = 1
      · simp [h1, Fin.ext_iff]
      · simp [h0, h1, Fin.ext_iff]; omega

private lemma finSumEquiv_inr_inl (n : ℕ) (hn : 2 ≤ n) (a : Fin 1) :
    finSumEquiv n hn (Sum.inr (Sum.inl a)) = ⟨0, by omega⟩ := rfl

private lemma finSumEquiv_inr_inr (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 2)) :
    finSumEquiv n hn (Sum.inr (Sum.inr i)) = ⟨i.1 + 2, by omega⟩ := rfl

/-- A graph of order `n ≥ 3` with minimum degree `1` and a unique universal vertex is an SP-graph
if and only if it is isomorphic to `pendantCompleteGraph n`. -/
theorem isSingletonPartitionGraph_iff_of_minDegree_one_unique_universal [Fintype V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) (hmd : graphMinDegree G = 1)
    (huni : ∃! u : V, G.IsUniversal u) :
    IsSingletonPartitionGraph G ↔ Nonempty (G ≃g pendantCompleteGraph (Fintype.card V)) := by
  refine ⟨fun hsp ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨f, hf, _⟩ := huni
    let S : Set V := {v : V | v ≠ f}
    let G' := G.induce S
    have hcard_ne : Fintype.card {v : V // v ≠ f} = Fintype.card V - 1 := by
      have : Fintype.card {v : V // v = f} = 1 := Fintype.card_unique
      simp
    have hcardV' : Fintype.card S = Fintype.card V - 1 :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans hcard_ne
    have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    have hmdG' : graphMinDegree G' = 0 := by
      rw [graphMinDegree_eq] at hmd
      obtain ⟨q, hq⟩ := G.exists_minimal_degree_vertex
      have hdegq : G.degree q = 1 := hq.symm.trans hmd
      have hdegf : G.degree f = Fintype.card V - 1 := (G.degree_eq_card_sub_one f).mpr hf
      have hqf : q ≠ f := fun heq ↦ by subst heq; omega
      have hqf_adj : G.Adj q f := (hf hqf.symm).symm
      have hnf_q : G.neighborFinset q = {f} := by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree q).trans hdegq)
        have hfy : f ∈ ({y} : Finset V) := hy ▸ (G.mem_neighborFinset q f).mpr hqf_adj
        rw [← Finset.mem_singleton.mp hfy] at hy
        exact hy
      rw [graphMinDegree_eq, minDegree_eq_zero_iff]
      refine ⟨⟨q, hqf⟩, fun ⟨w, hw⟩ hadj ↦ ?_⟩
      have hwf : w ∈ G.neighborFinset q := (G.mem_neighborFinset q w).mpr hadj
      rw [hnf_q, Finset.mem_singleton] at hwf
      exact hw hwf
    have hspG' : IsSingletonPartitionGraph G' :=
      (isSingletonPartitionGraph_iff_induce_ne hf).mp hsp
    obtain ⟨e'⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G' hmdG').mp hspG'
    have hmeq : Fintype.card S - 1 = Fintype.card V - 2 := by omega
    let eCast : ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card S - 1)))) ≃g
        ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 2)))) :=
      ⟨Equiv.sumCongr (Equiv.refl _) (finCongr hmeq), by
        rintro (a | i) (b | j) <;> simp⟩
    let e'' := e'.trans eCast
    let n := Fintype.card V
    let eF : {v : V // v = f} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨f, rfl⟩
        left_inv := fun ⟨v, hv⟩ ↦ by subst hv; rfl
        right_inv := fun a ↦ Subsingleton.elim 0 a }
    let eqV : V ≃ Fin n :=
      ((Equiv.sumCompl (fun v : V ↦ v = f)).symm.trans (eF.sumCongr e''.toEquiv)).trans
        (finSumEquiv n (by omega))
    have heq_f : eqV f = ⟨1, by omega⟩ := by
      dsimp only [eqV]
      rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_pos (p := fun v ↦ v = f) rfl]
      rfl
    have heq_ne : ∀ v (hv : v ≠ f),
        eqV v = finSumEquiv n (by omega) (Sum.inr (e'' ⟨v, hv⟩)) := by
      intro v hv
      dsimp only [eqV]
      rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun v ↦ v = f) hv]
      rfl
    refine ⟨{
      toEquiv := eqV
      map_rel_iff' := by
        intro u v
        by_cases hu : u = f <;> by_cases hv : v = f
        · rw [hu, hv]; simp
        · rw [hu]
          have hadj : G.Adj f v := hf (Ne.symm hv)
          rw [heq_f, heq_ne v hv]
          simp only [pendantCompleteGraph_adj_iff, eq_true hadj, iff_true]
          rcases e'' ⟨v, hv⟩ with a | j
          · rw [finSumEquiv_inr_inl]; simp [Fin.ext_iff]
          · rw [finSumEquiv_inr_inr]; simp [Fin.ext_iff]
        · rw [hv]
          have hadj : G.Adj u f := (hf (Ne.symm hu)).symm
          rw [heq_ne u hu, heq_f]
          simp only [pendantCompleteGraph_adj_iff, eq_true hadj, iff_true]
          rcases e'' ⟨u, hu⟩ with a | i
          · rw [finSumEquiv_inr_inl]; simp [Fin.ext_iff]
          · rw [finSumEquiv_inr_inr]; simp [Fin.ext_iff]
        · have hadj_iff : G.Adj u v ↔
              ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 2)))).Adj
                (e'' ⟨u, hu⟩) (e'' ⟨v, hv⟩) :=
            (e''.map_rel_iff (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)).symm
          rw [heq_ne u hu, heq_ne v hv, pendantCompleteGraph_adj_iff, hadj_iff]
          rcases e'' ⟨u, hu⟩ with a | i <;> rcases e'' ⟨v, hv⟩ with b | j
          · rw [finSumEquiv_inr_inl, finSumEquiv_inr_inl]; simp
          · rw [finSumEquiv_inr_inl, finSumEquiv_inr_inr]; simp [Fin.ext_iff]
          · rw [finSumEquiv_inr_inr, finSumEquiv_inr_inl]; simp [Fin.ext_iff]
          · rw [finSumEquiv_inr_inr, finSumEquiv_inr_inr]
            simp only [sum_adj, top_adj, ne_eq, Fin.ext_iff]
            omega }⟩
  · exact (isSingletonPartitionGraph_iff_of_iso e).mpr
      (isSingletonPartitionGraph_pendantCompleteGraph hcard)

/-- A graph of order `n ≥ 3` with minimum degree `1` and a unique universal vertex has coalition
number `n` if and only if it is isomorphic to `pendantCompleteGraph n`. -/
theorem coalitionNumber_eq_card_iff_of_minDegree_one_unique_universal [Fintype V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) (hmd : graphMinDegree G = 1)
    (huni : ∃! u : V, G.IsUniversal u) :
    G.coalitionNumber = Fintype.card V ↔
      Nonempty (G ≃g pendantCompleteGraph (Fintype.card V)) := by
  rw [← isSingletonPartitionGraph_iff_coalitionNumber]
  exact isSingletonPartitionGraph_iff_of_minDegree_one_unique_universal G hcard hmd huni

end MinDegreeOneUniqueUniversal

/-! ### 3. Minimum Degree One with No Universal Vertex (`\mathcal{F}_1`) -/

section MinDegreeOneNoUniversal

variable {V : Type*}

/-- Every graph in `\mathcal{F}_1` has a nonempty vertex set. -/
lemma IsInF1.nonempty {G : SimpleGraph V} (hG : IsInF1 G) : Nonempty V := by
  rw [isInF1_def] at hG
  obtain ⟨x, _⟩ := hG
  exact ⟨x⟩

/-- No vertex of a graph in `\mathcal{F}_1` is universal. -/
lemma IsInF1.not_isUniversal {G : SimpleGraph V} (hG : IsInF1 G) (v : V) : ¬ G.IsUniversal v := by
  rw [isInF1_def] at hG
  rcases hG with ⟨x, y, w, P, Q, hxy, hxw, hyw, _, hdP, hdQ, huniv, _, _, hNx, hNw, _, _, _⟩
  intro hv
  have hv_mem : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
  have hmem_x : ∀ u, G.Adj x u ↔ u = y := fun u ↦ by
    have : u ∈ G.neighborSet x ↔ u ∈ ({y} : Set V) := by rw [hNx]
    simpa [mem_neighborSet] using this
  have hmem_w : ∀ u, G.Adj w u ↔ u ∈ P ∪ Q := fun u ↦ by
    have : u ∈ G.neighborSet w ↔ u ∈ P ∪ Q := by rw [hNw]
    simpa [mem_neighborSet] using this
  have hy_not_PQ : y ∉ P ∪ Q := by
    rintro (hyP | hyQ)
    · exact Set.disjoint_left.mp hdP (by simp) hyP
    · exact Set.disjoint_left.mp hdQ (by simp) hyQ
  have hx_not_PQ : x ∉ P ∪ Q := by
    rintro (hxP | hxQ)
    · exact Set.disjoint_left.mp hdP (by simp) hxP
    · exact Set.disjoint_left.mp hdQ (by simp) hxQ
  rcases hv_mem with (hx_or | hvP) | hvQ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_or
    rcases hx_or with hvx | hvy | hvw
    · rw [hvx] at hv
      have : w = y := (hmem_x w).mp (hv hxw)
      exact hyw this.symm
    · rw [hvy] at hv
      have : y ∈ P ∪ Q := (hmem_w y).mp (hv hyw).symm
      exact hy_not_PQ this
    · rw [hvw] at hv
      have : x ∈ P ∪ Q := (hmem_w x).mp (hv hxw.symm)
      exact hx_not_PQ this
  · have hvx : v ≠ x := fun heq ↦ Set.disjoint_left.mp hdP (by simp) (heq ▸ hvP)
    have hvy : v = y := (hmem_x v).mp (hv hvx).symm
    exact hy_not_PQ (Or.inl (hvy ▸ hvP))
  · have hvx : v ≠ x := fun heq ↦ Set.disjoint_left.mp hdQ (by simp) (heq ▸ hvQ)
    have hvy : v = y := (hmem_x v).mp (hv hvx).symm
    exact hy_not_PQ (Or.inr (hvy ▸ hvQ))

/-- Every finite graph in `\mathcal{F}_1` has minimum degree `1`. -/
lemma IsInF1.graphMinDegree_eq_one [Fintype V] {G : SimpleGraph V} (hG : IsInF1 G) :
    graphMinDegree G = 1 := by
  classical
  have : Nonempty V := hG.nonempty
  rw [isInF1_def] at hG
  rcases hG with ⟨x, y, w, P, Q, _, _, _, _, _, _, huniv, hne, _, hNx, hNw, _, _, _⟩
  have hdegx : G.degree x = 1 := by
    have hnf : G.neighborFinset x = {y} := by
      ext u
      have : u ∈ G.neighborSet x ↔ u ∈ ({y} : Set V) := by rw [hNx]
      simpa using this
    rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hle : G.minDegree ≤ 1 := hdegx ▸ G.minDegree_le_degree x
  have hge : 1 ≤ G.minDegree := by
    apply le_minDegree_of_forall_le_degree
    intro v
    have hpos : ∃ u, G.Adj v u := by
      have hv_mem : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
      rcases hv_mem with (hxyw | hvP) | hvQ
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
        rcases hxyw with hvx | hvy | hvw
        · rw [hvx]; exact ⟨y, (show y ∈ G.neighborSet x by rw [hNx]; rfl)⟩
        · rw [hvy]; exact ⟨x, (show y ∈ G.neighborSet x by rw [hNx]; rfl).symm⟩
        · rw [hvw]
          obtain ⟨u, hu⟩ := hne
          exact ⟨u, (show u ∈ G.neighborSet w by rw [hNw]; exact hu)⟩
      · exact ⟨w, (show v ∈ G.neighborSet w by rw [hNw]; exact Or.inl hvP).symm⟩
      · exact ⟨w, (show v ∈ G.neighborSet w by rw [hNw]; exact Or.inr hvQ).symm⟩
    obtain ⟨u, hu⟩ := hpos
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hu⟩
  rw [graphMinDegree_eq]
  exact le_antisymm hle hge

/-- Every finite graph in `\mathcal{F}_1` is an SP-graph. -/
lemma IsInF1.isSingletonPartitionGraph [Fintype V] {G : SimpleGraph V} (hG : IsInF1 G) :
    IsSingletonPartitionGraph G := by
  have hnu := hG.not_isUniversal
  rw [isInF1_def] at hG
  rcases hG with ⟨x, y, w, P, Q, _, _, _, hPQ, _, _, huniv, _, _, hNx, hNw, hP, hyQ, _⟩
  have hxy_adj : G.Adj x y := show y ∈ G.neighborSet x by rw [hNx]; rfl
  have hw_adj : ∀ u ∈ P ∪ Q, G.Adj w u := fun u hu ↦ by rw [← mem_neighborSet, hNw]; exact hu
  have hcoal_xw : G.IsCoalition ({x} : Set V) ({w} : Set V) := by
    rw [observation_one (hnu x) (hnu w)]
    intro v
    have hv : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
    rcases hv with (hxyw | hvP) | hvQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
      rcases hxyw with hvx | hvy | hvw
      · rw [hvx]; exact ⟨x, Or.inl rfl, by simp [mem_closedNeighborSet]⟩
      · rw [hvy]; exact ⟨x, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr hxy_adj.symm⟩
      · rw [hvw]; exact ⟨w, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
    · exact ⟨w, Or.inr rfl,
        by rw [mem_closedNeighborSet]; exact Or.inr (hw_adj v (Or.inl hvP)).symm⟩
    · exact ⟨w, Or.inr rfl,
        by rw [mem_closedNeighborSet]; exact Or.inr (hw_adj v (Or.inr hvQ)).symm⟩
  have hcoal_yw : G.IsCoalition ({y} : Set V) ({w} : Set V) := by
    rw [observation_one (hnu y) (hnu w)]
    intro v
    have hv : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
    rcases hv with (hxyw | hvP) | hvQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
      rcases hxyw with hvx | hvy | hvw
      · rw [hvx]; exact ⟨y, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr hxy_adj⟩
      · rw [hvy]; exact ⟨y, Or.inl rfl, by simp [mem_closedNeighborSet]⟩
      · rw [hvw]; exact ⟨w, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
    · exact ⟨w, Or.inr rfl,
        by rw [mem_closedNeighborSet]; exact Or.inr (hw_adj v (Or.inl hvP)).symm⟩
    · exact ⟨w, Or.inr rfl,
        by rw [mem_closedNeighborSet]; exact Or.inr (hw_adj v (Or.inr hvQ)).symm⟩
  rw [isSingletonPartitionGraph_iff_forall]
  intro u
  have hu : u ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ u
  rcases hu with (hxyw | huP) | huQ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
    rcases hxyw with hux | huy | huw
    · rw [hux]; exact Or.inr ⟨w, hcoal_xw⟩
    · rw [huy]; exact Or.inr ⟨w, hcoal_yw⟩
    · rw [huw]; exact Or.inr ⟨x, hcoal_xw.symm⟩
  · refine Or.inr ⟨x, ?_⟩
    rw [observation_one (hnu u) (hnu x)]
    intro v
    have hv : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
    rcases hv with (hxyw | hvP) | hvQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
      rcases hxyw with hvx | hvy | hvw
      · rw [hvx]; exact ⟨x, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
      · rw [hvy]; exact ⟨x, Or.inr rfl, by rw [mem_closedNeighborSet]; exact Or.inr hxy_adj.symm⟩
      · rw [hvw]
        exact ⟨u, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr (hw_adj u (Or.inl huP))⟩
    · by_cases huv : v = u
      · rw [huv]; exact ⟨u, Or.inl rfl, by simp [mem_closedNeighborSet]⟩
      · exact ⟨u, Or.inl rfl,
          by rw [mem_closedNeighborSet]; exact Or.inr (hP u huP v (Or.inl hvP) huv).symm⟩
    · have huv : v ≠ u := fun heq ↦ Set.disjoint_left.mp hPQ huP (heq ▸ hvQ)
      exact ⟨u, Or.inl rfl,
        by rw [mem_closedNeighborSet]; exact Or.inr (hP u huP v (Or.inr hvQ) huv).symm⟩
  · refine Or.inr ⟨y, ?_⟩
    rw [observation_one (hnu u) (hnu y)]
    intro v
    have hv : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
    rcases hv with (hxyw | hvP) | hvQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
      rcases hxyw with hvx | hvy | hvw
      · rw [hvx]; exact ⟨y, Or.inr rfl, by rw [mem_closedNeighborSet]; exact Or.inr hxy_adj⟩
      · rw [hvy]; exact ⟨y, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
      · rw [hvw]
        exact ⟨u, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr (hw_adj u (Or.inr huQ))⟩
    · have huv : u ≠ v := fun heq ↦ Set.disjoint_left.mp hPQ hvP (heq ▸ huQ)
      exact ⟨u, Or.inl rfl,
        by rw [mem_closedNeighborSet]; exact Or.inr (hP v hvP u (Or.inr huQ) huv)⟩
    · exact ⟨y, Or.inr rfl, by rw [mem_closedNeighborSet]; exact Or.inr (hyQ v hvQ).symm⟩

/-- A finite graph with minimum degree `1` and no universal vertex is an SP-graph if and only if
it belongs to `\mathcal{F}_1`. -/
theorem isSingletonPartitionGraph_iff_isInF1 [Fintype V] (G : SimpleGraph V)
    (hmd : graphMinDegree G = 1) (hnu : ∀ u : V, ¬ G.IsUniversal u) :
    IsSingletonPartitionGraph G ↔ IsInF1 G := by
  refine ⟨fun hsp ↦ ?_, fun hF1 ↦ hF1.isSingletonPartitionGraph⟩
  classical
  have : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hsub : Subsingleton V := ⟨fun a _ ↦ hne.elim a⟩
    have h0 : G.minDegree = 0 := @minDegree_of_subsingleton V G _ _ hsub
    rw [graphMinDegree_eq, h0] at hmd
    omega
  rw [graphMinDegree_eq] at hmd
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  have hdegx : G.degree x = 1 := hx.symm.trans hmd
  obtain ⟨y, hy_nf⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree x).trans hdegx)
  have hNx : G.neighborSet x = {y} := by
    ext u
    have : u ∈ G.neighborFinset x ↔ u ∈ ({y} : Finset V) := by rw [hy_nf]
    simpa using this
  have hadj_x : ∀ u, G.Adj x u ↔ u = y := fun u ↦ by
    have : u ∈ G.neighborSet x ↔ u ∈ ({y} : Set V) := by rw [hNx]
    simpa [mem_neighborSet] using this
  have hxy : x ≠ y := G.ne_of_adj ((hadj_x y).mpr rfl)
  have hcoal_partner_xy : ∀ u : V, u ∉ ({x, y} : Set V) → ∀ t : V,
      G.IsCoalition ({u} : Set V) ({t} : Set V) → t = x ∨ t = y := by
    intro u hu t hcoal
    by_cases htx : t = x
    · exact Or.inl htx
    · have hux : u ≠ x := fun h ↦ hu (by simp [h])
      have huy : u ≠ y := fun h ↦ hu (by simp [h])
      have hxnot : x ∉ ({u} ∪ {t} : Set V) := by
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
        exact ⟨hux.symm, Ne.symm htx⟩
      obtain ⟨v, hv, hxv⟩ := hcoal.isDominatingSet_union x hxnot
      simp only [Set.mem_union, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact absurd ((hadj_x v).mp hxv) huy
      · exact Or.inr ((hadj_x v).mp hxv)
  have hy_nadj_exists : ∃ w : V, w ∉ ({x, y} : Set V) ∧ ¬ G.Adj y w := by
    by_contra hall
    push Not at hall
    refine hnu y fun v hvy ↦ ?_
    by_cases hvx : v = x
    · subst hvx; exact ((hadj_x y).mpr rfl).symm
    · exact hall v (by simp [hvx, hvy.symm])
  obtain ⟨w, hw_not, hnyw⟩ := hy_nadj_exists
  let Z : Set V := {z : V | z ∉ ({x, y} : Set V) ∧ ¬ G.Adj y z}
  have hwZ : w ∈ Z := ⟨hw_not, hnyw⟩
  have hZ_adj : ∀ z ∈ Z, ∀ u : V, u ∉ ({x, y} : Set V) → u ≠ z → G.Adj z u := by
    intro z hz u hu huz
    rcases (isSingletonPartitionGraph_iff_forall G).mp hsp u with hu_univ | ⟨t, hcoal⟩
    · exact absurd hu_univ (hnu u)
    · have ht := hcoal_partner_xy u hu t hcoal
      have hz_not_ut : z ∉ ({u} ∪ {t} : Set V) := by
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
        refine ⟨huz.symm, fun hzt ↦ ?_⟩
        subst hzt
        rcases ht with rfl | rfl <;> exact hz.1 (by simp)
      obtain ⟨v, hv, hzv⟩ := hcoal.isDominatingSet_union z hz_not_ut
      simp only [Set.mem_union, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hzv
      · rcases ht with rfl | rfl
        · exact absurd ((hadj_x z).mp hzv.symm) fun h ↦ hz.1 (by simp [h])
        · exact absurd hzv.symm hz.2
  let U' : Set V := {u : V | u ∉ ({x, y, w} : Set V)}
  let P : Set V := {p ∈ U' | ∀ u ∈ U', u ≠ p → G.Adj p u}
  let Q : Set V := U' \ P
  have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
  have hyw : y ≠ w := fun h ↦ hw_not (by simp [h])
  have hPU' : P ⊆ U' := Set.sep_subset _ _
  have hQU' : Q ⊆ U' := Set.sdiff_subset
  have hPQ_eq : P ∪ Q = U' := Set.union_sdiff_self.trans (Set.union_eq_self_of_subset_left hPU')
  have hNw : G.neighborSet w = P ∪ Q := by
    rw [hPQ_eq]
    ext u
    rw [mem_neighborSet]
    refine ⟨fun hwu hmem ↦ ?_, fun hu ↦ ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hyw ((hadj_x w).mp hwu.symm).symm
      · exact hnyw hwu.symm
      · exact G.loopless.irrefl u hwu
    · have hu_xy : u ∉ ({x, y} : Set V) := fun h ↦ hu <| by
        rcases h with rfl | rfl <;> simp
      have huw : u ≠ w := fun h ↦ hu (by simp [h])
      exact hZ_adj w hwZ u hu_xy huw
  have hw_deg_pos : ∃ u, G.Adj w u := by
    have hle : 1 ≤ G.degree w := hmd ▸ G.minDegree_le_degree w
    rw [← G.card_neighborFinset_eq_degree] at hle
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hle)
    exact ⟨u, (G.mem_neighborFinset w u).mp hu⟩
  have hne_PQ : (P ∪ Q).Nonempty := by
    obtain ⟨u, hu⟩ := hw_deg_pos
    exact ⟨u, by rw [← hNw, mem_neighborSet]; exact hu⟩
  have hQ_witness : ∀ q ∈ Q, ∃ v ∈ Q, v ≠ q ∧ ¬ G.Adj q v := by
    intro q ⟨hqU, hqnotP⟩
    have hq_not_all : ¬ ∀ u ∈ U', u ≠ q → G.Adj q u := fun h ↦ hqnotP ⟨hqU, h⟩
    push Not at hq_not_all
    obtain ⟨v, hvU, hvq, hnqv⟩ := hq_not_all
    have hvnotP : v ∉ P := fun hvP ↦ hnqv (hvP.2 q hqU hvq.symm).symm
    exact ⟨v, ⟨hvU, hvnotP⟩, hvq, hnqv⟩
  rw [isInF1_def]
  refine ⟨x, y, w, P, Q, hxy, hxw, hyw, disjoint_sdiff_self_right, ?_, ?_, ?_, hne_PQ, ?_, hNx,
    hNw, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun a ha haP ↦ (hPU' haP) ha
  · exact Set.disjoint_left.mpr fun a ha haQ ↦ (hQU' haQ) ha
  · rw [Set.union_assoc, hPQ_eq]
    ext v
    simp only [Set.mem_union, U', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em _
  · rintro ⟨q, hq⟩
    obtain ⟨v, hvQ, hvq, _⟩ := hQ_witness q hq
    exact ⟨q, hq, v, hvQ, hvq.symm⟩
  · intro p hp u hu hup
    rw [hPQ_eq] at hu
    exact hp.2 u hu hup
  · intro q hq
    obtain ⟨v, hvQ, hvq, hnqv⟩ := hQ_witness q hq
    have hq_xy : q ∉ ({x, y} : Set V) := fun h ↦ hq.1 <| by rcases h with rfl | rfl <;> simp
    have hv_xy : v ∉ ({x, y} : Set V) := fun h ↦ hvQ.1 <| by rcases h with rfl | rfl <;> simp
    by_contra hnyq
    exact hnqv (hZ_adj q ⟨hq_xy, hnyq⟩ v hv_xy hvq)
  · rintro ⟨q, hq⟩ hu
    obtain ⟨v, hvQ, hvq, hnqv⟩ := hQ_witness q hq
    have hne' : (⟨q, hq⟩ : Q) ≠ ⟨v, hvQ⟩ := fun heq ↦ hvq (congrArg Subtype.val heq).symm
    exact hnqv (hu hne')

/-- Every disconnected graph in `\mathcal{F}_1` of order `n` is isomorphic to `K_2 ∪ K_{n-2}`. -/
theorem disconnected_isInF1_iso [Fintype V] {G : SimpleGraph V} (hG : IsInF1 G)
    (hdisc : ¬ G.Connected) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 2)))) := by
  classical
  have : Nonempty V := hG.nonempty
  rw [isInF1_def] at hG
  rcases hG with ⟨x, y, w, P, Q, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, _, _, hNx, hNw, hP, hyQ, _⟩
  have hadj_xy : G.Adj x y := show y ∈ G.neighborSet x by rw [hNx]; rfl
  have hadj_w : ∀ u ∈ P ∪ Q, G.Adj w u := fun u hu ↦ by rw [← mem_neighborSet, hNw]; exact hu
  have hreach_w : ∀ u ∈ {w} ∪ P ∪ Q, G.Reachable w u := by
    intro u hu
    rcases hu with (huw | huP) | huQ
    · rw [Set.mem_singleton_iff.mp huw]
    · exact (hadj_w u (Or.inl huP)).reachable
    · exact (hadj_w u (Or.inr huQ)).reachable
  have hnot_reach_xw : ¬ G.Reachable x w := by
    intro hxw_r
    refine hdisc ⟨fun a b ↦ ?_⟩
    have hreach_x : ∀ v : V, G.Reachable x v := fun v ↦ by
      have hv : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
      rcases hv with (hxyw | hvP) | hvQ
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
        rcases hxyw with hvx | hvy | hvw
        · rw [hvx]
        · rw [hvy]; exact hadj_xy.reachable
        · rw [hvw]; exact hxw_r
      · exact hxw_r.trans (hreach_w v (Or.inl (Or.inr hvP)))
      · exact hxw_r.trans (hreach_w v (Or.inr hvQ))
    exact (hreach_x a).symm.trans (hreach_x b)
  have hnot_adj_y : ∀ u ∈ P ∪ Q, ¬ G.Adj y u := fun u hu hadj ↦
    hnot_reach_xw (hadj_xy.reachable.trans (hadj.reachable.trans (hadj_w u hu).symm.reachable))
  have hQ_empty : Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    hnot_adj_y q (Or.inr hq) (hyQ q hq)
  have hnot_adj_yw : ¬ G.Adj y w := fun hadj ↦
    hnot_reach_xw (hadj_xy.reachable.trans hadj.reachable)
  have hnot_adj_x : ∀ u, G.Adj x u → u = y := fun u h ↦ by
    have : u ∈ G.neighborSet x := h
    rw [hNx, Set.mem_singleton_iff] at this
    exact this
  have hcard_left : Fintype.card {v : V // v = x ∨ v = y} = 2 := by
    have hsub : Finset.univ.filter (fun v : V ↦ v = x ∨ v = y) = {x, y} := by
      ext v; simp
    rw [Fintype.card_subtype, hsub, Finset.card_pair hxy]
  have hcard_right : Fintype.card {v : V // ¬ (v = x ∨ v = y)} = Fintype.card V - 2 := by
    rw [Fintype.card_subtype_compl, hcard_left]
  let eLeft : {v : V // v = x ∨ v = y} ≃ Fin 2 := Fintype.equivFinOfCardEq hcard_left
  let eRight : {v : V // ¬ (v = x ∨ v = y)} ≃ Fin (Fintype.card V - 2) :=
    Fintype.equivFinOfCardEq hcard_right
  have hin_wP : ∀ v : V, ¬ (v = x ∨ v = y) → v = w ∨ v ∈ P := by
    intro v hv
    have hv_mem : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
    rcases hv_mem with (hxyw | hvP) | hvQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
      rcases hxyw with rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hv
      · exact absurd (Or.inr rfl) hv
      · exact Or.inl rfl
    · exact Or.inr hvP
    · rw [hQ_empty] at hvQ; exact False.elim hvQ
  have hadj_wP : ∀ u v : V, ¬ (u = x ∨ u = y) → ¬ (v = x ∨ v = y) → u ≠ v → G.Adj u v := by
    intro u v hu hv huv
    rcases hin_wP u hu with rfl | huP <;> rcases hin_wP v hv with rfl | hvP
    · exact absurd rfl huv
    · exact hadj_w v (Or.inl hvP)
    · exact (hadj_w u (Or.inl huP)).symm
    · exact hP u huP v (Or.inl hvP) huv.symm
  have hno_cross : ∀ u v : V, (u = x ∨ u = y) → ¬ (v = x ∨ v = y) → ¬ G.Adj u v := by
    intro u v hu hv hadj
    rcases hin_wP v hv with hvw | hvP
    · rw [hvw] at hadj
      rcases hu with rfl | rfl
      · exact hyw (hnot_adj_x w hadj).symm
      · exact hnot_adj_yw hadj
    · rcases hu with rfl | rfl
      · have hvy : v = y := hnot_adj_x v hadj
        exact hv (Or.inr hvy)
      · exact hnot_adj_y v (Or.inl hvP) hadj
  let eqV : V ≃ Fin 2 ⊕ Fin (Fintype.card V - 2) :=
    (Equiv.sumCompl (fun v : V ↦ v = x ∨ v = y)).symm.trans (eLeft.sumCongr eRight)
  have heq_pos : ∀ a (ha : a = x ∨ a = y), eqV a = Sum.inl (eLeft ⟨a, ha⟩) := fun a ha ↦ by
    dsimp only [eqV]
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := fun v ↦ v = x ∨ v = y) ha]
    rfl
  have heq_neg : ∀ a (ha : ¬ (a = x ∨ a = y)), eqV a = Sum.inr (eRight ⟨a, ha⟩) := fun a ha ↦ by
    dsimp only [eqV]
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := fun v ↦ v = x ∨ v = y) ha]
    rfl
  refine ⟨{
    toEquiv := eqV
    map_rel_iff' := by
      intro u v
      by_cases hu : u = x ∨ u = y <;> by_cases hv : v = x ∨ v = y
      · simp only [heq_pos u hu, heq_pos v hv, sum_adj, top_adj, ne_eq,
          EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
        refine ⟨fun huv ↦ ?_, fun hadj heq ↦ ?_⟩
        · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact hadj_xy
          · exact hadj_xy.symm
          · exact absurd rfl huv
        · subst heq; exact G.loopless.irrefl u hadj
      · rw [heq_pos u hu, heq_neg v hv]
        simp [hno_cross u v hu hv]
      · rw [heq_neg u hu, heq_pos v hv]
        have hnot : ¬ G.Adj u v := fun hadj ↦ hno_cross v u hv hu hadj.symm
        simp [hnot]
      · simp only [heq_neg u hu, heq_neg v hv, sum_adj, top_adj, ne_eq,
          EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
        refine ⟨fun huv ↦ hadj_wP u v hu hv huv, fun hadj heq ↦ ?_⟩
        subst heq; exact G.loopless.irrefl u hadj }⟩

end MinDegreeOneNoUniversal

/-! ### 4. Singleton Coalition Graphs of `\mathcal{F}_1` (`\mathcal{H}_1`) -/

section FamilyH1

variable {V : Type*}

/-- The singleton coalition graph of every graph in `\mathcal{F}_1` belongs to `\mathcal{H}_1`. -/
theorem isInH1_singletonCoalitionGraph_of_isInF1 {G : SimpleGraph V} (hG : IsInF1 G) :
    IsInH1 (singletonCoalitionGraph G) := by
  have hnu := hG.not_isUniversal
  rw [isInF1_def] at hG
  rcases hG with ⟨x, y, w, P, Q, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, hne, hQ2, hNx, hNw, hP, hyQ,
    hQnu⟩
  have hadj_xy : G.Adj x y := show y ∈ G.neighborSet x by rw [hNx]; rfl
  have hadj_x : ∀ u, G.Adj x u ↔ u = y := fun u ↦ by
    have : u ∈ G.neighborSet x ↔ u ∈ ({y} : Set V) := by rw [hNx]
    simpa [mem_neighborSet] using this
  have hadj_w : ∀ u, G.Adj w u ↔ u ∈ P ∪ Q := fun u ↦ by
    have : u ∈ G.neighborSet w ↔ u ∈ P ∪ Q := by rw [hNw]
    simpa [mem_neighborSet] using this
  have hdisj_xy_B : Disjoint ({x, y} : Set V) (P ∪ {w} ∪ Q) := by
    rw [Set.disjoint_left]
    intro a ha haB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases haB with (haP | rfl) | haQ
    · exact Set.disjoint_left.mp hdP (by rcases ha with rfl | rfl <;> simp) haP
    · rcases ha with h | h <;> [exact hxw h.symm; exact hyw h.symm]
    · exact Set.disjoint_left.mp hdQ (by rcases ha with rfl | rfl <;> simp) haQ
  have huniv_split : ∀ v : V, v ∈ ({x, y} : Set V) ∨ v ∈ P ∪ {w} ∪ Q := by
    intro v
    have hv : v ∈ {x, y, w} ∪ P ∪ Q := huniv ▸ Set.mem_univ v
    rcases hv with (hxyw | hvP) | hvQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
      rcases hxyw with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inl (Or.inl hvP))
    · exact Or.inr (Or.inr hvQ)
  have hbip : (singletonCoalitionGraph G).IsBipartiteWith {x, y} (P ∪ {w} ∪ Q) := by
    refine ⟨hdisj_xy_B, fun u v huv ↦ ?_⟩
    rw [singletonCoalitionGraph_adj_iff, observation_one (hnu u) (hnu v)] at huv
    rcases huniv_split u with hu | hu <;> rcases huniv_split v with hv | hv
    · exfalso
      obtain ⟨z, hz1, hz2⟩ := huv w
      have hz_xy : z ∈ ({x, y} : Set V) := by
        rcases hz1 with rfl | rfl <;> assumption
      rw [mem_closedNeighborSet] at hz2
      rcases hz2 with rfl | hwz
      · exact Set.disjoint_left.mp hdisj_xy_B hz_xy (Or.inl (Or.inr rfl))
      · have hzPQ : z ∈ P ∪ Q := (hadj_w z).mp hwz
        rcases hzPQ with hzP | hzQ
        · exact Set.disjoint_left.mp hdisj_xy_B hz_xy (Or.inl (Or.inl hzP))
        · exact Set.disjoint_left.mp hdisj_xy_B hz_xy (Or.inr hzQ)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exfalso
      obtain ⟨z, hz1, hz2⟩ := huv x
      have hz_B : z ∈ P ∪ {w} ∪ Q := by
        rcases hz1 with rfl | rfl <;> assumption
      rw [mem_closedNeighborSet] at hz2
      rcases hz2 with rfl | hxz
      · exact Set.disjoint_left.mp hdisj_xy_B (by simp) hz_B
      · have hzy : z = y := (hadj_x z).mp hxz
        subst hzy
        exact Set.disjoint_left.mp hdisj_xy_B (by simp) hz_B
  have hy_adj : ∀ b ∈ P ∪ {w} ∪ Q, (singletonCoalitionGraph G).Adj y b := by
    intro b hb
    rw [singletonCoalitionGraph_adj_iff, observation_one (hnu y) (hnu b)]
    intro z
    rcases huniv_split z with hz | hz
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hzx | hzy
      · rw [hzx]; exact ⟨y, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr hadj_xy⟩
      · rw [hzy]; exact ⟨y, Or.inl rfl, by simp [mem_closedNeighborSet]⟩
    · by_cases hbz : b = z
      · rw [← hbz]; exact ⟨b, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
      · rcases hz with (hzP | rfl) | hzQ
        · refine ⟨b, Or.inr rfl, ?_⟩
          rw [mem_closedNeighborSet]
          rcases hb with (hbP | rfl) | hbQ
          · exact Or.inr (hP z hzP b (Or.inl hbP) hbz)
          · exact Or.inr ((hadj_w z).mpr (Or.inl hzP)).symm
          · exact Or.inr (hP z hzP b (Or.inr hbQ) hbz)
        · refine ⟨b, Or.inr rfl, ?_⟩
          rw [mem_closedNeighborSet]
          rcases hb with (hbP | rfl) | hbQ
          · exact Or.inr ((hadj_w b).mpr (Or.inl hbP))
          · exact absurd rfl hbz
          · exact Or.inr ((hadj_w b).mpr (Or.inr hbQ))
        · exact ⟨y, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr (hyQ z hzQ).symm⟩
  have hx_adj : ∀ b ∈ P ∪ {w} ∪ Q,
      (singletonCoalitionGraph G).Adj x b ↔ b ∈ P ∪ {w} := by
    intro b hb
    refine ⟨fun hadj ↦ ?_, fun hbPw ↦ ?_⟩
    · by_contra hb_not
      have hbQ : b ∈ Q := by
        rcases hb with h | h
        · exact absurd h hb_not
        · exact h
      have hnu_b := hQnu ⟨b, hbQ⟩
      have hex : ∃ q' : Q, q' ≠ ⟨b, hbQ⟩ ∧ ¬ (G.induce Q).Adj ⟨b, hbQ⟩ q' := by
        by_contra hall
        push Not at hall
        exact hnu_b fun q' hne' ↦ hall q' hne'.symm
      obtain ⟨⟨q', hq'Q⟩, hne', hnbq'⟩ := hex
      have hq'b : q' ≠ b := fun heq ↦ hne' (Subtype.ext heq)
      rw [singletonCoalitionGraph_adj_iff, observation_one (hnu x) (hnu b)] at hadj
      obtain ⟨z, hz1, hz2⟩ := hadj q'
      rw [mem_closedNeighborSet] at hz2
      rcases hz1 with rfl | rfl
      · rcases hz2 with h | h
        · exact Set.disjoint_left.mp hdQ (by simp [h]) hq'Q
        · exact Set.disjoint_left.mp hdQ (by simp [(hadj_x q').mp h.symm]) hq'Q
      · rcases hz2 with h | h
        · exact hq'b h.symm
        · exact hnbq' h.symm
    · rw [singletonCoalitionGraph_adj_iff, observation_one (hnu x) (hnu b)]
      intro z
      rcases huniv_split z with hz | hz
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hzx | hzy
        · rw [hzx]; exact ⟨x, Or.inl rfl, by simp [mem_closedNeighborSet]⟩
        · rw [hzy]
          exact ⟨x, Or.inl rfl, by rw [mem_closedNeighborSet]; exact Or.inr hadj_xy.symm⟩
      · by_cases hbz : b = z
        · rw [← hbz]; exact ⟨b, Or.inr rfl, by simp [mem_closedNeighborSet]⟩
        · refine ⟨b, Or.inr rfl, ?_⟩
          rw [mem_closedNeighborSet]
          rcases hbPw with hbP | rfl
          · rcases hz with (hzP | rfl) | hzQ
            · exact Or.inr (hP b hbP z (Or.inl hzP) (Ne.symm hbz)).symm
            · exact Or.inr ((hadj_w b).mpr (Or.inl hbP))
            · exact Or.inr (hP b hbP z (Or.inr hzQ) (Ne.symm hbz)).symm
          · rcases hz with (hzP | rfl) | hzQ
            · exact Or.inr ((hadj_w z).mpr (Or.inl hzP)).symm
            · exact absurd rfl hbz
            · exact Or.inr ((hadj_w z).mpr (Or.inr hzQ)).symm
  rw [isInH1_def]
  exact ⟨x, y, w, P, Q, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, hne, hQ2, hbip, hy_adj, hx_adj⟩

/-- Every graph in `\mathcal{H}_1` has a nonempty vertex set. -/
lemma IsInH1.nonempty {H : SimpleGraph V} (hH : IsInH1 H) : Nonempty V := by
  rw [isInH1_def] at hH
  obtain ⟨x₁, _⟩ := hH
  exact ⟨x₁⟩

/-- No vertex of a graph in `\mathcal{H}_1` is universal. -/
lemma IsInH1.not_isUniversal {H : SimpleGraph V} (hH : IsInH1 H) (v : V) : ¬ H.IsUniversal v := by
  rw [isInH1_def] at hH
  rcases hH with ⟨x₁, y₁, w₁, P₁, Q₁, hxy, _, _, _, hdP, hdQ, huniv, hne, _, hbip, _, _⟩
  intro hv
  have hv_mem : v ∈ {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ := huniv ▸ Set.mem_univ v
  rcases hv_mem with (hxyw | hvP) | hvQ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
    rcases hxyw with hvx | hvy | hvw
    · rw [hvx] at hv
      have hbad : y₁ ∈ P₁ ∪ {w₁} ∪ Q₁ := hbip.mem_of_mem_adj (by simp) (hv hxy)
      exact Set.disjoint_left.mp hbip.disjoint (by simp) hbad
    · rw [hvy] at hv
      have hbad : x₁ ∈ P₁ ∪ {w₁} ∪ Q₁ := hbip.mem_of_mem_adj (by simp) (hv hxy.symm)
      exact Set.disjoint_left.mp hbip.disjoint (by simp) hbad
    · rw [hvw] at hv
      obtain ⟨u, hu⟩ := hne
      have huw : w₁ ≠ u := fun h ↦ by
        rcases hu with huP | huQ
        · exact Set.disjoint_left.mp hdP (by simp) (h ▸ huP)
        · exact Set.disjoint_left.mp hdQ (by simp) (h ▸ huQ)
      have huB : u ∈ P₁ ∪ {w₁} ∪ Q₁ := hu.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
      have hbad : u ∈ ({x₁, y₁} : Set V) :=
        hbip.mem_of_mem_adj' (Or.inl (Or.inr rfl)) (hv huw).symm
      exact Set.disjoint_left.mp hbip.disjoint hbad huB
  · have hvw : v ≠ w₁ := fun h ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hvP)
    have hwA : w₁ ∈ ({x₁, y₁} : Set V) :=
      hbip.mem_of_mem_adj' (Or.inl (Or.inl hvP)) (hv hvw).symm
    exact Set.disjoint_left.mp hbip.disjoint hwA (Or.inl (Or.inr rfl))
  · have hvw : v ≠ w₁ := fun h ↦ Set.disjoint_left.mp hdQ (by simp) (h ▸ hvQ)
    have hwA : w₁ ∈ ({x₁, y₁} : Set V) :=
      hbip.mem_of_mem_adj' (Or.inr hvQ) (hv hvw).symm
    exact Set.disjoint_left.mp hbip.disjoint hwA (Or.inl (Or.inr rfl))

/-- Witness extraction for `\mathcal{H}_1` together with explicit open neighborhoods, vertex
degrees, and minimum degree. -/
lemma IsInH1.exists_degree_summary [Fintype V] {H : SimpleGraph V} (hH : IsInH1 H) :
    ∃ x₁ y₁ w₁ : V, ∃ P₁ Q₁ : Set V,
      x₁ ≠ y₁ ∧ x₁ ≠ w₁ ∧ y₁ ≠ w₁ ∧
      Disjoint P₁ Q₁ ∧ Disjoint ({x₁, y₁, w₁} : Set V) P₁ ∧ Disjoint ({x₁, y₁, w₁} : Set V) Q₁ ∧
      {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ = Set.univ ∧ (P₁ ∪ Q₁).Nonempty ∧
      (Q₁.Nonempty → ∃ q₁ ∈ Q₁, ∃ q₂ ∈ Q₁, q₁ ≠ q₂) ∧
      H.IsBipartiteWith {x₁, y₁} (P₁ ∪ {w₁} ∪ Q₁) ∧
      (∀ b ∈ P₁ ∪ {w₁} ∪ Q₁, H.Adj y₁ b) ∧
      (∀ b ∈ P₁ ∪ {w₁} ∪ Q₁, H.Adj x₁ b ↔ b ∈ P₁ ∪ {w₁}) ∧
      H.neighborSet y₁ = P₁ ∪ {w₁} ∪ Q₁ ∧
      H.neighborSet x₁ = P₁ ∪ {w₁} ∧
      (∀ b ∈ P₁ ∪ {w₁}, H.neighborSet b = {x₁, y₁}) ∧
      (∀ q ∈ Q₁, H.neighborSet q = {y₁}) ∧
      (∀ [DecidableRel H.Adj],
        H.degree y₁ = Fintype.card V - 2 ∧
        H.degree x₁ = P₁.ncard + 1 ∧
        (∀ b ∈ P₁ ∪ {w₁}, H.degree b = 2) ∧
        (∀ q ∈ Q₁, H.degree q = 1)) ∧
      (Q₁.Nonempty → graphMinDegree H = 1) ∧
      (Q₁ = ∅ → graphMinDegree H = 2) := by
  rw [isInH1_def] at hH
  rcases hH with ⟨x₁, y₁, w₁, P₁, Q₁, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, hne, hQ2, hbip, hy, hx⟩
  have hNy : H.neighborSet y₁ = P₁ ∪ {w₁} ∪ Q₁ := by
    ext v
    refine ⟨fun hv ↦ hbip.mem_of_mem_adj (by simp) hv, fun hv ↦ hy v hv⟩
  have hNx : H.neighborSet x₁ = P₁ ∪ {w₁} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ (hx v (Or.inl hv)).mpr hv⟩
    have hvB : v ∈ P₁ ∪ {w₁} ∪ Q₁ := hbip.mem_of_mem_adj (by simp) hv
    exact (hx v hvB).mp hv
  have hNb : ∀ b ∈ P₁ ∪ {w₁}, H.neighborSet b = {x₁, y₁} := by
    intro b hb
    ext v
    refine ⟨fun hv ↦ hbip.mem_of_mem_adj' (Or.inl hb) hv.symm, fun hv ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ((hx b (Or.inl hb)).mpr hb).symm
    · exact (hy b (Or.inl hb)).symm
  have hNq : ∀ q ∈ Q₁, H.neighborSet q = {y₁} := by
    intro q hq
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hvA : v ∈ ({x₁, y₁} : Set V) := hbip.mem_of_mem_adj' (Or.inr hq) hv.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvA
      rcases hvA with rfl | rfl
      · have hqPw : q ∈ P₁ ∪ {w₁} := (hx q (Or.inr hq)).mp hv.symm
        exfalso
        rcases hqPw with hqP | rfl
        · exact Set.disjoint_left.mp hPQ hqP hq
        · exact Set.disjoint_left.mp hdQ (by simp) hq
      · rfl
    · rw [Set.mem_singleton_iff] at hv
      subst hv
      exact (hy q (Or.inr hq)).symm
  have hdegs : ∀ [DecidableRel H.Adj],
      H.degree y₁ = Fintype.card V - 2 ∧
      H.degree x₁ = P₁.ncard + 1 ∧
      (∀ b ∈ P₁ ∪ {w₁}, H.degree b = 2) ∧
      (∀ q ∈ Q₁, H.degree q = 1) := by
    intro _
    classical
    refine ⟨?_, ?_, fun b hb ↦ ?_, fun q hq ↦ ?_⟩
    · have hnf : H.neighborFinset y₁ = Finset.univ \ {x₁, y₁} := by
        ext v
        rw [mem_neighborFinset, ← mem_neighborSet, hNy, Finset.mem_sdiff]
        refine ⟨fun hv ↦ ⟨Finset.mem_univ v, fun hmem ↦ ?_⟩, fun ⟨_, hmem⟩ ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact Set.disjoint_left.mp hbip.disjoint (by simpa using hmem) hv
        · have hv_mem : v ∈ {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ := huniv ▸ Set.mem_univ v
          rcases hv_mem with (hxyw | hvP) | hvQ
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
            rcases hxyw with hvx | hvy | hvw
            · rw [hvx] at hmem
              exact absurd (Finset.mem_insert_self x₁ _) hmem
            · rw [hvy] at hmem
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)) hmem
            · exact Or.inl (Or.inr hvw)
          · exact Or.inl (Or.inl hvP)
          · exact Or.inr hvQ
      rw [← H.card_neighborFinset_eq_degree, hnf,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hxy]
    · have hcoe : (H.neighborFinset x₁ : Set V) = insert w₁ P₁ := by
        rw [coe_neighborFinset, hNx, Set.union_singleton]
      have hwP₁ : w₁ ∉ P₁ := fun hwP ↦ Set.disjoint_left.mp hdP (by simp) hwP
      rw [← H.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, hcoe,
        Set.ncard_insert_of_notMem hwP₁ P₁.toFinite]
    · have hnf : H.neighborFinset b = {x₁, y₁} := by
        ext v
        have : v ∈ H.neighborSet b ↔ v ∈ ({x₁, y₁} : Set V) := by rw [hNb b hb]
        simpa using this
      rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_pair hxy]
    · have hnf : H.neighborFinset q = {y₁} := by
        ext v
        have : v ∈ H.neighborSet q ↔ v ∈ ({y₁} : Set V) := by rw [hNq q hq]
        simpa using this
      rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hmd1 : Q₁.Nonempty → graphMinDegree H = 1 := by
    rintro ⟨q, hq⟩
    classical
    obtain ⟨hdy, hdx, hdb, hdq⟩ := hdegs
    have hle : H.minDegree ≤ 1 := hdq q hq ▸ H.minDegree_le_degree q
    have : Nonempty V := ⟨x₁⟩
    have hge : 1 ≤ H.minDegree := by
      apply le_minDegree_of_forall_le_degree
      intro v
      have hv_mem : v ∈ {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ := huniv ▸ Set.mem_univ v
      rcases hv_mem with (hxyw | hvP) | hvQ
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
        rcases hxyw with hvx | hvy | hvw
        · rw [hvx, hdx]; omega
        · rw [hvy, hdy]
          have hinj : ({x₁, y₁, w₁} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
          have hcard3 : 3 ≤ Fintype.card V := hinj ▸ Finset.card_le_univ _
          omega
        · rw [hvw, hdb w₁ (Or.inr rfl)]; omega
      · rw [hdb v (Or.inl hvP)]; omega
      · rw [hdq v hvQ]
    rw [graphMinDegree_eq]
    exact le_antisymm hle hge
  have hmd2 : Q₁ = ∅ → graphMinDegree H = 2 := by
    intro hQe
    classical
    obtain ⟨hdy, hdx, hdb, _⟩ := hdegs
    have hPne : P₁.Nonempty := by simpa [hQe] using hne
    have hPpos : 1 ≤ P₁.ncard := hPne.ncard_pos P₁.toFinite
    have hle : H.minDegree ≤ 2 := hdb w₁ (Or.inr rfl) ▸ H.minDegree_le_degree w₁
    have : Nonempty V := ⟨x₁⟩
    have hge : 2 ≤ H.minDegree := by
      apply le_minDegree_of_forall_le_degree
      intro v
      have hv_mem : v ∈ {x₁, y₁, w₁} ∪ P₁ ∪ Q₁ := huniv ▸ Set.mem_univ v
      rcases hv_mem with (hxyw | hvP) | hvQ
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxyw
        rcases hxyw with hvx | hvy | hvw
        · rw [hvx, hdx]; omega
        · rw [hvy, hdy]
          obtain ⟨p, hpP⟩ := hPne
          have hpw : p ≠ w₁ := fun h ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hpP)
          have hpx : p ≠ x₁ := fun h ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hpP)
          have hpy : p ≠ y₁ := fun h ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hpP)
          have hinj : ({x₁, y₁, w₁, p} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxw, hpx.symm]),
              Finset.card_insert_of_notMem (by simp [hyw, hpy.symm]),
              Finset.card_pair hpw.symm]
          have hcard4 : 4 ≤ Fintype.card V := hinj ▸ Finset.card_le_univ _
          omega
        · rw [hvw, hdb w₁ (Or.inr rfl)]
      · rw [hdb v (Or.inl hvP)]
      · rw [hQe] at hvQ; exact False.elim hvQ
    rw [graphMinDegree_eq]
    exact le_antisymm hle hge
  exact ⟨x₁, y₁, w₁, P₁, Q₁, hxy, hxw, hyw, hPQ, hdP, hdQ, huniv, hne, hQ2, hbip, hy, hx,
    hNy, hNx, hNb, hNq, hdegs, hmd1, hmd2⟩

end FamilyH1

end Papers.arxiv_2304_07606
