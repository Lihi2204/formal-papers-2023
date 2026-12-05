module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning, "The
   minmin coalition number in graphs", arXiv:2307.01222, https://arxiv.org/abs/2307.01222.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01222.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

/-!
# Graphs with Small Minmin Coalition Number

Evaluations and characterizations of finite simple graphs with small minmin coalition number
$c_{\min}(G)$:
- Graphs of minimum degree `1` without universal vertices have $c_{\min}(G) = 2$
  (`minCoalitionNumber_eq_two_of_minDegree_eq_one`).
- Exact evaluation for stars $K_{1, r}$ with $r \ge 2$ (`minCoalitionNumber_star`) and
  characterization of nontrivial trees with $c_{\min}(T) = 2$
  (`IsTree.minCoalitionNumber_eq_two_of_not_star`, `IsTree.minCoalitionNumber_eq_two_iff`).
- Closed-neighborhood domination characterization of $3 \le c_{\min}(G)$ and $c_{\min}(G) = 2$ for
  graphs without universal vertices (`three_le_minCoalitionNumber_iff`,
  `minCoalitionNumber_eq_two_iff`).
- Closed formula for the minmin coalition number of all cycles $C_n$ with $n \ge 3$
  (`minCoalitionNumber_cycleGraph_ge_six`, `minCoalitionNumber_cycleGraph_three`,
  `minCoalitionNumber_cycleGraph_four`, `minCoalitionNumber_cycleGraph_five`,
  `minCoalitionNumber_cycleGraph`).
- Verification of $c_{\min} = 2$ for the $14$-vertex Heawood graph
  (`heawoodGraph_minCoalitionNumber_eq_two`) and counterexample on the $10$-vertex Petersen graph
  (`petersenGraph_closedNeighborSet_isDominatingSet`, `petersenGraph_minCoalitionNumber_eq_three`,
  `petersenGraph_minCoalitionNumber_ne_two`), where every closed neighborhood dominates so
  $c_{\min} = 3 \ne 2$.
-/

@[expose] public section

namespace Papers.arxiv_2307_01222

open SimpleGraph

/-! ### Partition Helpers -/

section Helpers

variable {V : Type*}

/-- Any nonempty finite graph with no universal vertex has at least `2` vertices. -/
lemma two_le_card_of_not_isUniversal {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hnuniv : ∀ v, ¬ G.IsUniversal v) : 2 ≤ Fintype.card V := by
  by_contra! hlt
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  exact hnuniv v fun w hne ↦ absurd (Subsingleton.elim v w) hne

private lemma not_isDominatingSet_singleton_of_not_isUniversal {G : SimpleGraph V} {u : V}
    (hu : ¬ G.IsUniversal u) : ¬ G.IsDominatingSet ({u} : Set V) := by
  intro hdom
  apply hu
  intro w hwu
  obtain ⟨z, hz, hadj⟩ := hdom w (Set.mem_singleton_iff.not.mpr hwu.symm)
  rw [Set.mem_singleton_iff] at hz
  exact (hz ▸ hadj).symm

private lemma minCoalitionNumber_le_two_of_isCoalition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (huniv : A ∪ B = Finset.univ) (hcoal : G.IsCoalition (A : Set V) (B : Set V)) :
    minCoalitionNumber G ≤ 2 := by
  let π := (Finpartition.indiscrete hA.ne_empty).extend hB.ne_empty
    (Finset.disjoint_coe.mp hcoal.disjoint_sets) huniv
  have hπ : G.IsCoalitionPartition π := by
    rw [isCoalitionPartition_iff]
    refine ⟨fun X hX _ ↦ ?_, fun X hX hdom ↦ ?_⟩
    · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact ⟨A, by simp [π], hcoal.symm⟩
      · exact ⟨B, by simp [π], hcoal⟩
    · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact absurd hdom hcoal.not_isDominatingSet_right
      · exact absurd hdom hcoal.not_isDominatingSet_left
  refine (minCoalitionNumber_le_card_parts hπ).trans ?_
  simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts]
  exact (Finset.card_insert_le _ _).trans (by simp)

private lemma minCoalitionNumber_le_three_of_isCoalition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C) (huniv : (A ∪ B) ∪ C = Finset.univ)
    (hcAB : G.IsCoalition (A : Set V) (B : Set V))
    (hcAC : G.IsCoalition (A : Set V) (C : Set V)) :
    minCoalitionNumber G ≤ 3 := by
  let π := ((Finpartition.indiscrete hA.ne_empty).extend hB.ne_empty hAB rfl).extend
    hC.ne_empty hABC huniv
  have hπ : G.IsCoalitionPartition π := by
    rw [isCoalitionPartition_iff]
    refine ⟨fun X hX _ ↦ ?_, fun X hX hdom ↦ ?_⟩
    · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨A, by simp [π], hcAC.symm⟩
      · exact ⟨A, by simp [π], hcAB.symm⟩
      · exact ⟨B, by simp [π], hcAB⟩
    · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
        Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact absurd hdom hcAC.not_isDominatingSet_right
      · exact absurd hdom hcAB.not_isDominatingSet_right
      · exact absurd hdom hcAB.not_isDominatingSet_left
  refine (minCoalitionNumber_le_card_parts hπ).trans ?_
  simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts]
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

private def closedNbhdFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ w = v ∨ G.Adj v w

private lemma coe_closedNbhdFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (closedNbhdFinset G v : Set V) = G.closedNeighborSet v := by
  ext w
  simp [closedNbhdFinset, mem_closedNeighborSet]

end Helpers

/-! ### Graphs of Minimum Degree One -/

section MinDegreeOne

/-- Every finite graph with minimum degree `1` and no universal vertex has minmin coalition
number `2`. -/
theorem minCoalitionNumber_eq_two_of_minDegree_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : G.minDegree = 1)
    (hnuniv : ∀ v, ¬ G.IsUniversal v) : minCoalitionNumber G = 2 := by
  classical
  have hV : 2 ≤ Fintype.card V := two_le_card_of_not_isUniversal hnuniv
  refine le_antisymm ?_ (two_le_minCoalitionNumber G hV)
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  have hx_deg : G.degree x = 1 := hx.symm.trans hmin
  obtain ⟨y, hxy, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx_deg
  have hny_univ : ¬ G.IsUniversal y := hnuniv y
  rw [IsUniversal] at hny_univ
  push Not at hny_univ
  obtain ⟨z, hzy, hnadj_yz⟩ := hny_univ
  have hzx : z ≠ x := fun hzx_eq ↦ hnadj_yz (hzx_eq ▸ hxy.symm)
  let V₁ : Finset V := {x, y}
  let V₂ : Finset V := Finset.univ \ V₁
  have hV₁_ne : V₁.Nonempty := ⟨x, by simp [V₁]⟩
  have hV₂_ne : V₂.Nonempty :=
    ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [V₁, hzx, hzy.symm]⟩⟩
  have huniv : V₁ ∪ V₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ V₁)
  have hnV₂ : ¬ G.IsDominatingSet (V₂ : Set V) := by
    intro hdom₂
    have hx_not : x ∉ (V₂ : Set V) := by simp [V₁, V₂]
    obtain ⟨w, hwV₂, hxw⟩ := hdom₂ x hx_not
    have hwy : w = y := hy_uniq w hxw
    have hy_not : y ∉ (V₂ : Set V) := by simp [V₁, V₂]
    exact hy_not (hwy ▸ hwV₂)
  have hnV₁ : ¬ G.IsDominatingSet (V₁ : Set V) := by
    intro hdom₁
    have hz_not : z ∉ (V₁ : Set V) := by simp [V₁, hzx, hzy.symm]
    obtain ⟨w, hwV₁, hzw⟩ := hdom₁ z hz_not
    simp only [V₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hwV₁
    rcases hwV₁ with rfl | rfl
    · exact hzy.symm (hy_uniq z hzw.symm)
    · exact hnadj_yz hzw.symm
  have hcoal : G.IsCoalition (V₁ : Set V) (V₂ : Set V) := by
    rw [isCoalition_iff]
    refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, hnV₁, hnV₂, ?_⟩
    simp [← Finset.coe_union, huniv]
  exact minCoalitionNumber_le_two_of_isCoalition hV₁_ne hV₂_ne huniv hcoal

end MinDegreeOne

/-! ### Stars and Trees -/

section StarsAndTrees

private def starGraphIsoCompleteBipartite {V : Type*} [DecidableEq V] (v : V) :
    starGraph v ≃g completeBipartiteGraph Unit {w : V // w ≠ v} where
  toFun x := if h : x = v then .inl () else .inr ⟨x, h⟩
  invFun
    | .inl () => v
    | .inr w => w.1
  left_inv x := by by_cases h : x = v <;> simp [h]
  right_inv x := by
    rcases x with u | ⟨w, hw⟩
    · obtain rfl : u = () := Subsingleton.elim u ()
      simp
    · simp [hw]
  map_rel_iff' {x y} := by
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, Ne.symm]

private noncomputable def starGraphIsoCompleteBipartiteFin {V : Type*} [Fintype V]
    [DecidableEq V] (v : V) :
    starGraph v ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1)) :=
  (starGraphIsoCompleteBipartite v).trans
    (completeBipartiteGraphCongr (Equiv.refl Unit)
      (Fintype.equivFinOfCardEq (by simp)))

/-- Every star $K_{1, r}$ with $r \ge 2$ has minmin coalition number `3`. -/
theorem minCoalitionNumber_star {r : ℕ} (hr : 2 ≤ r) :
    minCoalitionNumber (completeBipartiteGraph Unit (Fin r)) = 3 := by
  classical
  let G := completeBipartiteGraph Unit (Fin r)
  let c : Unit ⊕ Fin r := .inl ()
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine le_antisymm ?_ ?_
  · let A : Finset (Unit ⊕ Fin r) := {c}
    let B : Finset (Unit ⊕ Fin r) := {.inr i₀}
    let C : Finset (Unit ⊕ Fin r) := Finset.univ \ (A ∪ B)
    have hA : A.Nonempty := ⟨c, by simp [A]⟩
    have hB : B.Nonempty := ⟨.inr i₀, by simp [B]⟩
    have hC : C.Nonempty := ⟨.inr i₁, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, by simp [A, B, c, hi₀₁.symm]⟩⟩
    have hAB : Disjoint A B := by simp [A, B, c]
    have hABC : Disjoint (A ∪ B) C := disjoint_sdiff_self_right
    have huniv : (A ∪ B) ∪ C = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    let π := ((Finpartition.indiscrete hA.ne_empty).extend hB.ne_empty hAB rfl).extend
      hC.ne_empty hABC huniv
    have hnB : ¬ G.IsDominatingSet (B : Set (Unit ⊕ Fin r)) := by
      intro hdom
      obtain ⟨w, hw, hadj⟩ := hdom (.inr i₁) (by simp [B, hi₀₁.symm])
      rcases show w = .inr i₀ by simpa [B] using hw with rfl
      exact (by simp [G] : ¬ G.Adj (.inr i₁) (.inr i₀)) hadj
    have hnC : ¬ G.IsDominatingSet (C : Set (Unit ⊕ Fin r)) := by
      intro hdom
      obtain ⟨w, hw, hadj⟩ := hdom (.inr i₀) (by simp [C, B])
      have hwC : w ∈ C := hw
      simp only [C, A, B, c, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        Finset.mem_singleton, true_and, not_or] at hwC
      rcases w with ⟨⟩ | j
      · exact hwC.1 rfl
      · exact (by simp [G] : ¬ G.Adj (.inr i₀) (.inr j)) hadj
    have hdomBC : G.IsDominatingSet ((B : Set (Unit ⊕ Fin r)) ∪ (C : Set (Unit ⊕ Fin r))) := by
      intro w hw
      have hwA : w ∈ A := by
        have hw_univ : w ∈ (A ∪ B) ∪ C := huniv ▸ Finset.mem_univ w
        simp only [Finset.mem_union] at hw_univ
        rcases hw_univ with (hwA | hwB) | hwC
        · exact hwA
        · exact absurd (Or.inl hwB) hw
        · exact absurd (Or.inr hwC) hw
      rcases show w = c by simpa [A] using hwA with rfl
      exact ⟨.inr i₀, Or.inl (by simp [B]), by simp [G, c]⟩
    have hcoalBC : G.IsCoalition (B : Set (Unit ⊕ Fin r)) (C : Set (Unit ⊕ Fin r)) :=
      ⟨Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr fun x hxB hxC ↦
        (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right A hxB)), hnB, hnC, hdomBC⟩
    have hπ : G.IsCoalitionPartition π := by
      rw [isCoalitionPartition_iff]
      refine ⟨fun X hX hnX ↦ ?_, fun X hX hdom ↦ ?_⟩
      · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
          Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · exact ⟨B, by simp [π], hcoalBC.symm⟩
        · exact ⟨C, by simp [π], hcoalBC⟩
        · refine absurd (fun w hw ↦ ⟨c, by simp [A], ?_⟩) hnX
          rcases w with u | j
          · obtain rfl : u = () := Subsingleton.elim u ()
            exact absurd (by simp [A, c]) hw
          · simp [G, c]
      · simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts,
          Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · exact absurd hdom hnC
        · exact absurd hdom hnB
        · simp [A]
    refine (minCoalitionNumber_le_card_parts hπ).trans ?_
    simp only [π, Finpartition.extend_parts, Finpartition.indiscrete_parts]
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  · obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
    have hπ := hπ_min.isCoalitionPartition
    rw [← hπ_card]
    have hc_univ : G.IsUniversal c := fun w hw ↦ by
      rcases w with ⟨⟩ | j
      · exact absurd rfl hw
      · simp [G, c]
    have hc_mem : ({c} : Finset (Unit ⊕ Fin r)) ∈ π.parts :=
      singleton_mem_of_isUniversal hπ hc_univ
    let R := π.parts.erase {c}
    have hR_card : R.card + 1 = π.parts.card := Finset.card_erase_add_one hc_mem
    suffices 2 ≤ R.card by omega
    let L : Finset (Unit ⊕ Fin r) := Finset.univ.erase c
    have hL_dom : G.IsDominatingSet (L : Set (Unit ⊕ Fin r)) := by
      intro w hw
      have hwc : w = c := by simpa [L] using hw
      subst hwc
      exact ⟨.inr i₀, Finset.mem_erase.mpr ⟨by simp [c], Finset.mem_univ _⟩, by simp [G, c]⟩
    have hL_card : 2 ≤ L.card := by
      have hi₀L : (.inr i₀ : Unit ⊕ Fin r) ∈ L :=
        Finset.mem_erase.mpr ⟨by simp [c], Finset.mem_univ _⟩
      have hi₁L : (.inr i₁ : Unit ⊕ Fin r) ∈ L :=
        Finset.mem_erase.mpr ⟨by simp [c], Finset.mem_univ _⟩
      exact Finset.one_lt_card.mpr ⟨.inr i₀, hi₀L, .inr i₁, hi₁L, by simp [hi₀₁]⟩
    have hL_notMem : L ∉ π.parts := fun hL ↦ by
      have := hπ.2 L hL hL_dom
      omega
    obtain ⟨P₀, hP₀_mem, hi₀_P₀⟩ := π.exists_mem (Finset.mem_univ (.inr i₀))
    have hP₀_ne : P₀ ≠ {c} := fun heq ↦ by
      rw [heq, Finset.mem_singleton] at hi₀_P₀
      simp [c] at hi₀_P₀
    have hP₀_R : P₀ ∈ R := Finset.mem_erase.mpr ⟨hP₀_ne, hP₀_mem⟩
    by_contra! hR_lt
    have hR_one : R.card = 1 := by
      have hpos : 0 < R.card := Finset.card_pos.mpr ⟨P₀, hP₀_R⟩
      omega
    obtain ⟨P₁, hP₁_eq⟩ := Finset.card_eq_one.mp hR_one
    have hP₀_eq : P₀ = P₁ := Finset.mem_singleton.mp (hP₁_eq ▸ hP₀_R)
    subst hP₀_eq
    have hP₀L : P₀ = L := by
      ext x
      refine ⟨fun hx ↦ Finset.mem_erase.mpr ⟨fun hxc ↦ ?_, Finset.mem_univ x⟩, fun hx ↦ ?_⟩
      · have hdisj := π.disjoint hP₀_mem hc_mem hP₀_ne
        exact Finset.disjoint_left.mp hdisj hx (hxc ▸ Finset.mem_singleton_self c)
      · obtain ⟨Q, hQ_mem, hxQ⟩ := π.exists_mem (Finset.mem_univ x)
        by_cases hQc : Q = {c}
        · rw [hQc, Finset.mem_singleton] at hxQ
          exact absurd hxQ (Finset.mem_erase.mp hx).1
        · have hQR : Q ∈ R := Finset.mem_erase.mpr ⟨hQc, hQ_mem⟩
          rw [hP₁_eq, Finset.mem_singleton] at hQR
          exact hQR ▸ hxQ
    exact hL_notMem (hP₀L ▸ hP₀_mem)

/-- Every nontrivial finite tree that is not a star $K_{1, r}$ ($r \ge 2$) has minmin coalition
number `2`. -/
theorem IsTree.minCoalitionNumber_eq_two_of_not_star {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 2 ≤ Fintype.card V)
    (hnstar : ¬ ∃ r ≥ 2, Nonempty (T ≃g completeBipartiteGraph Unit (Fin r))) :
    minCoalitionNumber T = 2 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases huniv : ∃ v : V, T.IsUniversal v
  · obtain ⟨v, hv⟩ := huniv
    have hT_eq : T = starGraph v :=
      eq_starGraph_of_isUniversal_of_cliqueFree_three hv hT.isAcyclic.cliqueFree_three
    subst hT_eq
    have hcard2 : Fintype.card V = 2 := by
      by_contra! hne2
      have hge2 : Fintype.card V - 1 ≥ 2 := by omega
      exact hnstar ⟨Fintype.card V - 1, hge2, ⟨starGraphIsoCompleteBipartiteFin v⟩⟩
    have hT_top : starGraph v = ⊤ := by
      rw [eq_top_iff_forall_isUniversal]
      intro w z hwz
      by_cases hwv : w = v
      · subst hwv
        exact hv hwz
      · by_cases hzv : z = v
        · subst hzv
          exact (hv hwz.symm).symm
        · have hsub : Subsingleton {x : V // x ≠ v} :=
            Fintype.card_le_one_iff_subsingleton.mp (by simp [hcard2])
          have heq : (⟨w, hwv⟩ : {x : V // x ≠ v}) = ⟨z, hzv⟩ := Subsingleton.elim _ _
          exact absurd (congrArg Subtype.val heq) hwz
    rw [hT_top, minCoalitionNumber_top, hcard2]
  · push Not at huniv
    exact minCoalitionNumber_eq_two_of_minDegree_eq_one T
      hT.minDegree_eq_one_of_nontrivial huniv

/-- A nontrivial finite tree $T$ has minmin coalition number `2` if and only if $T$ is not
isomorphic to a star $K_{1, r}$ with $r \ge 2$. -/
theorem IsTree.minCoalitionNumber_eq_two_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    minCoalitionNumber T = 2 ↔
      ¬ ∃ r ≥ 2, Nonempty (T ≃g completeBipartiteGraph Unit (Fin r)) := by
  refine ⟨fun h2 ⟨r, hr, ⟨e⟩⟩ ↦ ?_, IsTree.minCoalitionNumber_eq_two_of_not_star hT hV⟩
  rw [Iso.minCoalitionNumber_eq e, minCoalitionNumber_star hr] at h2
  omega

end StarsAndTrees

/-! ### Closed-Neighborhood Characterization of $c_{\min}(G) = 2$ and $c_{\min}(G) \ge 3$ -/

section ClosedNeighborhoodCharacterization

/-- For a nonempty finite graph `G` with no universal vertex, `3 ≤ minCoalitionNumber G` holds
if and only if every closed neighborhood `G.closedNeighborSet v` is a dominating set of `G`. -/
theorem three_le_minCoalitionNumber_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hnuniv : ∀ v, ¬ G.IsUniversal v) :
    3 ≤ minCoalitionNumber G ↔ ∀ v : V, G.IsDominatingSet (G.closedNeighborSet v) := by
  classical
  have htwo : 2 ≤ minCoalitionNumber G :=
    two_le_minCoalitionNumber G (two_le_card_of_not_isUniversal hnuniv)
  refine ⟨fun h3 v ↦ ?_, fun hdom ↦ ?_⟩
  · by_contra hndom
    let S : Finset V := G.closedNeighborFinset v
    let R : Finset V := Finset.univ \ S
    have hS_ne : S.Nonempty := ⟨v, G.self_mem_closedNeighborFinset v⟩
    have hnv : ¬ G.IsUniversal v := hnuniv v
    rw [IsUniversal] at hnv
    push Not at hnv
    obtain ⟨w, hvw, hnadj⟩ := hnv
    have hw_notS : w ∉ S := by
      rw [G.mem_closedNeighborFinset]
      rintro (rfl | hadj)
      · exact hvw rfl
      · exact hnadj hadj
    have hR_ne : R.Nonempty := ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS⟩⟩
    have huniv : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hnS : ¬ G.IsDominatingSet (S : Set V) := by
      simpa [S, G.coe_closedNeighborFinset v] using hndom
    have hnR : ¬ G.IsDominatingSet (R : Set V) := by
      intro hdomR
      have hv_notR : v ∉ (R : Set V) := by simp [R, S]
      obtain ⟨u, huR, hvu⟩ := hdomR v hv_notR
      have huS : u ∈ S := (G.mem_closedNeighborFinset v u).mpr (Or.inr hvu)
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp huR)).2 huS
    have hcoal : G.IsCoalition (S : Set V) (R : Set V) := by
      rw [isCoalition_iff]
      refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, hnS, hnR, ?_⟩
      simp [← Finset.coe_union, huniv]
    have hle2 := minCoalitionNumber_le_two_of_isCoalition hS_ne hR_ne huniv hcoal
    omega
  · by_contra! hlt3
    have hcard2 : minCoalitionNumber G = 2 := by omega
    obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
    have hπ := hπ_min.isCoalitionPartition
    obtain ⟨A, B, _, hparts⟩ := Finset.card_eq_two.mp (hπ_card.trans hcard2)
    have hnA : ¬ G.IsDominatingSet (A : Set V) := by
      intro hdomA
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hπ.2 A (by simp [hparts]) hdomA)
      exact not_isDominatingSet_singleton_of_not_isUniversal (hnuniv u) (by simpa using hdomA)
    have hnB : ¬ G.IsDominatingSet (B : Set V) := by
      intro hdomB
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hπ.2 B (by simp [hparts]) hdomB)
      exact not_isDominatingSet_singleton_of_not_isUniversal (hnuniv u) (by simpa using hdomB)
    rw [isDominatingSet_iff] at hnA
    push Not at hnA
    obtain ⟨u, huA, hu_nadj⟩ := hnA
    have huniv : A ∪ B = Finset.univ := by
      have hsup := π.sup_parts
      rw [hparts, Finset.sup_insert, Finset.sup_singleton, id_eq] at hsup
      exact hsup
    have hsub : G.closedNeighborSet u ⊆ (B : Set V) := by
      intro z hz
      have hz_univ : z ∈ (A : Set V) ∪ (B : Set V) := by
        simp [← Finset.coe_union, huniv]
      rcases hz_univ with hzA | hzB
      · rcases (G.mem_closedNeighborSet u z).mp hz with rfl | hadj
        · exact absurd hzA huA
        · exact absurd hadj (hu_nadj z hzA)
      · exact hzB
    exact hnB ((hdom u).mono hsub)

/-- For a nonempty finite graph `G` with no universal vertex, `minCoalitionNumber G = 2` holds if
and only if some vertex `v` has a non-dominating closed neighborhood `G.closedNeighborSet v`. -/
theorem minCoalitionNumber_eq_two_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hnuniv : ∀ v, ¬ G.IsUniversal v) :
    minCoalitionNumber G = 2 ↔ ∃ v : V, ¬ G.IsDominatingSet (G.closedNeighborSet v) := by
  have htwo : 2 ≤ minCoalitionNumber G :=
    two_le_minCoalitionNumber G (two_le_card_of_not_isUniversal hnuniv)
  have hiff := not_congr (three_le_minCoalitionNumber_iff G hnuniv)
  push Not at hiff
  exact (by omega : minCoalitionNumber G = 2 ↔ minCoalitionNumber G < 3).trans hiff

end ClosedNeighborhoodCharacterization

/-! ### Cycle Graphs -/

section Cycles

private lemma fin_add_one_val {n : ℕ} [NeZero n] {x : Fin n} {a : ℕ}
    (hx : x.val = a) (ha : a + 1 < n) : (x + 1).val = a + 1 := by
  simp [Fin.val_add, hx, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt ha]

private lemma cycleGraph_not_isUniversal {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ¬ (cycleGraph n).IsUniversal v := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2 : (2 : Fin n).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
  intro hv
  have hne : v ≠ v + 2 := by
    intro heq
    have h20 : (2 : Fin n) = 0 :=
      add_left_cancel (a := v) (b := 2) (c := 0) (by simpa using heq.symm)
    have hval := congrArg Fin.val h20
    rw [h2, Fin.val_zero] at hval
    omega
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hv hne) with h12 | h23
  · have h21 : (2 : Fin n) = 1 := add_left_cancel (a := v) (b := 2) (c := 1) h12
    have hval := congrArg Fin.val h21
    rw [h2, h1] at hval
    omega
  · have h30 : (2 : Fin n) + 1 = 0 :=
      add_left_cancel (a := v) (b := 2 + 1) (c := 0) (by simpa [add_assoc] using h23.symm)
    have hval := congrArg Fin.val h30
    rw [fin_add_one_val h2 (by omega), Fin.val_zero] at hval
    omega

/-- Every cycle graph $C_n$ with $n \ge 6$ has minmin coalition number `2`. -/
theorem minCoalitionNumber_cycleGraph_ge_six {n : ℕ} (hn : 6 ≤ n) :
    minCoalitionNumber (cycleGraph n) = 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [minCoalitionNumber_eq_two_iff (cycleGraph n) (cycleGraph_not_isUniversal (by omega))]
  refine ⟨0, fun hdom ↦ ?_⟩
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2 : (2 : Fin n).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h3 : (3 : Fin n).val = 3 := by simp [Nat.mod_eq_of_lt (by omega : 3 < n)]
  have h4 : ((3 : Fin n) + 1).val = 4 := fin_add_one_val h3 (by omega)
  have h5 : (((3 : Fin n) + 1) + 1).val = 5 := fin_add_one_val h4 (by omega)
  have h3_not : (3 : Fin n) ∉ (cycleGraph n).closedNeighborSet 0 := by
    rw [mem_closedNeighborSet]
    rintro (h30 | hadj)
    · have hv := congrArg Fin.val h30
      rw [h3, Fin.val_zero] at hv
      omega
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h31 | h04
      · rw [zero_add] at h31
        have hv := congrArg Fin.val h31
        rw [h3, h1] at hv
        omega
      · have hv := congrArg Fin.val h04
        rw [Fin.val_zero, h4] at hv
        omega
  obtain ⟨u, hu, hadj⟩ := hdom 3 h3_not
  rw [mem_closedNeighborSet] at hu
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h3u
  · rcases hu with h40 | hadj04
    · have hv := congrArg Fin.val h40
      rw [h4, Fin.val_zero] at hv
      omega
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj04 with h41 | h05
      · rw [zero_add] at h41
        have hv := congrArg Fin.val h41
        rw [h4, h1] at hv
        omega
      · have hv := congrArg Fin.val h05
        rw [Fin.val_zero, h5] at hv
        omega
  · rcases hu with rfl | hadj0u
    · rw [zero_add] at h3u
      have hv := congrArg Fin.val h3u
      rw [h3, h1] at hv
      omega
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj0u with rfl | h0u
      · rw [zero_add] at h3u
        have hv := congrArg Fin.val h3u
        rw [h3, fin_add_one_val h1 (by omega)] at hv
        omega
      · have hv := congrArg Fin.val (h3u.trans h0u.symm)
        rw [h3, Fin.val_zero] at hv
        omega

/-- The $3$-cycle $C_3$ has minmin coalition number `3`. -/
theorem minCoalitionNumber_cycleGraph_three : minCoalitionNumber (cycleGraph 3) = 3 := by
  rw [cycleGraph_three_eq_top, minCoalitionNumber_top, Fintype.card_fin]

/-- The $4$-cycle $C_4$ has minmin coalition number `4`. -/
theorem minCoalitionNumber_cycleGraph_four : minCoalitionNumber (cycleGraph 4) = 4 := by
  refine le_antisymm ((minCoalitionNumber_le_card (cycleGraph 4)).trans_eq (Fintype.card_fin 4)) ?_
  obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition (cycleGraph 4)
  have hπ := hπ_min.isCoalitionPartition
  rw [← hπ_card]
  have hdom2 : ∀ S : Finset (Fin 4),
      2 ≤ S.card → (cycleGraph 4).IsDominatingSet (S : Set (Fin 4)) := by decide
  have hcard1 : ∀ A ∈ π.parts, A.card = 1 := by
    intro A hA
    have hpos : 0 < A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
    by_contra! hne1
    exact hne1 (hπ.2 A hA (hdom2 A (by omega)))
  have hsum := π.sum_card_parts
  rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- The $5$-cycle $C_5$ has minmin coalition number `3`. -/
theorem minCoalitionNumber_cycleGraph_five : minCoalitionNumber (cycleGraph 5) = 3 := by
  have h3 : 3 ≤ minCoalitionNumber (cycleGraph 5) := by
    rw [three_le_minCoalitionNumber_iff (cycleGraph 5) (cycleGraph_not_isUniversal (by omega))]
    have hdec : ∀ v : Fin 5, (cycleGraph 5).IsDominatingSet
        ((closedNbhdFinset (cycleGraph 5) v : Finset (Fin 5)) : Set (Fin 5)) := by decide
    intro v
    rw [← coe_closedNbhdFinset (cycleGraph 5) v]
    exact hdec v
  have hle3 : minCoalitionNumber (cycleGraph 5) ≤ 3 := by
    let A : Finset (Fin 5) := {1, 2}
    let B : Finset (Fin 5) := {0}
    let C : Finset (Fin 5) := {3, 4}
    have hA : A.Nonempty := by decide
    have hB : B.Nonempty := by decide
    have hC : C.Nonempty := by decide
    have hAB : Disjoint A B := by decide
    have hABC : Disjoint (A ∪ B) C := by decide
    have huniv : (A ∪ B) ∪ C = Finset.univ := by decide
    have hcAB : (cycleGraph 5).IsCoalition (A : Set (Fin 5)) (B : Set (Fin 5)) := by decide
    have hcAC : (cycleGraph 5).IsCoalition (A : Set (Fin 5)) (C : Set (Fin 5)) := by decide
    exact minCoalitionNumber_le_three_of_isCoalition hA hB hC hAB hABC huniv hcAB hcAC
  omega

/-- Closed formula for the minmin coalition number of a cycle $C_n$ ($n \ge 3$). -/
theorem minCoalitionNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    minCoalitionNumber (cycleGraph n) = if 6 ≤ n then 2 else if n = 4 then 4 else 3 := by
  by_cases h6 : 6 ≤ n
  · simp [h6, minCoalitionNumber_cycleGraph_ge_six h6]
  · rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl
    · simp [minCoalitionNumber_cycleGraph_three]
    · simp [minCoalitionNumber_cycleGraph_four]
    · simp [minCoalitionNumber_cycleGraph_five]

end Cycles

/-! ### Heawood Graph Application and Petersen Graph Counterexample -/

section HeawoodAndPetersen

/-- Vertex type of the $14$-vertex Heawood graph ($7$ points and $7$ lines of the Fano plane). -/
abbrev HeawoodVertex : Type := Fin 7 ⊕ Fin 7

/-- The $14$-vertex Heawood graph, defined as the point-line incidence graph of the Fano plane
using the cyclic difference set $\{0, 1, 3\} \subseteq \mathbb{Z}/7\mathbb{Z}$. -/
def heawoodGraph : SimpleGraph HeawoodVertex where
  Adj u v := match u, v with
    | .inl p, .inr l =>
        let d := (l.val + 7 - p.val) % 7
        d = 0 ∨ d = 1 ∨ d = 3
    | .inr l, .inl p =>
        let d := (l.val + 7 - p.val) % 7
        d = 0 ∨ d = 1 ∨ d = 3
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

instance decidableRel_heawoodGraph : DecidableRel heawoodGraph.Adj
  | .inl p, .inr l =>
      let d := (l.val + 7 - p.val) % 7
      inferInstanceAs (Decidable (d = 0 ∨ d = 1 ∨ d = 3))
  | .inr l, .inl p =>
      let d := (l.val + 7 - p.val) % 7
      inferInstanceAs (Decidable (d = 0 ∨ d = 1 ∨ d = 3))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The $14$-vertex Heawood graph has no universal vertex. -/
theorem heawoodGraph_not_isUniversal : ∀ v : HeawoodVertex, ¬ heawoodGraph.IsUniversal v := by
  have h : ∀ v : HeawoodVertex, ∃ w : HeawoodVertex, v ≠ w ∧ ¬ heawoodGraph.Adj v w := by decide
  exact fun v hv ↦ let ⟨w, hvw, hnadj⟩ := h v; hnadj (hv hvw)

/-- No closed neighborhood in `heawoodGraph` is a dominating set. -/
theorem heawoodGraph_not_isDominatingSet_closedNeighborSet :
    ∀ v : HeawoodVertex, ¬ heawoodGraph.IsDominatingSet (heawoodGraph.closedNeighborSet v) := by
  have h : ∀ v : HeawoodVertex,
      ¬ heawoodGraph.IsDominatingSet
        ((closedNbhdFinset heawoodGraph v : Finset HeawoodVertex) : Set HeawoodVertex) := by decide
  intro v
  rw [← coe_closedNbhdFinset heawoodGraph v]
  exact h v

/-- The Heawood graph has minmin coalition number `2`. -/
theorem heawoodGraph_minCoalitionNumber_eq_two : minCoalitionNumber heawoodGraph = 2 :=
  (minCoalitionNumber_eq_two_iff heawoodGraph heawoodGraph_not_isUniversal).mpr
    ⟨.inl 0, heawoodGraph_not_isDominatingSet_closedNeighborSet (.inl 0)⟩

/-- The $10$-vertex Petersen graph has no universal vertex. -/
theorem petersenGraph_not_isUniversal : ∀ v : Fin 5 × Bool, ¬ petersenGraph.IsUniversal v := by
  have h : ∀ v : Fin 5 × Bool, ∃ w : Fin 5 × Bool, v ≠ w ∧ ¬ petersenGraph.Adj v w := by decide
  exact fun v hv ↦ let ⟨w, hvw, hnadj⟩ := h v; hnadj (hv hvw)

/-- Every closed neighborhood in `petersenGraph` is a dominating set (refuting the claim in the
source paper that the Petersen graph has a vertex whose closed neighborhood fails to dominate). -/
theorem petersenGraph_closedNeighborSet_isDominatingSet :
    ∀ v : Fin 5 × Bool, petersenGraph.IsDominatingSet (petersenGraph.closedNeighborSet v) := by
  have h : ∀ v : Fin 5 × Bool,
      petersenGraph.IsDominatingSet
        ((closedNbhdFinset petersenGraph v : Finset (Fin 5 × Bool)) : Set (Fin 5 × Bool)) := by
    decide
  intro v
  rw [← coe_closedNbhdFinset petersenGraph v]
  exact h v

/-- The Petersen graph has minmin coalition number `3`. -/
theorem petersenGraph_minCoalitionNumber_eq_three : minCoalitionNumber petersenGraph = 3 := by
  have h3 : 3 ≤ minCoalitionNumber petersenGraph :=
    (three_le_minCoalitionNumber_iff petersenGraph petersenGraph_not_isUniversal).mpr
      petersenGraph_closedNeighborSet_isDominatingSet
  have hle3 : minCoalitionNumber petersenGraph ≤ 3 := by
    let P₁ : Finset (Fin 5 × Bool) := {(0, false), (1, false)}
    let P₂ : Finset (Fin 5 × Bool) := {(4, false), (0, true)}
    let R : Finset (Fin 5 × Bool) := Finset.univ \ (P₁ ∪ P₂)
    have hP₁ : P₁.Nonempty := by decide
    have hP₂ : P₂.Nonempty := by decide
    have hR : R.Nonempty := by decide
    have h12 : Disjoint P₁ P₂ := by decide
    have h12R : Disjoint (P₁ ∪ P₂) R := disjoint_sdiff_self_right
    have huniv : (P₁ ∪ P₂) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc12 : petersenGraph.IsCoalition (P₁ : Set (Fin 5 × Bool))
        (P₂ : Set (Fin 5 × Bool)) := by decide
    have hc1R : petersenGraph.IsCoalition (P₁ : Set (Fin 5 × Bool))
        (R : Set (Fin 5 × Bool)) := by decide
    exact minCoalitionNumber_le_three_of_isCoalition hP₁ hP₂ hR h12 h12R huniv hc12 hc1R
  omega

/-- The Petersen graph has minmin coalition number not equal to `2`, serving as a counterexample
to the claim in the source paper that its minmin coalition number equals `2`. -/
theorem petersenGraph_minCoalitionNumber_ne_two : minCoalitionNumber petersenGraph ≠ 2 := by
  rw [petersenGraph_minCoalitionNumber_eq_three]
  decide

end HeawoodAndPetersen

end Papers.arxiv_2307_01222
