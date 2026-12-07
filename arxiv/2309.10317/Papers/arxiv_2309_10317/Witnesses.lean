module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Hong Wang, "Projective
   dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs",
   arXiv:2309.10317v1, https://arxiv.org/abs/2309.10317v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10317.Examples

/-!
# Joint Non-Vacuity Witnesses (`lem:8`, `thm:3`, `thm:4`, `cor:3`) and Literal Counterexamples

This module constructs concrete intended-domain witnesses over arbitrary `[Field k]` showing that
the hypotheses of `lem_8_weightedRootedForest`, `thm_3_isAttachedUnicyclic`,
`thm_3_cycle_union_rootedTrees`, `thm_4_isOrientedUnicyclic`, and `cor_3_depth_isOrientedUnicyclic`
are jointly satisfiable, and formalizes literal counterexamples and necessity proofs for the
repaired hypotheses:

1. `witness_thm_3_connected_unicyclic`: 6-vertex connected attached unicyclic graph
   (`C_5` + pendant arc `0 → 5`) with weights `(2, 2, 2, 2, 2, 1)`.
2. `witness_thm_3_cycle_union_rootedTrees`: explicit `C_5 ∪ T_0` digraph union satisfying all
   hypotheses of `thm_3_cycle_union_rootedTrees`.
3. `witness_thm_4_and_cor_3_disconnected`: disconnected 2-component oriented unicyclic graph
   (`C_3 ⊔ P_2`) on `Fin 5` with weights `(2, 2, 2, 1, 2)`, giving `reg = 6`, `pd = 3`, and
   `depth = 2`.
4. `thm_4_and_cor_3_literal_counterexample`, `thm_4_literal_disproof`, `cor_3_literal_disproof`:
   4-vertex connected oriented unicyclic graph `ce4Digraph` (`0 → 1, 1 → 2, 0 → 2, 3 → 0`) with
   weights `(2, 2, 2, 1)`, satisfying all standing and explicit hypotheses of `thm:4` and `cor:3`
   while having `reg = 5 ≠ 4`, `pd = 2 ≠ 3`, and `depth = 2 ≠ 1`.
5. `lem_4_literal_counterexample`, `lem_4_literal_disproof`: `I₁ = ⊤`, `I₂ = (x₀²)` on `Fin 1`
   refutes Lemma 2.6 (`lem:4`) when properness (`I₁ ≠ ⊤, I₂ ≠ ⊤`) is omitted.
6. `lem_8_witness_star_forest` and necessity theorems (`lem_8_empty_counterexample`,
   `lem_8_isolated_counterexample`, `lem_8_source_weight_counterexample`,
   `lem_8_source_exemption_vacuity`): joint witness with a degree-2 source (`0 → 1, 0 → 2`,
   `3 → 4`) and necessity of `hne`, `hact`, `hw_src`, and `¬ D.IsSource v` in Lemma 3.2 (`lem:8`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

section NonVacuityWitnesses

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Joint non-vacuity witness for `thm_3_isAttachedUnicyclic`: 6-vertex connected attached
unicyclic graph (`C_5` + pendant leaf `0 → 5`) with weights `(2, 2, 2, 2, 2, 1)`. -/
theorem witness_thm_3_connected_unicyclic {k : Type} [Field k] :
    IsAttachedUnicyclic exm3J2Digraph ({0, 1, 2, 3, 4} : Finset (Fin 6)) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 6) k
      (MvPolynomial.weightedEdgeIdeal k exm3J2Digraph exm3J2Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3J2Digraph exm3J2Weight))) = 6 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 6) k
      (MvPolynomial.weightedEdgeIdeal k exm3J2Digraph exm3J2Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k exm3J2Digraph exm3J2Weight))) = 5 := by
  have hU := exm3J2Digraph_isAttachedUnicyclic
  have ⟨hreg, hpd⟩ := thm_3_isAttachedUnicyclic (k := k) (w := exm3J2Weight) hU
    (by intro v; fin_cases v <;> decide)
    (by
      intro v hdeg
      by_cases hv : v = 5
      · subst hv
        have hout : exm3J2Digraph.outDegree 5 = 0 := by
          rw [Digraph.outDegree_eq_zero_iff]
          intro y hy; simp only [exm3J2Digraph_adj] at hy; revert y hy; decide
        have hin : exm3J2Digraph.inDegree 5 = 1 := by
          have hin_set : exm3J2Digraph.inNeighborSet 5 = ({0} : Set (Fin 6)) := by
            ext x
            simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff, exm3J2Digraph_adj]
            fin_cases x <;> decide
          rw [Digraph.inDegree_def, hin_set, Set.ncard_singleton]
        omega
      · rw [exm3J2Weight_def]; fin_cases v <;> first | exact absurd rfl hv | decide)
  have harc : exm3J2Digraph.arcCount = 6 :=
    arcsAdjBool_arcCount exm3J2Arcs exm3J2Arcs_inj exm3J2Digraph_adj
  have hw : ∑ v : Fin 6, (exm3J2Weight v : ℤ) = 11 := by decide
  rw [harc, hw] at hreg
  rw [harc] at hpd
  exact ⟨hU, hreg, hpd⟩

/-- Joint non-vacuity witness for `thm_3_cycle_union_rootedTrees`: explicit `C_5 ∪ T_0` union
over `Fin 6` yielding `reg = 6` and `pd = 5`. -/
theorem witness_thm_3_cycle_union_rootedTrees {k : Type} [Field k] :
    let C : Finset (Fin 6) := {0, 1, 2, 3, 4}
    let C_n : Digraph (Fin 6) :=
      ⟨fun u v ↦ u ∈ C ∧ v ∈ C ∧ exm3J2Digraph.Adj u v⟩
    let T : Fin 1 → Digraph (Fin 6) := fun _ ↦ ⟨fun u v ↦ u = 0 ∧ v = 5⟩
    let D := C_n ⊔ digraphUnion T
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 6) k
      (MvPolynomial.weightedEdgeIdeal k D exm3J2Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D exm3J2Weight))) = 6 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 6) k
      (MvPolynomial.weightedEdgeIdeal k D exm3J2Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D exm3J2Weight))) = 5 := by
  let C : Finset (Fin 6) := {0, 1, 2, 3, 4}
  let C_n : Digraph (Fin 6) := ⟨fun u v ↦ u ∈ C ∧ v ∈ C ∧ exm3J2Digraph.Adj u v⟩
  let T : Fin 1 → Digraph (Fin 6) := fun _ ↦ ⟨fun u v ↦ u = 0 ∧ v = 5⟩
  let V_T : Fin 1 → Finset (Fin 6) := fun _ ↦ {0, 5}
  let r : Fin 1 → C := fun _ ↦ ⟨0, by decide⟩
  have hCn_edges : ∀ u v : Fin 6, C_n.Adj u v → u ∈ C ∧ v ∈ C := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hCn_cyc : IsDirectedCycle (C_n.induce C) := by
    let e₀ : (C : Set (Fin 6)) ≃ Fin 5 :=
      { toFun := fun x ↦ ⟨x.1.val, by
          have hx := x.2
          simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx | hx | hx <;> simp [hx]⟩
        invFun := fun i ↦ ⟨i.castLE (by omega), by fin_cases i <;> decide⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }
    have hCcard : Fintype.card (C : Set (Fin 6)) = 5 :=
      (Fintype.card_congr e₀).trans (Fintype.card_fin 5)
    have he₀_val : ∀ i : Fin 5, (e₀.symm i).1 = i.castLE (by omega) := fun _ ↦ rfl
    refine ⟨by rw [hCcard]; omega, exists_zmodEquiv_adj (R := (C_n.induce C).Adj) hCcard
      (by decide) e₀ fun i j ↦ ?_⟩
    rw [Digraph.induce_adj]
    simp only [C_n, C, exm3J2Digraph_adj, he₀_val]
    fin_cases i <;> fin_cases j <;> decide
  have hT_edges : ∀ j (u v : Fin 6), (T j).Adj u v → u ∈ V_T j ∧ v ∈ V_T j :=
    fun _ _ _ ⟨hu, hv⟩ ↦ ⟨hu ▸ by decide, hv ▸ by decide⟩
  have hT_tree : ∀ j, ((T j).induce (V_T j)).IsRootedTree := fun j ↦ by
    have hor : ((T j).induce (V_T j)).IsOriented := fun u v huv hvu ↦ by
      rw [Digraph.induce_adj] at huv hvu; exact absurd (huv.1.symm.trans hvu.2) (by decide)
    have : Nonempty (V_T j) := ⟨⟨0, by decide⟩⟩
    have hconn : ((T j).induce (V_T j)).toSimpleGraphInclusive.Connected := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      simp only [V_T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inl (Digraph.induce_adj.mpr ⟨rfl, rfl⟩)⟩
      · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inr (Digraph.induce_adj.mpr ⟨rfl, rfl⟩)⟩
      · exact SimpleGraph.Reachable.refl _
    have hedge : Nat.card ((T j).induce (V_T j)).toSimpleGraphInclusive.edgeSet + 1 =
        Nat.card (V_T j) := by
      have hset_e : ((T j).induce (V_T j)).toSimpleGraphInclusive.edgeSet =
          {s((⟨0, by decide⟩ : V_T j), (⟨5, by decide⟩ : V_T j))} := by
        ext e
        induction e using Sym2.ind with
        | h a b =>
            rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
            simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
              SimpleGraph.fromRel_adj, Digraph.induce_adj, T, Set.mem_singleton_iff, Sym2.eq_iff,
              ne_eq, Subtype.mk.injEq]
            simp only [V_T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      have hcard_e : Nat.card ((T j).induce (V_T j)).toSimpleGraphInclusive.edgeSet = 1 := by
        rw [Nat.card_coe_set_eq, hset_e, Set.ncard_singleton]
      have hcard_v : Nat.card (V_T j) = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
      omega
    have hsub_in : ∀ v : V_T j, (((T j).induce (V_T j)).inNeighborSet v).Subsingleton := by
      rintro ⟨v, hv⟩ ⟨x, hx⟩ hxv ⟨y, hy⟩ hyv
      rw [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj] at hxv hyv
      exact Subtype.ext (hxv.1.trans hyv.1.symm)
    exact ⟨⟨hor, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hedge⟩⟩, hsub_in⟩
  have hT_root : ∀ j (hr : (r j).1 ∈ V_T j), ((T j).induce (V_T j)).IsSource ⟨(r j).1, hr⟩ :=
    fun j hr ⟨x, hx⟩ hxr ↦ by
      rw [Digraph.induce_adj] at hxr
      dsimp only [T, r] at hxr
      exact absurd hxr.2 (by decide)
  have h_inter_C : ∀ j, (V_T j : Set (Fin 6)) ∩ (C : Set (Fin 6)) = {(r j).1} := fun j ↦ by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff, V_T, C, r,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  have h_disj : Pairwise fun i j : Fin 1 ↦
      Disjoint ((V_T i : Set (Fin 6)) \ C) ((V_T j : Set _) \ C) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have h_cover : ∀ v : Fin 6, v ∈ C ∨ ∃ j : Fin 1, v ∈ V_T j := fun v ↦ by
    fin_cases v <;> [left; left; left; left; left; right] <;> decide
  have ⟨hreg, hpd⟩ := thm_3_cycle_union_rootedTrees (k := k) (w := exm3J2Weight) hCn_edges hCn_cyc
    hT_edges hT_tree hT_root h_inter_C h_disj h_cover (by intro v; fin_cases v <;> decide)
    (by
      intro c hc
      rw [exm3J2Weight_def]
      fin_cases c <;> first | exact absurd hc (by decide) | decide)
    (by
      intro j ⟨v, hv⟩ hdeg
      by_cases hv5 : v = 5
      · subst hv5
        have hout : ((T j).induce (V_T j)).outDegree ⟨5, hv⟩ = 0 := by
          rw [Digraph.outDegree_eq_zero_iff]
          rintro ⟨y, hy⟩ hy'
          rw [Digraph.induce_adj] at hy'
          dsimp only [T] at hy'
          exact absurd hy'.1 (by decide)
        have hin : ((T j).induce (V_T j)).inDegree ⟨5, hv⟩ = 1 := by
          have hs : ((T j).induce (V_T j)).inNeighborSet ⟨5, hv⟩ = {⟨0, by decide⟩} := by
            ext ⟨x, hx⟩; simp only [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj,
              Set.mem_singleton_iff, T, Subtype.mk.injEq]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
          rw [Digraph.inDegree_def, hs, Set.ncard_singleton]
        omega
      · simp only [V_T, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · rw [exm3J2Weight_def]; change 2 ≤ ![2, 2, 2, 2, 2, 1] 0; decide
        · exact absurd rfl hv5)
  have hD_eq : C_n ⊔ digraphUnion T = exm3J2Digraph := by
    ext u v
    simp only [Digraph.sup_adj, digraphUnion_adj, C_n, T, exm3J2Digraph_adj,
      Finset.mem_insert, Finset.mem_singleton, C]
    fin_cases u <;> fin_cases v <;> decide
  have harc : (C_n ⊔ digraphUnion T).arcCount = 6 := by
    rw [hD_eq]; exact arcsAdjBool_arcCount exm3J2Arcs exm3J2Arcs_inj exm3J2Digraph_adj
  have hw : ∑ v : Fin 6, (exm3J2Weight v : ℤ) = 11 := by decide
  dsimp only
  rw [harc, hw] at hreg
  rw [harc] at hpd
  exact ⟨hreg, hpd⟩

private def witness4Arcs : Fin 4 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 2), (2, 0), (3, 4)]

/-- Disconnected 2-component oriented unicyclic graph (`C_3 ⊔ P_2`) on `Fin 5`. -/
def witness4Digraph : Digraph (Fin 5) where
  Adj u v := arcsAdjBool witness4Arcs u v = true

/-- Weights `(2, 2, 2, 1, 2)` satisfying all hypotheses of `thm:4` and `cor:3` on
`witness4Digraph`. -/
def witness4Weight : Fin 5 → ℕ := ![2, 2, 2, 1, 2]

/-- Joint non-vacuity witness for `thm_4_isOrientedUnicyclic` and
`cor_3_depth_isOrientedUnicyclic`: 2-component oriented unicyclic graph (`C_3` + `3 → 4`) with
weights `(2, 2, 2, 1, 2)`, yielding `reg = 6`, `pd = 3`, and `depth = 2`. -/
theorem witness_thm_4_and_cor_3_disconnected {k : Type} [Field k] :
    IsOrientedUnicyclic witness4Digraph ∧
    Nat.card witness4Digraph.WCC = 2 ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) k
      (MvPolynomial.weightedEdgeIdeal k witness4Digraph witness4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k witness4Digraph witness4Weight))) = 6 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 5) k
      (MvPolynomial.weightedEdgeIdeal k witness4Digraph witness4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k witness4Digraph witness4Weight))) = 3 ∧
    Ideal.depth (TauCeti.idealOfVars (Fin 5) k)
      (TauCeti.GradedModuleCat.toModuleCat.obj
        (TauCeti.ofIdealObj (Fin 5) k
          (MvPolynomial.weightedEdgeIdeal k witness4Digraph witness4Weight)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
            (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k witness4Digraph witness4Weight)))) =
      (2 : ℕ∞) := by
  let W₀ : witness4Digraph.WCC := witness4Digraph.toWCC 0
  let W₁ : witness4Digraph.WCC := witness4Digraph.toWCC 3
  have hreach01 : witness4Digraph.toSimpleGraphInclusive.Reachable 0 1 :=
    SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp only [witness4Digraph]; decide)⟩
  have hreach02 : witness4Digraph.toSimpleGraphInclusive.Reachable 0 2 :=
    SimpleGraph.Adj.reachable ⟨by decide, Or.inr (by simp only [witness4Digraph]; decide)⟩
  have hreach34 : witness4Digraph.toSimpleGraphInclusive.Reachable 3 4 :=
    SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp only [witness4Digraph]; decide)⟩
  have hnot03 : ¬ witness4Digraph.toSimpleGraphInclusive.Reachable 0 3 := by
    intro h
    obtain ⟨w⟩ := h
    have hstep : ∀ u v : Fin 5, (u = 0 ∨ u = 1 ∨ u = 2) →
        (witness4Digraph.Adj u v ∨ witness4Digraph.Adj v u) → (v = 0 ∨ v = 1 ∨ v = 2) := by
      simp only [witness4Digraph]; decide
    have hstay : ∀ x ∈ w.support, x = 0 ∨ x = 1 ∨ x = 2 := by
      have aux : ∀ {a b : Fin 5} (p : witness4Digraph.toSimpleGraphInclusive.Walk a b),
          (a = 0 ∨ a = 1 ∨ a = 2) → ∀ x ∈ p.support, x = 0 ∨ x = 1 ∨ x = 2 := by
        intro a b p ha
        induction p with
        | nil =>
            intro x hx
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            subst hx; exact ha
        | @cons a c b hac q ih =>
            intro x hx
            have hinv : c = 0 ∨ c = 1 ∨ c = 2 := hstep a c ha hac.2
            rcases List.mem_cons.mp (by simpa using hx) with rfl | hxq
            · exact ha
            · exact ih hinv x hxq
      exact aux w (Or.inl rfl)
    rcases hstay 3 w.end_mem_support with h | h | h <;> exact absurd h (by decide)
  have hW_cases : ∀ W : witness4Digraph.WCC, W = W₀ ∨ W = W₁ := by
    intro W
    obtain ⟨v, hv⟩ := W.carrier_nonempty
    have hWv : W = witness4Digraph.toWCC v := (Digraph.WCC.mem_carrier.mp hv).symm
    fin_cases v
    · left; exact hWv
    · left; exact hWv.trans (Digraph.toWCC_eq_iff_reachable.mpr hreach01.symm)
    · left; exact hWv.trans (Digraph.toWCC_eq_iff_reachable.mpr hreach02.symm)
    · right; exact hWv
    · right; exact hWv.trans (Digraph.toWCC_eq_iff_reachable.mpr hreach34.symm)
  have hW₀_ne_W₁ : W₀ ≠ W₁ := fun h ↦ hnot03 (Digraph.toWCC_eq_iff_reachable.mp h)
  have hW₀_mem : ∀ v : Fin 5, v ∈ W₀.carrier ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v; rw [Digraph.WCC.mem_carrier]
    fin_cases v
    · simp [W₀]
    · simp only [W₀, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hreach01.symm⟩
    · simp only [W₀, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ hreach02.symm⟩
    · simp only [W₀, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun h ↦ absurd h.symm hnot03, fun h ↦ absurd h (by decide)⟩
    · simp only [W₀, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun h ↦ absurd (hreach34.trans h).symm hnot03, fun h ↦ absurd h (by decide)⟩
  have hW₁_mem : ∀ v : Fin 5, v ∈ W₁.carrier ↔ v = 3 ∨ v = 4 := by
    intro v; rw [Digraph.WCC.mem_carrier]
    fin_cases v
    · simp only [W₁, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun h ↦ absurd h hnot03, fun h ↦ absurd h (by decide)⟩
    · simp only [W₁, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun h ↦ absurd (hreach01.trans h) hnot03, fun h ↦ absurd h (by decide)⟩
    · simp only [W₁, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun h ↦ absurd (hreach02.trans h) hnot03, fun h ↦ absurd h (by decide)⟩
    · simp [W₁]
    · simp only [W₁, Digraph.toWCC_eq_iff_reachable]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hreach34.symm⟩
  let _ : Fintype W₀.carrier := Fintype.ofFinite W₀.carrier
  have hW₀_cyc : IsDirectedCycle (witness4Digraph.induce W₀.carrier) := by
    let e₀ : W₀.carrier ≃ Fin 3 :=
      { toFun := fun x ↦ ⟨x.1.val, by
          have := (hW₀_mem x.1).mp x.2
          rcases this with h | h | h <;> simp [h]⟩
        invFun := fun i ↦ ⟨i.castLE (by omega), (hW₀_mem _).mpr (by fin_cases i <;> simp)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }
    have hcard : Fintype.card W₀.carrier = 3 := (Fintype.card_congr e₀).trans (Fintype.card_fin 3)
    have he₀_val : ∀ i : Fin 3, (e₀.symm i).1 = i.castLE (by omega) := fun _ ↦ rfl
    refine ⟨by rw [hcard],
      exists_zmodEquiv_adj (R := (witness4Digraph.induce W₀.carrier).Adj) hcard (by decide) e₀
        fun i j ↦ ?_⟩
    rw [Digraph.induce_adj, he₀_val, he₀_val]
    simp only [witness4Digraph]
    fin_cases i <;> fin_cases j <;> decide
  have hW₁_tree : (witness4Digraph.induce W₁.carrier).IsRootedTree ∧
      ∃ u v : W₁.carrier, (witness4Digraph.induce W₁.carrier).Adj u v := by
    let D₁ := witness4Digraph.induce W₁.carrier
    have h3 : (3 : Fin 5) ∈ W₁.carrier := (hW₁_mem 3).mpr (Or.inl rfl)
    have h4 : (4 : Fin 5) ∈ W₁.carrier := (hW₁_mem 4).mpr (Or.inr rfl)
    have h34 : D₁.Adj ⟨3, h3⟩ ⟨4, h4⟩ :=
      Digraph.induce_adj.mpr (by simp only [witness4Digraph]; decide)
    have hAdj_only : ∀ x y : W₁.carrier, D₁.Adj x y → x.1 = 3 ∧ y.1 = 4 := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rw [Digraph.induce_adj] at hxy
      rcases (hW₁_mem x).mp hx with rfl | rfl <;> rcases (hW₁_mem y).mp hy with rfl | rfl <;>
        revert hxy <;> simp only [witness4Digraph] <;> decide
    have hor : D₁.IsOriented := fun x y hxy hyx ↦ by
      have hx := hAdj_only x y hxy
      have hy := hAdj_only y x hyx
      exact absurd (hx.1.symm.trans hy.2) (by decide)
    have : Nonempty W₁.carrier := ⟨⟨3, h3⟩⟩
    have hconn : D₁.toSimpleGraphInclusive.Connected := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      rcases (hW₁_mem x).mp hx with rfl | rfl <;> rcases (hW₁_mem y).mp hy with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inl h34⟩
      · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inr h34⟩
      · exact SimpleGraph.Reachable.refl _
    have hedge : Nat.card D₁.toSimpleGraphInclusive.edgeSet + 1 = Nat.card W₁.carrier := by
      let _ := Fintype.ofFinite W₁.carrier
      have hset_e : D₁.toSimpleGraphInclusive.edgeSet = {s(⟨3, h3⟩, ⟨4, h4⟩)} := by
        ext e
        induction e using Sym2.ind with
        | h x y =>
            simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
              SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨_, hxy | hyx⟩
              · left
                exact ⟨Subtype.ext (hAdj_only x y hxy).1, Subtype.ext (hAdj_only x y hxy).2⟩
              · right
                exact ⟨Subtype.ext (hAdj_only y x hyx).2, Subtype.ext (hAdj_only y x hyx).1⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨by simp, Or.inl h34⟩
              · exact ⟨by simp, Or.inr h34⟩
      have hcard_e : Nat.card D₁.toSimpleGraphInclusive.edgeSet = 1 := by
        rw [Nat.card_coe_set_eq, hset_e, Set.ncard_singleton]
      have hcard_v : Nat.card W₁.carrier = 2 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr
          { toFun := fun x ↦ if x.1 = 3 then (0 : Fin 2) else 1
            invFun := fun i ↦ if i = 0 then ⟨3, h3⟩ else ⟨4, h4⟩
            left_inv := fun ⟨x, hx⟩ ↦ by rcases (hW₁_mem x).mp hx with rfl | rfl <;> simp
            right_inv := fun i ↦ by fin_cases i <;> simp }
      omega
    have hsub_in : ∀ v : W₁.carrier, (D₁.inNeighborSet v).Subsingleton := fun v x hx y hy ↦
      Subtype.ext ((hAdj_only x v hx).1.trans (hAdj_only y v hy).1.symm)
    exact ⟨⟨⟨hor, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hedge⟩⟩, hsub_in⟩,
      ⟨3, h3⟩, ⟨4, h4⟩, h34⟩
  have hU : IsOrientedUnicyclic witness4Digraph := by
    refine ⟨W₀, ⟨Finset.univ, hW₀_cyc.isAttachedUnicyclic⟩, fun W hW ↦ ?_⟩
    rcases hW_cases W with rfl | rfl
    · exact absurd rfl hW
    · exact hW₁_tree
  have hWCC_card : Nat.card witness4Digraph.WCC = 2 := by
    let _ := Fintype.ofFinite witness4Digraph.WCC
    let _ := Classical.decEq witness4Digraph.WCC
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun W ↦ if W = W₀ then (0 : Fin 2) else 1
        invFun := fun i ↦ if i = 0 then W₀ else W₁
        left_inv := fun W ↦ by rcases hW_cases W with rfl | rfl <;> simp [hW₀_ne_W₁.symm]
        right_inv := fun i ↦ by fin_cases i <;> simp [hW₀_ne_W₁.symm] }
  have hw_pos : ∀ v : Fin 5, 1 ≤ witness4Weight v := fun v ↦ by fin_cases v <;> decide
  have hw_src : ∀ v : Fin 5, witness4Digraph.IsSource v → witness4Weight v = 1 := fun v hs ↦ by
    fin_cases v
    · exact absurd (by simp only [witness4Digraph]; decide) (fun h ↦ hs.not_adj 2 h)
    · exact absurd (by simp only [witness4Digraph]; decide) (fun h ↦ hs.not_adj 0 h)
    · exact absurd (by simp only [witness4Digraph]; decide) (fun h ↦ hs.not_adj 1 h)
    · rfl
    · exact absurd (by simp only [witness4Digraph]; decide) (fun h ↦ hs.not_adj 3 h)
  have hw_deg : ∀ v : Fin 5, ¬ witness4Digraph.IsSource v →
      witness4Digraph.outDegree v + witness4Digraph.inDegree v ≠ 1 → 2 ≤ witness4Weight v :=
    fun v hns _ ↦ by
      fin_cases v
      · decide
      · decide
      · decide
      · exfalso
        apply hns
        intro x hx; simp only [witness4Digraph] at hx; revert x hx; decide
      · decide
  have ⟨hreg, hpd⟩ := thm_4_isOrientedUnicyclic (k := k) (w := witness4Weight)
    hU hw_pos hw_src hw_deg
  have hdepth := cor_3_depth_isOrientedUnicyclic (k := k) (w := witness4Weight)
    hU hw_pos hw_src hw_deg
  have harc : witness4Digraph.arcCount = 4 :=
    arcsAdjBool_arcCount witness4Arcs (by decide) fun _ _ ↦ Iff.rfl
  have hwsum : ∑ v : Fin 5, (witness4Weight v : ℤ) = 9 := by decide
  rw [harc, hwsum] at hreg
  rw [harc] at hpd
  rw [hWCC_card] at hdepth
  exact ⟨hU, hWCC_card, hreg, hpd, hdepth⟩

end NonVacuityWitnesses

/-! ### 2. Literal Counterexample and Disproofs for `thm:4`, Intro Thm. 2, and `cor:3` -/

section LiteralCounterexamples

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem polyReg_of_ideal_eq_ex {V k : Type} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem polyPd_of_ideal_eq_ex {V k : Type} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private def ce4Arcs : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (1, 2), (0, 2), (3, 0)]

private theorem ce4Arcs_inj : Function.Injective ce4Arcs := by decide

/-- Connected 4-vertex oriented unicyclic digraph (`0 → 1, 1 → 2, 0 → 2, 3 → 0`) whose 3-cycle
is acyclic rather than directed, refuting literal `thm:4`, Introduction Theorem 2, and `cor:3`. -/
def ce4Digraph : Digraph (Fin 4) where
  Adj u v := arcsAdjBool ce4Arcs u v = true

/-- Vertex weights `(2, 2, 2, 1)` on `ce4Digraph`, satisfying `1 ≤ w`, `w(s) = 1` at the unique
source `3` (`d(3) = 1`), and `2 ≤ w(v)` whenever `d(v) ≠ 1`. -/
def ce4Weight : Fin 4 → ℕ := ![2, 2, 2, 1]

private def pvarCe4 (i : Fin 4) (j : ℕ) (hj : j < max 1 (ce4Weight i)) :
    MvPolynomial.PolarVar ce4Weight :=
  ⟨i, ⟨j, hj⟩⟩

private def ce4Gens : Fin 4 → Finset (MvPolynomial.PolarVar ce4Weight) :=
  ![ {pvarCe4 0 0 (by decide), pvarCe4 1 0 (by decide), pvarCe4 1 1 (by decide)},
     {pvarCe4 1 0 (by decide), pvarCe4 2 0 (by decide), pvarCe4 2 1 (by decide)},
     {pvarCe4 0 0 (by decide), pvarCe4 2 0 (by decide), pvarCe4 2 1 (by decide)},
     {pvarCe4 3 0 (by decide), pvarCe4 0 0 (by decide), pvarCe4 0 1 (by decide)} ]

/-- Literal counterexample to Introduction Theorem 2 (`main.tex:671-677`), Theorem 3.5
(`main.tex:1092-1098`), and Corollary 3.6 (`main.tex:1115-1118`): `ce4Digraph` with `ce4Weight` is
connected, oriented, unicyclic (`|E| = |V| = 4`, `1` component), active at every vertex, satisfies
`1 ≤ w`, `w(s) = 1` at sources, and `d(v) ≠ 1 → 2 ≤ w(v)`, yet `reg(I(D)) = 5 ≠ 4`,
`pd(I(D)) = 2 ≠ 3`, and `depth(I(D)) = 2 ≠ 1`. -/
theorem thm_4_and_cor_3_literal_counterexample {k : Type} [Field k] :
    ce4Digraph.IsOriented ∧
    (∀ [DecidableRel ce4Digraph.toSimpleGraphInclusive.Adj],
      ce4Digraph.toSimpleGraphInclusive.IsUnicyclic) ∧
    (∀ v : Fin 4, v ∈ ce4Digraph.activeVertices) ∧
    Nat.card ce4Digraph.WCC = 1 ∧
    ce4Digraph.arcCount = 4 ∧
    ∑ v : Fin 4, (ce4Weight v : ℤ) = 7 ∧
    (∀ v : Fin 4, 1 ≤ ce4Weight v) ∧
    (∀ v : Fin 4, ce4Digraph.IsSource v → ce4Weight v = 1) ∧
    (∀ v : Fin 4, ce4Digraph.outDegree v + ce4Digraph.inDegree v ≠ 1 → 2 ≤ ce4Weight v) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))) = 5 ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))) ≠
      ((((∑ v : Fin 4, (ce4Weight v : ℤ)) - (ce4Digraph.arcCount : ℤ) + 1 : ℤ)) :
        WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))) = 2 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))) ≠
      ((ce4Digraph.arcCount - 1 : ℕ) : WithBot ℕ) ∧
    Ideal.depth (TauCeti.idealOfVars (Fin 4) k)
      (TauCeti.GradedModuleCat.toModuleCat.obj
        (TauCeti.ofIdealObj (Fin 4) k
          (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
            (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight)))) =
      (2 : ℕ∞) ∧
    Ideal.depth (TauCeti.idealOfVars (Fin 4) k)
      (TauCeti.GradedModuleCat.toModuleCat.obj
        (TauCeti.ofIdealObj (Fin 4) k
          (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
            (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight)))) ≠
      (Nat.card ce4Digraph.WCC : ℕ∞) := by
  have hor : ce4Digraph.IsOriented := by
    intro u v huv hvu
    simp only [ce4Digraph] at huv hvu
    revert u v huv hvu; decide
  have harc : ce4Digraph.arcCount = 4 :=
    arcsAdjBool_arcCount ce4Arcs ce4Arcs_inj fun _ _ ↦ Iff.rfl
  have hreach0 : ∀ v : Fin 4, ce4Digraph.toSimpleGraphInclusive.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp only [ce4Digraph]; decide)⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by simp only [ce4Digraph]; decide)⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inr (by simp only [ce4Digraph]; decide)⟩
  have hconn : ce4Digraph.toSimpleGraphInclusive.Connected :=
    ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hunic : ∀ [DecidableRel ce4Digraph.toSimpleGraphInclusive.Adj],
      ce4Digraph.toSimpleGraphInclusive.IsUnicyclic := by
    intro _
    have horient : ce4Digraph.IsOrientationOf ce4Digraph.toSimpleGraphInclusive := ⟨hor, rfl⟩
    refine ⟨hconn, ?_⟩
    rw [← horient.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]
  have hact : ∀ v : Fin 4, v ∈ ce4Digraph.activeVertices := fun v ↦ by
    rw [Digraph.mem_activeVertices_iff]
    fin_cases v
    · exact ⟨1, Or.inl (by simp only [ce4Digraph]; decide)⟩
    · exact ⟨0, Or.inr (by simp only [ce4Digraph]; decide)⟩
    · exact ⟨1, Or.inr (by simp only [ce4Digraph]; decide)⟩
    · exact ⟨0, Or.inl (by simp only [ce4Digraph]; decide)⟩
  have hWCC : Nat.card ce4Digraph.WCC = 1 := by
    have hW_eq : ∀ W : ce4Digraph.WCC, W = ce4Digraph.toWCC 0 := fun W ↦ by
      obtain ⟨v, hv⟩ := W.carrier_nonempty
      have hWv : W = ce4Digraph.toWCC v := (Digraph.WCC.mem_carrier.mp hv).symm
      exact hWv.trans (Digraph.toWCC_eq_iff_reachable.mpr (hconn.preconnected v 0))
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ (hW_eq a).trans (hW_eq b).symm⟩, ⟨ce4Digraph.toWCC 0⟩⟩
  have hwsum : ∑ v : Fin 4, (ce4Weight v : ℤ) = 7 := by decide
  have hw_pos : ∀ v : Fin 4, 1 ≤ ce4Weight v := fun v ↦ by fin_cases v <;> decide
  have hw_src : ∀ v : Fin 4, ce4Digraph.IsSource v → ce4Weight v = 1 := fun v hs ↦ by
    fin_cases v
    · exact absurd (by simp only [ce4Digraph]; decide) (fun h ↦ hs.not_adj 3 h)
    · exact absurd (by simp only [ce4Digraph]; decide) (fun h ↦ hs.not_adj 0 h)
    · exact absurd (by simp only [ce4Digraph]; decide) (fun h ↦ hs.not_adj 1 h)
    · rfl
  have hw_deg : ∀ v : Fin 4, ce4Digraph.outDegree v + ce4Digraph.inDegree v ≠ 1 →
      2 ≤ ce4Weight v := fun v hdeg ↦ by
    fin_cases v
    · decide
    · decide
    · decide
    · exfalso; apply hdeg
      have hout_set : ce4Digraph.outNeighborSet 3 = ({0} : Set (Fin 4)) := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff, ce4Digraph]
        fin_cases y <;> decide
      have hin_set : ce4Digraph.inNeighborSet 3 = (∅ : Set (Fin 4)) := by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
          ce4Digraph]
        fin_cases x <;> decide
      change ce4Digraph.outDegree 3 + ce4Digraph.inDegree 3 = 1
      rw [Digraph.outDegree_def, hout_set, Set.ncard_singleton,
        Digraph.inDegree_def, hin_set, Set.ncard_empty]
  let e : Fin 4 ≃ {p : Fin 4 × Fin 4 // ce4Digraph.Adj p.1 p.2} :=
    arcsEquiv ce4Arcs ce4Arcs_inj fun _ _ ↦ Iff.rfl
  have hpol_fam := polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily (k := k)
    hor.isLoopless ce4Weight ce4Weight e
  have hm_arc : ∀ t : Fin 4,
      arcPolarFinset ce4Weight ce4Weight (e t).1.1 (e t).1.2 = ce4Gens t := fun t ↦ by
    have he_t : (e t).1 = ce4Arcs t := arcsEquiv_apply_fst _ _ _ t
    rw [arcPolarFinset_eq_comp, he_t]
    fin_cases t <;> decide
  have hpol : MvPolynomial.polarizeIdeal k ce4Weight
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight) =
      TauCeti.squarefreeFamilyIdeal (k := k) ce4Gens := by
    rw [hpol_fam]; simp_rw [hm_arc]
  have hb := weightedEdge_minimalExponents_le (k := k) (w := ce4Weight) hor hw_pos
  have ⟨_, hreg_pol, hpd_pol⟩ := lem_6_polarization_invariance (k := k) ce4Weight
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight) hb
  let JGens : Fin 3 → Finset (MvPolynomial.PolarVar ce4Weight) := fun t ↦ ce4Gens t.castSucc
  let JpGens : Fin 2 → Finset (MvPolynomial.PolarVar ce4Weight) := fun t ↦ JGens t.succ
  have ⟨hreg_Jp, hpd_Jp⟩ := squarefreeFamilyIdeal_privateVar_reg_pd (k := k) (by decide) JpGens
    ![pvarCe4 1 0 (by decide), pvarCe4 0 0 (by decide)] (by decide) (by decide)
  rw [show (Finset.univ.biUnion JpGens).card = 4 from by decide] at hreg_Jp
  have hJp_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JpGens t \ JGens 0) =
      TauCeti.squarefreeFamilyIdeal (k := k)
        (fun _ : Fin 1 ↦ {pvarCe4 2 0 (by decide), pvarCe4 2 1 (by decide)}) :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  have ⟨hreg_Jpc0, hpd_Jpc0⟩ := squarefreeFamilyIdeal_one_reg_pd (k := k)
    (fun _ : Fin 1 ↦ {pvarCe4 2 0 (by decide), pvarCe4 2 1 (by decide)})
  have hreg_Jpc : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JpGens t \ JGens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (2 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJp_col, hreg_Jpc0]; decide
  have hpd_Jpc : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JpGens t \ JGens 0))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (0 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJp_col, hpd_Jpc0]
  have ⟨hreg_J, hpd_J⟩ := squarefreeFamilyIdeal_split_var (k := k) JGens (JGens 0) JpGens
    (squarefreeFamilyIdeal_eq_singleton_sup JGens (JGens 0) JpGens (by decide) (by decide))
    (pvarCe4 1 1 (by decide)) (by decide) (by decide) (by decide)
    hreg_Jp hpd_Jp hreg_Jpc hpd_Jpc
  rw [show (JGens 0).card = 3 from by decide] at hreg_J
  let C3ColRed : Fin 2 → Finset (MvPolynomial.PolarVar ce4Weight) :=
    ![ {pvarCe4 1 0 (by decide), pvarCe4 1 1 (by decide)},
       {pvarCe4 2 0 (by decide), pvarCe4 2 1 (by decide)} ]
  have hJ_col : TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JGens t \ ce4Gens 3) =
      TauCeti.squarefreeFamilyIdeal (k := k) C3ColRed :=
    squarefreeFamilyIdeal_eq_of_cover _ _ (by decide) (by decide)
  let r_C3 : Fin 2 → ℕ := ![1, 1]
  let m_C3 : ∀ i : Fin 2, Fin (r_C3 i) → Finset (MvPolynomial.PolarVar ce4Weight)
    | 0 => ![ C3ColRed 0 ]
    | 1 => ![ C3ColRed 1 ]
  have ⟨hreg_Jc0, hpd_Jc0⟩ := squarefreeFamilyIdeal_disjointBlocks_reg_pd (k := k)
    C3ColRed
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    r_C3 (by intro i; fin_cases i <;> decide) m_C3
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    (by intro i t; fin_cases i <;> fin_cases t <;> decide)
    C3ColRed (by decide) (by decide) ![2, 2] ![0, 0]
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (C3ColRed 0) (m_C3 0) (by decide) (c := 2) (by decide)).1
      · exact (restrictFinset_one_reg_pd (C3ColRed 1) (m_C3 1) (by decide) (c := 2) (by decide)).1)
    (fun i ↦ by
      fin_cases i
      · exact (restrictFinset_one_reg_pd (C3ColRed 0) (m_C3 0) (by decide) (c := 2) (by decide)).2
      · exact (restrictFinset_one_reg_pd (C3ColRed 1) (m_C3 1) (by decide) (c := 2) (by decide)).2)
  have hreg_Jc : TauCeti.polyReg (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JGens t \ ce4Gens 3))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (3 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ_col, hreg_Jc0]; rfl
  have hpd_Jc : TauCeti.polyPd (TauCeti.ofIdealObj _ k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ JGens t \ ce4Gens 3))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (1 : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hJ_col, hpd_Jc0]; rfl
  have ⟨hreg_tot, hpd_tot⟩ := squarefreeFamilyIdeal_split_var (k := k) ce4Gens (ce4Gens 3) JGens
    (squarefreeFamilyIdeal_eq_singleton_sup ce4Gens (ce4Gens 3) JGens (by decide) (by decide))
    (pvarCe4 3 0 (by decide)) (by decide) (by decide) (by decide)
    hreg_J hpd_J hreg_Jc hpd_Jc
  have hreg_eq5 : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))) = 5 := by
    rw [← hreg_pol, polyReg_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hreg_tot,
      show (ce4Gens 3).card = 3 from by decide]
    rfl
  have hpd_eq2 : TauCeti.polyPd (TauCeti.ofIdealObj (Fin 4) k
      (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))) = 2 := by
    rw [← hpd_pol, polyPd_of_ideal_eq_ex _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)) hpol, hpd_tot]
    rfl
  let M := TauCeti.ofIdealObj (Fin 4) k (MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight)
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k ce4Digraph ce4Weight))
  have hD_ne_bot : MvPolynomial.weightedEdgeIdeal k ce4Digraph ce4Weight ≠ ⊥ :=
    (MvPolynomial.weightedEdgeIdeal_ne_bot_iff (R := k)).mpr
      (Digraph.arcCount_pos_iff.mp (by rw [harc]; omega))
  let _ : Nontrivial M := by
    rw [nontrivial_iff_exists_ne 0]
    by_contra hnot
    push Not at hnot
    apply hD_ne_bot
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (hnot ⟨x, hx⟩)
  have hab := TauCeti.polyPd_add_depth_eq_card M
  have hpd_map : (TauCeti.polyPd M).map (Nat.cast : ℕ → ℕ∞) =
      (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [show TauCeti.polyPd M = ((2 : ℕ) : WithBot ℕ) from hpd_eq2]; rfl
  rw [hpd_map, ← WithBot.coe_add] at hab
  have hab_enat : ((2 : ℕ) : ℕ∞) +
      Ideal.depth (TauCeti.idealOfVars (Fin 4) k) (TauCeti.GradedModuleCat.toModuleCat.obj M) =
      (Fintype.card (Fin 4) : ℕ∞) := by
    exact_mod_cast hab
  have hdepth_eq2 : Ideal.depth (TauCeti.idealOfVars (Fin 4) k)
      (TauCeti.GradedModuleCat.toModuleCat.obj M) = (2 : ℕ∞) := by
    cases hd : Ideal.depth (TauCeti.idealOfVars (Fin 4) k)
        (TauCeti.GradedModuleCat.toModuleCat.obj M) with
    | top =>
        rw [hd, add_top] at hab_enat
        exact absurd hab_enat.symm WithTop.coe_ne_top
    | coe d =>
        rw [hd] at hab_enat
        have hd' : 2 + d = Fintype.card (Fin 4) := by exact_mod_cast hab_enat
        have : d = 2 := by simp at hd'; omega
        rw [this]; rfl
  have hreg_ne : TauCeti.polyReg M ≠
      ((((∑ v : Fin 4, (ce4Weight v : ℤ)) - (ce4Digraph.arcCount : ℤ) + 1 : ℤ)) :
        WithBot ℤ) := by
    rw [hreg_eq5, hwsum, harc]; decide
  have hpd_ne : TauCeti.polyPd M ≠ ((ce4Digraph.arcCount - 1 : ℕ) : WithBot ℕ) := by
    rw [hpd_eq2, harc]; decide
  have hdepth_ne : Ideal.depth (TauCeti.idealOfVars (Fin 4) k)
      (TauCeti.GradedModuleCat.toModuleCat.obj M) ≠ (Nat.card ce4Digraph.WCC : ℕ∞) := by
    rw [hdepth_eq2, hWCC]
    exact by decide
  exact ⟨hor, hunic, hact, hWCC, harc, hwsum, hw_pos, hw_src, hw_deg, hreg_eq5, hreg_ne,
    hpd_eq2, hpd_ne, hdepth_eq2, hdepth_ne⟩

/-- Literal statement of `thm:4` (`main.tex:1092-1098`) and Introduction Theorem 2
(`main.tex:671-677`) is false over every field `k` without the orientation hypotheses of
`IsOrientedUnicyclic`: `ce4Digraph` with `ce4Weight` satisfies all standing and explicit
hypotheses while failing both the regularity and projective-dimension formulas. -/
theorem thm_4_literal_disproof {k : Type} [Field k] :
    ¬ (∀ (V : Type) [Fintype V] (D : Digraph V) [DecidableRel D.toSimpleGraphInclusive.Adj]
        (w : V → ℕ),
      D.IsOriented → D.toSimpleGraphInclusive.IsUnicyclic →
      (∀ v : V, v ∈ D.activeVertices) →
      (∀ v : V, 1 ≤ w v) → (∀ v : V, D.IsSource v → w v = 1) →
      (∀ v : V, D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) →
      TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
        ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
        ((D.arcCount - 1 : ℕ) : WithBot ℕ)) := by
  classical
  intro h
  obtain ⟨hor, hunic, hact, _, _, _, hw_pos, hw_src, hw_deg, _, hreg_ne, _, _, _, _⟩ :=
    thm_4_and_cor_3_literal_counterexample (k := k)
  exact hreg_ne (h (Fin 4) ce4Digraph ce4Weight hor hunic hact hw_pos hw_src hw_deg).1

/-- Literal statement of `cor:3` (`main.tex:1115-1118`) is false over every field `k` without
the orientation hypotheses of `IsOrientedUnicyclic`: `Ideal.depth` fails to equal
`Nat.card D.WCC` on `ce4Digraph` with `ce4Weight`. -/
theorem cor_3_literal_disproof {k : Type} [Field k] :
    ¬ (∀ (V : Type) [Fintype V] (D : Digraph V) [DecidableRel D.toSimpleGraphInclusive.Adj]
        (w : V → ℕ),
      D.IsOriented → D.toSimpleGraphInclusive.IsUnicyclic →
      (∀ v : V, v ∈ D.activeVertices) →
      (∀ v : V, 1 ≤ w v) → (∀ v : V, D.IsSource v → w v = 1) →
      (∀ v : V, D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) →
      Ideal.depth (TauCeti.idealOfVars V k)
        (TauCeti.GradedModuleCat.toModuleCat.obj
          (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
              (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w)))) =
        (Nat.card D.WCC : ℕ∞)) := by
  classical
  intro h
  obtain ⟨hor, hunic, hact, _, _, _, hw_pos, hw_src, hw_deg, _, _, _, _, _, hdepth_ne⟩ :=
    thm_4_and_cor_3_literal_counterexample (k := k)
  exact hdepth_ne (h (Fin 4) ce4Digraph ce4Weight hor hunic hact hw_pos hw_src hw_deg)

end LiteralCounterexamples

/-! ### 3. Counterexamples and Witnesses for Lemma 2.6 (`lem:4`) and Lemma 3.2 (`lem:8`) -/

section Lemma4AndLemma8Witnesses

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma top_eq_squarefree_empty {V k : Type} [Field k] :
    (⊤ : Ideal (MvPolynomial V k)) =
      TauCeti.squarefreeFamilyIdeal (k := k) (fun _ : Fin 1 ↦ (∅ : Finset V)) := by
  have h1 : TauCeti.squarefreeFamilyIdeal (k := k) (fun _ : Fin 1 ↦ (∅ : Finset V)) =
      Ideal.span {(1 : MvPolynomial V k)} := by
    change Ideal.span (Set.range fun _ : Fin 1 ↦
        MvPolynomial.squarefreeMonomial k (∅ : Finset V)) = _
    congr 1
    ext f
    simp [MvPolynomial.squarefreeMonomial_def]
  rw [h1, Ideal.span_singleton_one]

private lemma polyReg_top_eq_zero {V k : Type} [Field k] [Finite V]
    (h : (⊤ : Ideal (MvPolynomial V k)).IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k ⊤ h) = 0 := by
  have heq : (⊤ : Ideal (MvPolynomial V k)) =
      TauCeti.squarefreeFamilyIdeal (k := k) (fun _ : Fin 1 ↦ (∅ : Finset V)) :=
    top_eq_squarefree_empty
  have hsq := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal (fun _ : Fin 1 ↦ (∅ : Finset V)))
  rw [polyReg_of_ideal_eq_ex h hsq heq]
  simpa using (squarefreeFamilyIdeal_one_reg_pd (k := k) (fun _ : Fin 1 ↦ (∅ : Finset V))).1

private lemma polyPd_top_eq_zero {V k : Type} [Field k] [Finite V]
    (h : (⊤ : Ideal (MvPolynomial V k)).IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k ⊤ h) = 0 := by
  have heq : (⊤ : Ideal (MvPolynomial V k)) =
      TauCeti.squarefreeFamilyIdeal (k := k) (fun _ : Fin 1 ↦ (∅ : Finset V)) :=
    top_eq_squarefree_empty
  have hsq := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal (fun _ : Fin 1 ↦ (∅ : Finset V)))
  rw [polyPd_of_ideal_eq_ex h hsq heq]
  exact (squarefreeFamilyIdeal_one_reg_pd (k := k) (fun _ : Fin 1 ↦ (∅ : Finset V))).2

/-- Literal counterexample to Lemma 2.6 (`lem:4`, `main.tex:812-820`) without the properness
hypotheses `I₁ ≠ ⊤, I₂ ≠ ⊤` inherited from Lemmas 2.4–2.5: taking `I₁ = ⊤` and `I₂ = (x₀²)` on
`Fin 1` yields `I₁ + I₂ = ⊤`, failing both `pd` (`0 ≠ 1`) and `reg` (`1 ≠ 2`). -/
theorem lem_4_literal_counterexample {k : Type} [Field k] :
    let I₁ : Ideal (MvPolynomial (Fin 1) k) := ⊤
    let I₂ : Ideal (MvPolynomial (Fin 1) k) :=
      Ideal.span {MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (1 : k)}
    let hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 1) k) := fun _ _ _ ↦
      Submodule.mem_top
    let hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 1) k) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 1) k
        (TauCeti.isMonomialIdeal_span_singleton_monomial _)
    let I_sum := Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
    let h_sum := (TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
      (TauCeti.isHomogeneous_map_rename Sum.inr hI₂)
    I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧
      TauCeti.polyPd (TauCeti.ofIdealObj (Fin 1 ⊕ Fin 1) k I_sum h_sum) ≠
        TauCeti.polyPd (TauCeti.ofIdealObj (Fin 1) k I₁ hI₁) +
          TauCeti.polyPd (TauCeti.ofIdealObj (Fin 1) k I₂ hI₂) + 1 ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 1 ⊕ Fin 1) k I_sum h_sum) + 1 ≠
        TauCeti.polyReg (TauCeti.ofIdealObj (Fin 1) k I₁ hI₁) +
          TauCeti.polyReg (TauCeti.ofIdealObj (Fin 1) k I₂ hI₂) := by
  intro I₁ I₂ hI₁ hI₂ I_sum h_sum
  have hI₁_ne : I₁ ≠ ⊥ := top_ne_bot
  have hI₂_ne : I₂ ≠ ⊥ := fun hbot ↦ by
    have hm : MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (1 : k) ∈ I₂ :=
      Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hm
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hm)
  have hsum_top : I_sum = ⊤ := (Ideal.eq_top_iff_one I_sum).mpr <|
    Ideal.mem_sup_left <| by
      simpa using Ideal.mem_map_of_mem (MvPolynomial.rename Sum.inl).toRingHom
        (Submodule.mem_top : (1 : MvPolynomial (Fin 1) k) ∈ I₁)
  have hreg_sum : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 1 ⊕ Fin 1) k I_sum h_sum) = 0 := by
    have htop : (⊤ : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) k)).IsHomogeneous
        (TauCeti.mvPolynomialGrade (Fin 1 ⊕ Fin 1) k) := fun _ _ _ ↦ Submodule.mem_top
    rw [polyReg_of_ideal_eq_ex h_sum htop hsum_top, polyReg_top_eq_zero]
  have hpd_sum : TauCeti.polyPd (TauCeti.ofIdealObj (Fin 1 ⊕ Fin 1) k I_sum h_sum) = 0 := by
    have htop : (⊤ : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) k)).IsHomogeneous
        (TauCeti.mvPolynomialGrade (Fin 1 ⊕ Fin 1) k) := fun _ _ _ ↦ Submodule.mem_top
    rw [polyPd_of_ideal_eq_ex h_sum htop hsum_top, polyPd_top_eq_zero]
  have hreg₁ : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 1) k I₁ hI₁) = 0 :=
    polyReg_top_eq_zero hI₁
  have hpd₁ : TauCeti.polyPd (TauCeti.ofIdealObj (Fin 1) k I₁ hI₁) = 0 :=
    polyPd_top_eq_zero hI₁
  have hmul : I₂ * I₁ = I₂ := Ideal.mul_top I₂
  have hJI : (I₂ * I₁).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 1) k) := by
    rw [hmul]; exact hI₂
  have h_mul := lem_5_mul_monomial (k := k) (Finsupp.single (0 : Fin 1) 2) hI₁ hI₂ hJI
  have hdeg : (Finsupp.single (0 : Fin 1) 2).degree = 2 := by simp
  have hreg₂ : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 1) k I₂ hI₂) = (2 : WithBot ℤ) := by
    rw [h_mul.1, hdeg]; rfl
  have hpd₂ : TauCeti.polyPd (TauCeti.ofIdealObj (Fin 1) k I₂ hI₂) = 0 := by
    rw [← polyPd_of_ideal_eq_ex hJI hI₂ hmul, h_mul.2.2, hpd₁]
  refine ⟨hI₁_ne, hI₂_ne, ?_, ?_⟩
  · rw [hpd_sum, hpd₁, hpd₂]; decide
  · rw [hreg_sum, hreg₁, hreg₂]; decide

/-- Literal statement of Lemma 2.6 (`lem:4`, `main.tex:812-820`) without `I₁ ≠ ⊤, I₂ ≠ ⊤` is
false over every field `k`. -/
theorem lem_4_literal_disproof {k : Type} [Field k] :
    ¬ (∀ (V₁ V₂ : Type) [Finite V₁] [Finite V₂]
        (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k))
        (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ k)),
      I₁ ≠ ⊥ → I₂ ≠ ⊥ →
      TauCeti.polyPd (TauCeti.ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) =
        TauCeti.polyPd (TauCeti.ofIdealObj V₁ k I₁ hI₁) +
          TauCeti.polyPd (TauCeti.ofIdealObj V₂ k I₂ hI₂) + 1) := by
  intro h
  obtain ⟨hI₁, hI₂, hpd_ne, _⟩ := lem_4_literal_counterexample (k := k)
  exact hpd_ne (h (Fin 1) (Fin 1) _ _ _ _ hI₁ hI₂)

private def starForestArcs : Fin 3 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (3, 4)]

/-- 5-vertex 2-component rooted forest (`0 → 1, 0 → 2` and `3 → 4`), where source `0` has
out-degree `2 ≠ 1` and weight `1`. -/
def starForestDigraph : Digraph (Fin 5) where
  Adj u v := arcsAdjBool starForestArcs u v = true

/-- Weights `(1, 1, 1, 1, 1)` on `starForestDigraph`, satisfying `w(s) = 1` at sources
(including `0` with `d(0) = 2`) and `2 ≤ w(v)` for non-sources with `d(v) ≠ 1`. -/
def starForestWeight : Fin 5 → ℕ := ![1, 1, 1, 1, 1]

/-- Joint non-vacuity witness for `lem_8_weightedRootedForest`: 2-component rooted forest with an
out-star source `0` of degree `2`, satisfying all hypotheses of `lem_8_weightedRootedForest` and
yielding `reg = 3` and `pd = 2`. -/
theorem lem_8_witness_star_forest {k : Type} [Field k] :
    starForestDigraph.IsRootedForest ∧
    (∃ u v : Fin 5, starForestDigraph.Adj u v) ∧
    (∀ v : Fin 5, v ∈ starForestDigraph.activeVertices) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) k
      (MvPolynomial.weightedEdgeIdeal k starForestDigraph starForestWeight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k starForestDigraph starForestWeight))) =
      3 ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 5) k
      (MvPolynomial.weightedEdgeIdeal k starForestDigraph starForestWeight)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k starForestDigraph starForestWeight))) =
      2 := by
  have hor : starForestDigraph.IsOriented := by
    intro u v huv hvu
    simp only [starForestDigraph] at huv hvu
    revert u v huv hvu; decide
  have hacyc : starForestDigraph.toSimpleGraphInclusive.IsAcyclic := by
    intro v c hc
    have hstep : ∀ x y z : Fin 5,
        starForestDigraph.toSimpleGraphInclusive.Adj x y →
        starForestDigraph.toSimpleGraphInclusive.Adj y z →
        x ≠ z → y = 0 ∧ (x = 1 ∨ x = 2) := by
      intro x y z hxy hyz hxz
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        starForestDigraph] at hxy hyz
      revert x y z hxy hyz hxz; decide
    have hlen := hc.three_le_length
    match c, hc, hlen with
    | .cons (v := u) hvu (.cons (v := w) huw (.cons (v := z) hwz _)), hc, _ =>
        have hed := hc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
        have hne_vw : v ≠ w := fun heq ↦ hed.1 (Or.inl (by rw [heq, Sym2.eq_swap]))
        have hne_uz : u ≠ z := fun heq ↦ hed.2.1 (Or.inl (by rw [heq, Sym2.eq_swap]))
        have h0 := hstep v u w hvu huw hne_vw
        have h1 := hstep u w z huw hwz hne_uz
        rcases h1.2 with h12 | h12 <;> simp_all
    | .nil, _, hlen => simp at hlen
    | .cons _ .nil, _, hlen => simp at hlen
    | .cons _ (.cons _ .nil), _, hlen => simp at hlen
  have hin : ∀ v : Fin 5, (starForestDigraph.inNeighborSet v).Subsingleton := by
    intro v x hx y hy
    rw [Digraph.mem_inNeighborSet_iff] at hx hy
    simp only [starForestDigraph] at hx hy
    revert v x y hx hy; decide
  have hF : starForestDigraph.IsRootedForest := ⟨⟨hor, hacyc⟩, hin⟩
  have hne : ∃ u v : Fin 5, starForestDigraph.Adj u v :=
    ⟨0, 1, by simp only [starForestDigraph]; decide⟩
  have hact : ∀ v : Fin 5, v ∈ starForestDigraph.activeVertices := fun v ↦ by
    rw [Digraph.mem_activeVertices_iff]
    fin_cases v
    · exact ⟨1, Or.inl (by simp only [starForestDigraph]; decide)⟩
    · exact ⟨0, Or.inr (by simp only [starForestDigraph]; decide)⟩
    · exact ⟨0, Or.inr (by simp only [starForestDigraph]; decide)⟩
    · exact ⟨4, Or.inl (by simp only [starForestDigraph]; decide)⟩
    · exact ⟨3, Or.inr (by simp only [starForestDigraph]; decide)⟩
  have hw_pos : ∀ v : Fin 5, 1 ≤ starForestWeight v := fun v ↦ by fin_cases v <;> decide
  have hw_src : ∀ v : Fin 5, starForestDigraph.IsSource v → starForestWeight v = 1 :=
    fun v _ ↦ by fin_cases v <;> rfl
  have hw_deg : ∀ v : Fin 5, ¬ starForestDigraph.IsSource v →
      starForestDigraph.outDegree v + starForestDigraph.inDegree v ≠ 1 →
      2 ≤ starForestWeight v := fun v hns hdeg ↦ by
    exfalso; apply hdeg
    fin_cases v
    · exact absurd (fun x hx ↦ by
        simp only [starForestDigraph] at hx; revert x hx; decide) hns
    · have ho : starForestDigraph.outNeighborSet 1 = ∅ := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
          starForestDigraph]; fin_cases y <;> decide
      have hi : starForestDigraph.inNeighborSet 1 = {0} := by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff,
          starForestDigraph]; fin_cases x <;> decide
      change starForestDigraph.outDegree 1 + starForestDigraph.inDegree 1 = 1
      rw [Digraph.outDegree_def, ho, Set.ncard_empty,
        Digraph.inDegree_def, hi, Set.ncard_singleton]
    · have ho : starForestDigraph.outNeighborSet 2 = ∅ := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
          starForestDigraph]; fin_cases y <;> decide
      have hi : starForestDigraph.inNeighborSet 2 = {0} := by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff,
          starForestDigraph]; fin_cases x <;> decide
      change starForestDigraph.outDegree 2 + starForestDigraph.inDegree 2 = 1
      rw [Digraph.outDegree_def, ho, Set.ncard_empty,
        Digraph.inDegree_def, hi, Set.ncard_singleton]
    · exact absurd (fun x hx ↦ by
        simp only [starForestDigraph] at hx; revert x hx; decide) hns
    · have ho : starForestDigraph.outNeighborSet 4 = ∅ := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
          starForestDigraph]; fin_cases y <;> decide
      have hi : starForestDigraph.inNeighborSet 4 = {3} := by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff,
          starForestDigraph]; fin_cases x <;> decide
      change starForestDigraph.outDegree 4 + starForestDigraph.inDegree 4 = 1
      rw [Digraph.outDegree_def, ho, Set.ncard_empty,
        Digraph.inDegree_def, hi, Set.ncard_singleton]
  have ⟨hreg, hpd⟩ := lem_8_weightedRootedForest (k := k) hF hne hact hw_pos hw_src hw_deg
  have harc : starForestDigraph.arcCount = 3 :=
    arcsAdjBool_arcCount starForestArcs (by decide) fun _ _ ↦ Iff.rfl
  have hwsum : ∑ v : Fin 5, (starForestWeight v : ℤ) = 5 := by decide
  rw [harc, hwsum] at hreg
  rw [harc] at hpd
  exact ⟨hF, hne, hact, hreg, hpd⟩

/-- Necessity of `hne` in `lem_8_weightedRootedForest`: the empty digraph `(⊥ : Digraph (Fin 2))`
is a rooted forest, yet `I(⊥) = ⊥` has `polyReg = ⊥` and `polyPd = ⊥`. -/
theorem lem_8_empty_counterexample {k : Type} [Field k] :
    let D : Digraph (Fin 2) := ⊥
    let w : Fin 2 → ℕ := ![1, 1]
    D.IsRootedForest ∧
    (∀ v : Fin 2, 1 ≤ w v) ∧
    (∀ v : Fin 2, D.IsSource v → w v = 1) ∧
    (∀ v : Fin 2, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) ≠
      ((((∑ v : Fin 2, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj (Fin 2) k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) ≠
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  intro D w
  have hbot_I : MvPolynomial.weightedEdgeIdeal k D w = ⊥ := by
    rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial]
    simp [D]
  have hhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) k
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w)
  have hsub : Subsingleton (TauCeti.ofIdealObj (Fin 2) k
      (MvPolynomial.weightedEdgeIdeal k D w) hhom) := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    rw [hbot_I] at hx hy
    exact ((Submodule.mem_bot _).mp hx).trans ((Submodule.mem_bot _).mp hy).symm
  have hreg_bot : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) k
      (MvPolynomial.weightedEdgeIdeal k D w) hhom) = ⊥ :=
    (TauCeti.polyReg_eq_bot_iff _).mpr hsub
  have hpd_bot : TauCeti.polyPd (TauCeti.ofIdealObj (Fin 2) k
      (MvPolynomial.weightedEdgeIdeal k D w) hhom) = ⊥ :=
    (TauCeti.polyPd_eq_bot_iff _).mpr hsub
  refine ⟨Digraph.isRootedForest_bot, fun v ↦ by fin_cases v <;> decide,
    fun v _ ↦ by fin_cases v <;> rfl, fun v hns _ ↦ absurd (fun _ h ↦ h) hns, ?_, ?_⟩
  · rw [hreg_bot]; exact WithBot.bot_ne_coe
  · rw [hpd_bot]; exact WithBot.bot_ne_coe

/-- Necessity of `hact` in `lem_8_weightedRootedForest`: adding an isolated vertex `2` to `0 → 1`
preserves `IsRootedForest` and `∃ u v, D.Adj u v`, yet `reg(I(D)) = 2 ≠ 3 = ∑ w - |E| + 1`. -/
theorem lem_8_isolated_counterexample {k : Type} [Field k] :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let w : Fin 3 → ℕ := ![1, 1, 1]
    D.IsRootedForest ∧ (∃ u v : Fin 3, D.Adj u v) ∧
    (∀ v : Fin 3, 1 ≤ w v) ∧
    (∀ v : Fin 3, D.IsSource v → w v = 1) ∧
    (∀ v : Fin 3, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) ≠
      ((((∑ v : Fin 3, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) := by
  intro D w
  have hor : D.IsOriented := fun u v ⟨_, hv⟩ ⟨hu', _⟩ ↦
    absurd (hv.symm.trans hu') (by decide)
  have hacyc : D.toSimpleGraphInclusive.IsAcyclic := by
    apply isAcyclic_of_card_le_two
    have hs : D.toSimpleGraphInclusive.edgeSet = {s((0 : Fin 3), (1 : Fin 3))} := by
      ext e
      induction e using Sym2.ind with
      | h a b =>
          simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Sym2.eq_iff, D]
          fin_cases a <;> fin_cases b <;> decide
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]
    omega
  have hin : ∀ v : Fin 3, (D.inNeighborSet v).Subsingleton := fun v x hx y hy ↦ by
    rw [Digraph.mem_inNeighborSet_iff] at hx hy
    exact hx.1.trans hy.1.symm
  have hF : D.IsRootedForest := ⟨⟨hor, hacyc⟩, hin⟩
  have hne : ∃ u v : Fin 3, D.Adj u v := ⟨0, 1, rfl, rfl⟩
  have harc : D.arcCount = 1 := by
    rw [Digraph.arcCount_eq_card_filter]
    have hfilt : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ D.Adj p.1 p.2) =
        {(0, 1)} := by
      ext p; rcases p with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff,
        D]
    rw [hfilt, Finset.card_singleton]
  let γ : Fin 3 →₀ ℕ := finsetExp ({0, 1} : Finset (Fin 3))
  have hγ : MvPolynomial.weightedEdgeExponent w 0 1 = γ := by
    ext a
    simp only [MvPolynomial.weightedEdgeExponent, w, γ, finsetExp_apply, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> decide
  have hI_eq : MvPolynomial.weightedEdgeIdeal k D w =
      Ideal.span {MvPolynomial.monomial γ (1 : k)} := by
    rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨u, v, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
      rw [hγ]
    · rintro rfl
      exact ⟨_, ⟨0, 1, ⟨rfl, rfl⟩, rfl⟩, by rw [hγ]⟩
  have hhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) k
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w)
  have hJhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) k
    (TauCeti.isMonomialIdeal_span_singleton_monomial (k := k) γ)
  have htop : (⊤ : Ideal (MvPolynomial (Fin 3) k)).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin 3) k) := fun _ _ _ ↦ Submodule.mem_top
  have hmul : Ideal.span {MvPolynomial.monomial γ (1 : k)} * ⊤ =
      Ideal.span {MvPolynomial.monomial γ (1 : k)} := Ideal.mul_top _
  have hJI : (Ideal.span {MvPolynomial.monomial γ (1 : k)} * ⊤).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin 3) k) := by rw [hmul]; exact hJhom
  have h5 := (lem_5_mul_monomial (k := k) γ htop hJhom hJI).1
  have hdeg : γ.degree = 2 := by simp [γ]
  have hreg : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) k
      (MvPolynomial.weightedEdgeIdeal k D w) hhom) = (2 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex hhom hJhom hI_eq, h5, hdeg]; rfl
  refine ⟨hF, hne, fun v ↦ by fin_cases v <;> decide, fun v _ ↦ by fin_cases v <;> rfl,
    fun v hns hdeg ↦ ?_, ?_⟩
  · exfalso
    fin_cases v
    · exact hns (fun _ ⟨_, hx⟩ ↦ absurd hx (by decide))
    · apply hdeg
      have ho : D.outNeighborSet 1 = ∅ := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false, D]
        exact fun ⟨h, _⟩ ↦ absurd h (by decide)
      have hi : D.inNeighborSet 1 = {0} := by
        ext x; simp [Digraph.mem_inNeighborSet_iff, D]
      change D.outDegree 1 + D.inDegree 1 = 1
      rw [Digraph.outDegree_def, ho, Set.ncard_empty,
        Digraph.inDegree_def, hi, Set.ncard_singleton]
    · exact hns (fun _ ⟨_, hx⟩ ↦ absurd hx (by decide))
  · rw [hreg, harc]
    have hwsum : ∑ v : Fin 3, (w v : ℤ) = 3 := by decide
    rw [hwsum]; decide

/-- Necessity of `hw_src` (`w s = 1` at sources) in `lem_8_weightedRootedForest`: on `0 → 1` with
`w = ![2, 1]`, `reg(I(D)) = 2 ≠ 3 = ∑ w - |E| + 1`. -/
theorem lem_8_source_weight_counterexample {k : Type} [Field k] :
    let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let w : Fin 2 → ℕ := ![2, 1]
    D.IsRootedForest ∧ (∃ u v : Fin 2, D.Adj u v) ∧
    (∀ v : Fin 2, v ∈ D.activeVertices) ∧
    (∀ v : Fin 2, 1 ≤ w v) ∧
    (∀ v : Fin 2, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) ∧
    TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) ≠
      ((((∑ v : Fin 2, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) := by
  intro D w
  have hor : D.IsOriented := fun u v ⟨_, hv⟩ ⟨hu', _⟩ ↦
    absurd (hv.symm.trans hu') (by decide)
  have hacyc : D.toSimpleGraphInclusive.IsAcyclic := by
    apply isAcyclic_of_card_le_two
    have hs : D.toSimpleGraphInclusive.edgeSet = {s((0 : Fin 2), (1 : Fin 2))} := by
      ext e
      induction e using Sym2.ind with
      | h a b =>
          simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj, Set.mem_singleton_iff, Sym2.eq_iff, D]
          fin_cases a <;> fin_cases b <;> decide
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]
    omega
  have hin : ∀ v : Fin 2, (D.inNeighborSet v).Subsingleton := fun v x hx y hy ↦ by
    rw [Digraph.mem_inNeighborSet_iff] at hx hy
    exact hx.1.trans hy.1.symm
  have hF : D.IsRootedForest := ⟨⟨hor, hacyc⟩, hin⟩
  have hne : ∃ u v : Fin 2, D.Adj u v := ⟨0, 1, rfl, rfl⟩
  have hact : ∀ v : Fin 2, v ∈ D.activeVertices := fun v ↦ by
    rw [Digraph.mem_activeVertices_iff]
    fin_cases v
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  have harc : D.arcCount = 1 := by
    rw [Digraph.arcCount_eq_card_filter]
    have hfilt : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ D.Adj p.1 p.2) =
        {(0, 1)} := by
      ext p; rcases p with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff,
        D]
    rw [hfilt, Finset.card_singleton]
  let γ : Fin 2 →₀ ℕ := finsetExp ({0, 1} : Finset (Fin 2))
  have hγ : MvPolynomial.weightedEdgeExponent w 0 1 = γ := by
    ext a
    simp only [MvPolynomial.weightedEdgeExponent, w, γ, finsetExp_apply, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> decide
  have hI_eq : MvPolynomial.weightedEdgeIdeal k D w =
      Ideal.span {MvPolynomial.monomial γ (1 : k)} := by
    rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨u, v, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
      rw [hγ]
    · rintro rfl
      exact ⟨_, ⟨0, 1, ⟨rfl, rfl⟩, rfl⟩, by rw [hγ]⟩
  have hhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) k
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w)
  have hJhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) k
    (TauCeti.isMonomialIdeal_span_singleton_monomial (k := k) γ)
  have htop : (⊤ : Ideal (MvPolynomial (Fin 2) k)).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin 2) k) := fun _ _ _ ↦ Submodule.mem_top
  have hmul : Ideal.span {MvPolynomial.monomial γ (1 : k)} * ⊤ =
      Ideal.span {MvPolynomial.monomial γ (1 : k)} := Ideal.mul_top _
  have hJI : (Ideal.span {MvPolynomial.monomial γ (1 : k)} * ⊤).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin 2) k) := by rw [hmul]; exact hJhom
  have h5 := (lem_5_mul_monomial (k := k) γ htop hJhom hJI).1
  have hdeg : γ.degree = 2 := by simp [γ]
  have hreg : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 2) k
      (MvPolynomial.weightedEdgeIdeal k D w) hhom) = (2 : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex hhom hJhom hI_eq, h5, hdeg]; rfl
  refine ⟨hF, hne, hact, fun v ↦ by fin_cases v <;> decide, fun v hns hdeg' ↦ ?_, ?_⟩
  · exfalso
    fin_cases v
    · exact hns (fun _ ⟨_, hx⟩ ↦ absurd hx (by decide))
    · apply hdeg'
      have ho : D.outNeighborSet 1 = ∅ := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false, D]
        exact fun ⟨h, _⟩ ↦ absurd h (by decide)
      have hi : D.inNeighborSet 1 = {0} := by
        ext x; simp [Digraph.mem_inNeighborSet_iff, D]
      change D.outDegree 1 + D.inDegree 1 = 1
      rw [Digraph.outDegree_def, ho, Set.ncard_empty,
        Digraph.inDegree_def, hi, Set.ncard_singleton]
  · rw [hreg, harc]
    have hwsum : ∑ v : Fin 2, (w v : ℤ) = 3 := by decide
    rw [hwsum]; decide

/-- Necessity of the source exemption `¬ D.IsSource v` in `hw_deg` of `lem_8_weightedRootedForest`:
on the 3-vertex out-star `0 → 1, 0 → 2`, source `0` has `d(0) = 2 ≠ 1`, so `hw_src` (`w 0 = 1`)
cannot coexist with `d(v) ≠ 1 → 2 ≤ w v` at sources. -/
theorem lem_8_source_exemption_vacuity :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩
    ∀ w : Fin 3 → ℕ, (∀ v, D.IsSource v → w v = 1) →
      ¬ (∀ v, D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) := by
  intro D w hw_src hw_deg
  have hsrc0 : D.IsSource 0 := fun _ ⟨_, h0⟩ ↦ by
    rcases h0 with h | h <;> exact absurd h (by decide)
  have ho : D.outNeighborSet 0 = {1, 2} := by
    ext y; simp [Digraph.mem_outNeighborSet_iff, D]
  have hi : D.inNeighborSet 0 = ∅ := by
    ext x; simp [Digraph.mem_inNeighborSet_iff, D]
  have hdeg0 : D.outDegree 0 + D.inDegree 0 = 2 := by
    rw [Digraph.outDegree_def, ho, Digraph.inDegree_def, hi, Set.ncard_empty,
      Set.ncard_pair (by decide)]
  have h1 := hw_src 0 hsrc0
  have h2 := hw_deg 0 (by omega)
  omega

end Lemma4AndLemma8Witnesses

end Papers.arxiv_2309_10317
