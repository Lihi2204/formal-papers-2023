module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Sierra, Daphne Der-Fen Liu, Jessica
   Toy, "Antimagic Labelings of Forests", arXiv:2307.16836, https://arxiv.org/abs/2307.16836.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16836.CaseAnalysis

/-!
# Main Theorem: Antimagic Labelings of Forests (`arXiv:2307.16836`)

This module proves the main theorem (`\label{thm:newresult}`) of Johnny Sierra, Daphne Der-Fen Liu,
and Jessica Toy, *Antimagic Labelings of Forests* (`arXiv:2307.16836`), together with the
isolated-vertex sharpness bound and concrete forest witnesses from Figures 8–11:

- `forest_isAntimagic_of_no_isolated_no_k2`: every finite forest `F` with no isolated vertices, no
  `K_2` component trees, and at most one vertex of degree `2` is antimagic, proved by combining
  the `s = 0` empty case, the `s = 1` tree case (`tree_isAntimagic_of_ncard_degree_two_le_one`),
  and the five `s ≥ 2` sub-cases (`subcase_1_1_odd_no_deg2`, `subcase_1_2_odd_one_deg2`,
  `subcase_2_1_even_no_deg2`, `subcase_2_2_1_even_deg2_two_comp`, and
  `subcase_2_2_2_even_deg2_three_plus_comp`).
- `theorem_newresult`: generalization allowing at most one isolated vertex (`K_1` component),
  showing that every finite forest `F` with at most one isolated vertex, no `K_2` component trees,
  and at most one vertex of degree `2` is antimagic.
- `not_isAntimagic_of_two_isolated`: a finite graph with two or more isolated vertices is never
  antimagic.
- **Concrete forest witnesses (Figures 8 and 10)**: `fig8Forest_isAntimagic` (`odd_nodeg2.tex`,
  Sub-case 1.1, `m = 11`) and `fig10Forest_isAntimagic` (`case_2-2-1-v2.tex`, Sub-case 2.2.1,
  `m = 12`).

## Main declarations

- `Papers.arxiv_2307_16836.forest_isAntimagic_of_no_isolated_no_k2`
- `Papers.arxiv_2307_16836.theorem_newresult`
- `Papers.arxiv_2307_16836.not_isAntimagic_of_two_isolated`
- `Papers.arxiv_2307_16836.fig8Forest_isAntimagic`
- `Papers.arxiv_2307_16836.fig10Forest_isAntimagic`

## Source correspondence

Corresponds to `main.tex` (`\label{thm:newresult}`, Section 1 line
230 and Section 3 lines 435–536) and included figures `odd_nodeg2.tex` (`\label{fig:case1.1}`) and
`case_2-2-1-v2.tex` (`\label{fig:case2.2}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_16836

open SimpleGraph

/-! ### 1. Main Theorem (`\label{thm:newresult}`) -/

section MainTheorem

variable {V : Type*} [Finite V] {F : SimpleGraph V}

private lemma isAntimagic_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : IsAntimagic G := by
  have hedge : G.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e _ ↦
    Sym2.ind (fun u _ ↦ isEmptyElim u) e
  have h0 : G.edgeSet.ncard = 0 := by rw [hedge, Set.ncard_empty]
  let f : G.EdgeLabeling ℕ := fun _ ↦ 0
  refine SimpleGraph.isAntimagic_iff.mpr ⟨f, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
  · rw [SimpleGraph.isBijectiveEdgeLabeling_iff, h0]
    exact ⟨fun e _ ↦ Sym2.ind (fun u _ ↦ isEmptyElim u) e.1,
      fun e _ ↦ Sym2.ind (fun u _ ↦ isEmptyElim u) e.1,
      fun k hk ↦ by simp at hk⟩
  · intro u; exact isEmptyElim u

private lemma isAntimagic_of_card_connectedComponent_eq_one (hF : F.IsAcyclic)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hdeg2 : {v : V | (F.neighborSet v).ncard = 2}.ncard ≤ 1)
    (hs1 : Nat.card F.ConnectedComponent = 1) :
    IsAntimagic F := by
  have hss : Subsingleton F.ConnectedComponent := Finite.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨c⟩ := Finite.card_pos_iff.mp (by omega : 0 < Nat.card F.ConnectedComponent)
  have hall_supp : ∀ v : V, v ∈ c.supp := fun v ↦
    (ConnectedComponent.mem_supp_iff c v).mpr (Subsingleton.elim _ _)
  have hconn : F.Connected :=
    { preconnected := fun u v ↦
        ConnectedComponent.exact (Subsingleton.elim (F.connectedComponentMk u) _)
      nonempty := ⟨c.nonempty_supp.some⟩ }
  have hT : F.IsTree := ⟨hconn, hF⟩
  let iso : F ≃g c.toSimpleGraph :=
    { toFun := fun v ↦ ⟨v, hall_supp v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hFK2 : ¬ Nonempty (F ≃g completeGraph (Fin 2)) := fun ⟨φ⟩ ↦
    hK2 c ⟨iso.symm.trans φ⟩
  exact tree_isAntimagic_of_ncard_degree_two_le_one hT hFK2 hdeg2

/-- **Main Theorem (`\label{thm:newresult}`, zero-isolated-vertex form)**: every finite forest `F`
with no isolated vertices, no `K_2` component trees, and at most one vertex of degree `2` is
antimagic. -/
theorem forest_isAntimagic_of_no_isolated_no_k2 (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hdeg2 : {v : V | (F.neighborSet v).ncard = 2}.ncard ≤ 1) :
    IsAntimagic F := by
  let s := Nat.card F.ConnectedComponent
  by_cases hs0 : s = 0
  · have hempty_c : IsEmpty F.ConnectedComponent := Finite.card_eq_zero_iff.mp hs0
    have hempty_v : IsEmpty V := ⟨fun v ↦ isEmptyElim (F.connectedComponentMk v)⟩
    exact isAntimagic_of_isEmpty F
  · by_cases hs1 : s = 1
    · exact isAntimagic_of_card_connectedComponent_eq_one hF hK2 hdeg2 hs1
    · have hs2 : 2 ≤ Nat.card F.ConnectedComponent := by dsimp only [s] at hs0 hs1; omega
      by_cases hex2 : ∃ u : V, (F.neighborSet u).ncard = 2
      · obtain ⟨u, hu2⟩ := hex2
        have hne2 : ∀ v : V, v ≠ u → (F.neighborSet v).ncard ≠ 2 := fun v hvu hv2 ↦ by
          have hsub : ({v, u} : Set V) ⊆ {w : V | (F.neighborSet w).ncard = 2} := by
            rintro w (rfl | rfl) <;> assumption
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hvu] at hle
          omega
        rcases Nat.even_or_odd F.edgeSet.ncard with heven | hodd
        · by_cases hs_eq2 : Nat.card F.ConnectedComponent = 2
          · exact subcase_2_2_1_even_deg2_two_comp hF hiso hK2 hs_eq2 heven hu2 hne2
          · exact subcase_2_2_2_even_deg2_three_plus_comp hF hiso hK2 (by omega) heven hu2 hne2
        · exact subcase_1_2_odd_one_deg2 hF hiso hK2 hs2 hodd hu2 hne2
      · push Not at hex2
        rcases Nat.even_or_odd F.edgeSet.ncard with heven | hodd
        · exact subcase_2_1_even_no_deg2 hF hiso hK2 hs2 heven hex2
        · exact subcase_1_1_odd_no_deg2 hF hiso hK2 hs2 hodd hex2

/-- **Main Theorem (`\label{thm:newresult}`)**: every finite forest `F` with at most one isolated
vertex, no `K_2` component trees, and at most one vertex of degree `2` is antimagic. -/
theorem theorem_newresult (hF : F.IsAcyclic)
    (hiso : {v : V | (F.neighborSet v).ncard = 0}.ncard ≤ 1)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hdeg2 : {v : V | (F.neighborSet v).ncard = 2}.ncard ≤ 1) :
    IsAntimagic F := by
  by_cases hex0 : ∃ v₀ : V, (F.neighborSet v₀).ncard = 0
  · obtain ⟨v₀, hv₀⟩ := hex0
    have hne0 : ∀ v : V, v ≠ v₀ → (F.neighborSet v).ncard ≠ 0 := fun v hvv₀ hv0 ↦ by
      have hsub : ({v, v₀} : Set V) ⊆ {w : V | (F.neighborSet w).ncard = 0} := by
        rintro w (rfl | rfl) <;> assumption
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hvv₀] at hle
      omega
    have hv₀_not_adj : ∀ w : V, ¬ F.Adj v₀ w :=
      ncard_neighborSet_eq_zero_iff.mp hv₀
    let S : Set V := {v : V | v ≠ v₀}
    let F' : SimpleGraph S := F.induce S
    have hF' : F'.IsAcyclic := hF.induce S
    have hdeg_induce : ∀ x : S, (F'.neighborSet x).ncard = (F.neighborSet x.1).ncard := by
      intro x
      let emb : F'.neighborSet x → F.neighborSet x.1 := fun w ↦ ⟨w.1.1, w.2⟩
      have hbij : Function.Bijective emb := by
        refine ⟨fun w₁ w₂ h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : F.neighborSet x.1 → V) h)), fun w ↦ ?_⟩
        have hwS : w.1 ∈ S := fun h0 ↦ hv₀_not_adj x.1 (h0 ▸ w.2.symm)
        exact ⟨⟨⟨w.1, hwS⟩, w.2⟩, Subtype.ext rfl⟩
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofBijective emb hbij)
    have hiso' : ∀ x : S, (F'.neighborSet x).ncard ≠ 0 := fun x ↦ by
      rw [hdeg_induce]; exact hne0 x.1 x.2
    have hK2' : ∀ c : F'.ConnectedComponent,
        ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)) := by
      intro c ⟨φ⟩
      obtain ⟨x₀⟩ := c.nonempty_supp.to_subtype
      let cF := F.connectedComponentMk x₀.1.1
      have hsub_supp : ∀ x : c.supp, x.1.1 ∈ cF.supp := fun x ↦ by
        rw [ConnectedComponent.mem_supp_iff]
        have hr : F'.Reachable x₀.1 x.1 := ConnectedComponent.exact
          (((ConnectedComponent.mem_supp_iff c x₀.1).mp x₀.2).trans
            ((ConnectedComponent.mem_supp_iff c x.1).mp x.2).symm)
        exact ConnectedComponent.sound (hr.symm.map (Embedding.induce S).toHom)
      let toComp : c.toSimpleGraph →g cF.toSimpleGraph :=
        { toFun := fun x ↦ ⟨x.1.1, hsub_supp x⟩
          map_rel' := fun hadj ↦ hadj }
      have hinj_comp : Function.Injective toComp := fun x y h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : cF.supp → V) h))
      have hsurj_comp : Function.Surjective toComp := by
        rintro ⟨v, hv⟩
        obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff cF v).mp hv).symm
        suffices ∀ {a b : V} (q : F.Walk a b), a ∈ S → b ∈ S ∧
            (∀ ha : a ∈ S, ∀ hb : b ∈ S, F'.Reachable ⟨a, ha⟩ ⟨b, hb⟩) by
          obtain ⟨hvS, hreach'⟩ := this p x₀.1.2
          have hmem_c : (⟨v, hvS⟩ : S) ∈ c.supp := by
            rw [ConnectedComponent.mem_supp_iff]
            exact (ConnectedComponent.sound (hreach' x₀.1.2 hvS)).symm.trans
              ((ConnectedComponent.mem_supp_iff c x₀.1).mp x₀.2)
          exact ⟨⟨⟨v, hvS⟩, hmem_c⟩, Subtype.ext rfl⟩
        intro a b q ha
        induction q with
        | nil => exact ⟨ha, fun _ _ ↦ Reachable.refl _⟩
        | @cons u w z huw _ ih =>
          have hwS : w ∈ S := fun h0 ↦ hv₀_not_adj u (h0 ▸ huw.symm)
          obtain ⟨hzS, hrest⟩ := ih hwS
          exact ⟨hzS, fun ha' hz' ↦
            (Adj.reachable (show F'.Adj ⟨u, ha'⟩ ⟨w, hwS⟩ from huw)).trans (hrest hwS hz')⟩
      let isoComp : c.toSimpleGraph ≃g cF.toSimpleGraph :=
        { toEquiv := Equiv.ofBijective toComp ⟨hinj_comp, hsurj_comp⟩
          map_rel_iff' := Iff.rfl }
      exact hK2 cF ⟨isoComp.symm.trans φ⟩
    have hdeg2' : {x : S | (F'.neighborSet x).ncard = 2}.ncard ≤ 1 := by
      let f_inj : {x : S | (F'.neighborSet x).ncard = 2} →
          {v : V | (F.neighborSet v).ncard = 2} :=
        fun x ↦ ⟨x.1.1, by have := x.2; rw [Set.mem_ofPred_eq, hdeg_induce] at this; exact this⟩
      have hinj : Function.Injective f_inj := fun x y h ↦
        Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {v : V | (F.neighborSet v).ncard = 2} → V) h))
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_le_card_of_injective f_inj hinj).trans
        ((Nat.card_coe_set_eq _).le.trans hdeg2)
    obtain ⟨f', hf'⟩ := SimpleGraph.isAntimagic_iff.mp
      (forest_isAntimagic_of_no_isolated_no_k2 hF' hiso' hK2' hdeg2')
    have hf'_spec := SimpleGraph.isAntimagicLabeling_iff.mp hf'
    let mapEdge : F.edgeSet → F'.edgeSet := fun e ↦
      ⟨e.1.pmap (fun v hv ↦ ⟨v, fun h0 ↦ by
        rcases e with ⟨q, hq⟩
        induction q using Sym2.ind with
        | _ a b =>
          have hadj : F.Adj a b := F.mem_edgeSet.mp hq
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hv₀_not_adj b (h0 ▸ hadj)
          · exact hv₀_not_adj a (h0 ▸ hadj.symm)⟩) (fun _ hv ↦ hv), by
        rcases e with ⟨q, hq⟩
        induction q using Sym2.ind with
        | _ a b => exact hq⟩
    have hmap_bij : Function.Bijective mapEdge := by
      refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · apply Subtype.ext
        rcases e₁ with ⟨q₁, _⟩; rcases e₂ with ⟨q₂, _⟩
        induction q₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction q₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hs : s((⟨a₁, _⟩ : S), (⟨b₁, _⟩ : S)) = s((⟨a₂, _⟩ : S), (⟨b₂, _⟩ : S)) :=
              congrArg Subtype.val h
            dsimp only
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Subtype.mk.inj h1, Subtype.mk.inj h2]
            · rw [Subtype.mk.inj h1, Subtype.mk.inj h2, Sym2.eq_swap]
      · induction q using Sym2.ind with
        | _ a b =>
          refine ⟨⟨s(a.1, b.1), hq⟩, Subtype.ext rfl⟩
    let edgeEqv : F.edgeSet ≃ F'.edgeSet := Equiv.ofBijective mapEdge hmap_bij
    have hcard_e : F.edgeSet.ncard = F'.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr edgeEqv
    let f : F.EdgeLabeling ℕ := fun e ↦ f' (edgeEqv e)
    have hf_bij : F.IsBijectiveEdgeLabeling f := by
      rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hcard_e]
      exact (SimpleGraph.isBijectiveEdgeLabeling_iff.mp hf'_spec.1).comp
        edgeEqv.bijective.bijOn_univ
    have hw_v₀ : F.inducedWeight f v₀ = 0 :=
      inducedWeight_eq_zero_of_forall_not_adj f hv₀_not_adj
    have hw_S : ∀ x : S, F.inducedWeight f x.1 = F'.inducedWeight f' x := by
      intro x
      rw [inducedWeight_def, inducedWeight_def]
      refine Finset.sum_bij (fun e _ ↦ edgeEqv e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ edgeEqv.injective h) (fun e' he' ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
        refine ⟨(edgeEqv e).2, ?_⟩
        rcases e with ⟨q, hq⟩
        induction q using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp he.2 with rfl | rfl
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he'
        refine ⟨edgeEqv.symm e', ?_, edgeEqv.apply_symm_apply e'⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨(edgeEqv.symm e').2, ?_⟩
        have hmap := edgeEqv.apply_symm_apply e'
        rcases e' with ⟨q', hq'⟩
        induction q' using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp he'.2 with rfl | rfl
          · have hm : s(x.1, b.1) = (edgeEqv.symm ⟨s(x, b), hq'⟩).1 := by
              rcases he0 : edgeEqv.symm ⟨s(x, b), hq'⟩ with ⟨q0, hq0⟩
              rw [he0] at hmap
              induction q0 using Sym2.ind with
              | _ u v =>
                have hval : mapEdge ⟨s(u, v), hq0⟩ = ⟨s(x, b), hq'⟩ := hmap
                have hval' : s((⟨u, _⟩ : S), (⟨v, _⟩ : S)) = s(x, b) := congrArg Subtype.val hval
                dsimp only
                rcases Sym2.eq_iff.mp hval' with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · rw [Subtype.mk.inj hu, Subtype.mk.inj hv]
                · rw [Subtype.mk.inj hu, Subtype.mk.inj hv, Sym2.eq_swap]
            rw [← hm]
            exact Sym2.mem_mk_left _ _
          · have hm : s(a.1, x.1) = (edgeEqv.symm ⟨s(a, x), hq'⟩).1 := by
              rcases he0 : edgeEqv.symm ⟨s(a, x), hq'⟩ with ⟨q0, hq0⟩
              rw [he0] at hmap
              induction q0 using Sym2.ind with
              | _ u v =>
                have hval : mapEdge ⟨s(u, v), hq0⟩ = ⟨s(a, x), hq'⟩ := hmap
                have hval' : s((⟨u, _⟩ : S), (⟨v, _⟩ : S)) = s(a, x) := congrArg Subtype.val hval
                dsimp only
                rcases Sym2.eq_iff.mp hval' with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · rw [Subtype.mk.inj hu, Subtype.mk.inj hv]
                · rw [Subtype.mk.inj hu, Subtype.mk.inj hv, Sym2.eq_swap]
            rw [← hm]
            exact Sym2.mem_mk_right _ _
    have hw_S_pos : ∀ x : S, 1 ≤ F'.inducedWeight f' x := by
      intro x
      have hx1 : 1 ≤ (F'.neighborSet x).ncard := by have := hiso' x; omega
      obtain ⟨y, hy⟩ :=
        (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (F'.neighborSet x).ncard)
      have he_mem : (⟨s(x, y), F'.mem_edgeSet.mpr hy⟩ : F'.edgeSet) ∈
          (Set.toFinite {e : F'.edgeSet | e.1 ∈ F'.incidenceSet x}).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨F'.mem_edgeSet.mpr hy, Sym2.mem_mk_left x y⟩
      rw [inducedWeight_def]
      exact le_trans (hf'_spec.1.one_le _)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he_mem)
    refine SimpleGraph.isAntimagic_iff.mpr ⟨f, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hf_bij, ?_⟩⟩
    intro u v huv
    by_cases hu0 : u = v₀ <;> by_cases hv0 : v = v₀
    · exact hu0.trans hv0.symm
    · subst hu0
      rw [hw_v₀, hw_S ⟨v, hv0⟩] at huv
      have := hw_S_pos ⟨v, hv0⟩
      omega
    · subst hv0
      rw [hw_S ⟨u, hu0⟩, hw_v₀] at huv
      have := hw_S_pos ⟨u, hu0⟩
      omega
    · rw [hw_S ⟨u, hu0⟩, hw_S ⟨v, hv0⟩] at huv
      exact congrArg Subtype.val (hf'_spec.2 huv)
  · push Not at hex0
    exact forest_isAntimagic_of_no_isolated_no_k2 hF hex0 hK2 hdeg2

/-- **Isolated-Vertex Sharpness**: a finite graph `G` with two distinct isolated vertices is
never antimagic. -/
theorem not_isAntimagic_of_two_isolated (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hu : (G.neighborSet u).ncard = 0) (hv : (G.neighborSet v).ncard = 0) :
    ¬ IsAntimagic G := by
  rintro ⟨f, hf⟩
  have hspec := SimpleGraph.isAntimagicLabeling_iff.mp hf
  have hwu : G.inducedWeight f u = 0 :=
    inducedWeight_eq_zero_of_forall_not_adj f (ncard_neighborSet_eq_zero_iff.mp hu)
  have hwv : G.inducedWeight f v = 0 :=
    inducedWeight_eq_zero_of_forall_not_adj f (ncard_neighborSet_eq_zero_iff.mp hv)
  exact huv (hspec.2 (hwu.trans hwv.symm))

end MainTheorem

/-! ### 2. Concrete Forest Examples from Figures 8–11 -/

section FigureWitnesses

/-- Parent-or-root map for Figure 8 (`odd_nodeg2.tex`, `\label{fig:case1.1}`): a `2`-component
forest on `13` vertices (`0..5` in `T_1`, `6..12` in `T_2`) with `m = 11` edges and no degree-`2`
vertices. -/
def fig8Parent : Fin 13 → Fin 13
  | 0 => 0
  | 1 => 0
  | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1
  | 6 => 6
  | 7 => 6
  | 8 => 7 | 9 => 7 | 10 => 7
  | 11 => 8 | 12 => 8
  | _ => 0

/-- Edge weights on non-root vertices of Figure 8 (`odd_nodeg2.tex`, `\label{fig:case1.1}`). -/
def fig8EdgeWeight : Fin 13 → ℕ
  | 0 => 0 | 1 => 5 | 2 => 3 | 3 => 8 | 4 => 4 | 5 => 7
  | 6 => 0 | 7 => 6 | 8 => 10 | 9 => 1 | 10 => 11 | 11 => 2 | 12 => 9
  | _ => 0

/-- The forest `F` of Figure 8 (`odd_nodeg2.tex`, `\label{fig:case1.1}`). -/
def fig8Forest : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ (fig8Parent u = v ∨ fig8Parent v = u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Symmetric edge-label function for Figure 8 (`odd_nodeg2.tex`). -/
def fig8LabelFn : Sym2 (Fin 13) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if fig8Parent u = v then fig8EdgeWeight u
    else if fig8Parent v = u then fig8EdgeWeight v
    else 0,
    fun u v ↦ by revert u v; decide⟩

/-- The antimagic edge labeling of `fig8Forest` from Figure 8 (`odd_nodeg2.tex`,
`\label{fig:case1.1}`). -/
def fig8Labeling : fig8Forest.EdgeLabeling ℕ :=
  fun e ↦ fig8LabelFn e.1

/-- `fig8Forest` is antimagic, witnessed directly by `fig8Labeling` (`\label{fig:case1.1}`). -/
theorem fig8Forest_isAntimagic : IsAntimagic fig8Forest := by
  have hedge_child : ∀ e : fig8Forest.edgeSet,
      ∃ x : Fin 13, x ≠ 0 ∧ x ≠ 6 ∧ e.1 = s(x, fig8Parent x) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : fig8Forest.Adj u v := fig8Forest.mem_edgeSet.mp he
      rcases hadj with ⟨hne, h1 | h2⟩
      · have hu0 : u ≠ 0 := fun h0 ↦ hne (by subst h0; exact h1)
        have hu6 : u ≠ 6 := fun h6 ↦ hne (by subst h6; exact h1)
        exact ⟨u, hu0, hu6, by change s(u, v) = s(u, fig8Parent u); rw [h1]⟩
      · have hv0 : v ≠ 0 := fun h0 ↦ hne (by subst h0; exact h2.symm)
        have hv6 : v ≠ 6 := fun h6 ↦ hne (by subst h6; exact h2.symm)
        exact ⟨v, hv0, hv6, by change s(u, v) = s(v, fig8Parent v); rw [← h2, Sym2.eq_swap]⟩
  have hval_child : ∀ x : Fin 13, x ≠ 0 → x ≠ 6 →
      fig8LabelFn s(x, fig8Parent x) = fig8EdgeWeight x := by
    intro _ _ _
    simp [fig8LabelFn]
  have hinj_pair : ∀ x₁ x₂ : Fin 13, x₁ ≠ 0 → x₁ ≠ 6 → x₂ ≠ 0 → x₂ ≠ 6 →
      s(x₁, fig8Parent x₁) = s(x₂, fig8Parent x₂) → x₁ = x₂ := by decide
  have hinj_wt : ∀ x₁ x₂ : Fin 13, x₁ ≠ 0 → x₁ ≠ 6 → x₂ ≠ 0 → x₂ ≠ 6 →
      fig8EdgeWeight x₁ = fig8EdgeWeight x₂ → x₁ = x₂ := by decide
  have hmem_wt : ∀ x : Fin 13, x ≠ 0 → x ≠ 6 → fig8EdgeWeight x ∈ Set.Icc 1 11 := by decide
  have hadj_parent : ∀ x : Fin 13, x ≠ 0 → x ≠ 6 → fig8Forest.Adj x (fig8Parent x) := by
    intro x hx0 hx6
    change x ≠ fig8Parent x ∧ (fig8Parent x = fig8Parent x ∨ fig8Parent (fig8Parent x) = x)
    revert x; decide
  have hvals : ∀ j : Fin 11,
      ∃ u : Fin 13, u ≠ 0 ∧ u ≠ 6 ∧ fig8EdgeWeight u = j.val + 1 := by decide
  have hcard : fig8Forest.edgeSet.ncard = 11 := by
    let S : Finset (Fin 13) := Finset.univ.filter fun x ↦ x ≠ 0 ∧ x ≠ 6
    let emb : S → fig8Forest.edgeSet := fun x ↦
      have hx := Finset.mem_filter.mp x.2
      ⟨s(x.1, fig8Parent x.1), fig8Forest.mem_edgeSet.mpr (hadj_parent x.1 hx.2.1 hx.2.2)⟩
    have hbij : Function.Bijective emb := by
      refine ⟨fun x y h ↦ ?_, fun e ↦ ?_⟩
      · have hx := Finset.mem_filter.mp x.2
        have hy := Finset.mem_filter.mp y.2
        exact Subtype.ext (hinj_pair x.1 y.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2
          (congrArg Subtype.val h))
      · obtain ⟨x, hx0, hx6, hxe⟩ := hedge_child e
        exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hx6⟩⟩, Subtype.ext hxe.symm⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective emb hbij),
      Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have hbij : fig8Forest.IsBijectiveEdgeLabeling fig8Labeling := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hcard]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨x, hx0, hx6, hxe⟩ := hedge_child e
      change fig8LabelFn e.1 ∈ Set.Icc 1 11
      rw [hxe, hval_child x hx0 hx6]
      exact hmem_wt x hx0 hx6
    · obtain ⟨x₁, hx₁0, hx₁6, hxe₁⟩ := hedge_child e₁
      obtain ⟨x₂, hx₂0, hx₂6, hxe₂⟩ := hedge_child e₂
      have heq' : fig8EdgeWeight x₁ = fig8EdgeWeight x₂ := by
        have h0 : fig8LabelFn e₁.1 = fig8LabelFn e₂.1 := heq
        rwa [hxe₁, hxe₂, hval_child x₁ hx₁0 hx₁6, hval_child x₂ hx₂0 hx₂6] at h0
      apply Subtype.ext
      rw [hxe₁, hxe₂, hinj_wt x₁ x₂ hx₁0 hx₁6 hx₂0 hx₂6 heq']
    · obtain ⟨hk1, hk11⟩ := hk
      obtain ⟨u, hu0, hu6, hwu⟩ := hvals ⟨k - 1, by omega⟩
      refine ⟨⟨s(u, fig8Parent u), fig8Forest.mem_edgeSet.mpr (hadj_parent u hu0 hu6)⟩,
        Set.mem_univ _, ?_⟩
      change fig8LabelFn s(u, fig8Parent u) = k
      dsimp only at hwu
      rw [hval_child u hu0 hu6, hwu]
      omega
  have hwt_eq : ∀ u : Fin 13,
      fig8Forest.inducedWeight fig8Labeling u =
        ∑ v : Fin 13,
          if u ≠ v ∧ (fig8Parent u = v ∨ fig8Parent v = u) then fig8LabelFn s(u, v) else 0 := by
    let _ : DecidableRel fig8Forest.Adj := fun u v ↦
      inferInstanceAs (Decidable (u ≠ v ∧ (fig8Parent u = v ∨ fig8Parent v = u)))
    intro u
    rw [inducedWeight_eq_sum_neighborFinset]
    dsimp only [fig8Labeling]
    rw [Finset.sum_attach (fig8Forest.neighborFinset u) (fun v ↦ fig8LabelFn s(u, v)),
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    rfl
  have hinj_sum : ∀ u v : Fin 13,
      (∑ x : Fin 13,
        if u ≠ x ∧ (fig8Parent u = x ∨ fig8Parent x = u) then fig8LabelFn s(u, x) else 0) =
      (∑ x : Fin 13,
        if v ≠ x ∧ (fig8Parent v = x ∨ fig8Parent x = v) then fig8LabelFn s(v, x) else 0) →
      u = v := by decide
  refine SimpleGraph.isAntimagic_iff.mpr ⟨fig8Labeling,
    SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hbij, fun u v huv ↦ ?_⟩⟩
  rw [hwt_eq u, hwt_eq v] at huv
  exact hinj_sum u v huv

/-- Parent-or-root map for Figure 10 (`case_2-2-1-v2.tex`, `\label{fig:case2.2}`): a `2`-component
forest on `14` vertices (`0..4` in `T_1` rooted at degree-`2` vertex `0`, `5..13` in `T_2` rooted at
degree-`3` vertex `5`) with `5` edges in `T_1` and `7` edges in `T_2`, totaling `m = 12` edges. -/
def fig10Parent : Fin 14 → Fin 14
  | 0 => 0
  | 1 => 0 | 2 => 0
  | 3 => 1 | 4 => 1
  | 5 => 5
  | 6 => 5 | 7 => 5 | 8 => 5
  | 9 => 6 | 10 => 6
  | 11 => 8 | 12 => 8 | 13 => 8
  | _ => 0

/-- Edge weights on non-root vertices of Figure 10 (`case_2-2-1-v2.tex`, `\label{fig:case2.2}`). -/
def fig10EdgeWeight : Fin 14 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 11 | 3 => 3 | 4 => 10
  | 5 => 0 | 6 => 6 | 7 => 8 | 8 => 12
  | 9 => 4 | 10 => 9 | 11 => 1 | 12 => 5 | 13 => 7
  | _ => 0

/-- The `14`-vertex, `12`-edge forest of Figure 10 (`case_2-2-1-v2.tex`, `\label{fig:case2.2}`). -/
def fig10Forest : SimpleGraph (Fin 14) where
  Adj u v := u ≠ v ∧ (fig10Parent u = v ∨ fig10Parent v = u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Symmetric edge-label function for Figure 10 (`case_2-2-1-v2.tex`). -/
def fig10LabelFn : Sym2 (Fin 14) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if fig10Parent u = v then fig10EdgeWeight u
    else if fig10Parent v = u then fig10EdgeWeight v
    else 0,
    fun u v ↦ by revert u v; decide⟩

/-- The antimagic edge labeling of `fig10Forest` from Figure 10 (`case_2-2-1-v2.tex`,
`\label{fig:case2.2}`). -/
def fig10Labeling : fig10Forest.EdgeLabeling ℕ :=
  fun e ↦ fig10LabelFn e.1

/-- `fig10Forest` is antimagic, witnessed directly by `fig10Labeling` with `\phi(w_1) = 13 = m + 1`
and `\phi(w_2) = 26 = 2(m + 1)` (`\label{fig:case2.2}`). -/
theorem fig10Forest_isAntimagic : IsAntimagic fig10Forest := by
  have hedge_child : ∀ e : fig10Forest.edgeSet,
      ∃ x : Fin 14, x ≠ 0 ∧ x ≠ 5 ∧ e.1 = s(x, fig10Parent x) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : fig10Forest.Adj u v := fig10Forest.mem_edgeSet.mp he
      rcases hadj with ⟨hne, h1 | h2⟩
      · have hu0 : u ≠ 0 := fun h0 ↦ hne (by subst h0; exact h1)
        have hu5 : u ≠ 5 := fun h5 ↦ hne (by subst h5; exact h1)
        exact ⟨u, hu0, hu5, by change s(u, v) = s(u, fig10Parent u); rw [h1]⟩
      · have hv0 : v ≠ 0 := fun h0 ↦ hne (by subst h0; exact h2.symm)
        have hv5 : v ≠ 5 := fun h5 ↦ hne (by subst h5; exact h2.symm)
        exact ⟨v, hv0, hv5, by change s(u, v) = s(v, fig10Parent v); rw [← h2, Sym2.eq_swap]⟩
  have hval_child : ∀ x : Fin 14, x ≠ 0 → x ≠ 5 →
      fig10LabelFn s(x, fig10Parent x) = fig10EdgeWeight x := by
    intro _ _ _
    simp [fig10LabelFn]
  have hinj_pair : ∀ x₁ x₂ : Fin 14, x₁ ≠ 0 → x₁ ≠ 5 → x₂ ≠ 0 → x₂ ≠ 5 →
      s(x₁, fig10Parent x₁) = s(x₂, fig10Parent x₂) → x₁ = x₂ := by decide
  have hinj_wt : ∀ x₁ x₂ : Fin 14, x₁ ≠ 0 → x₁ ≠ 5 → x₂ ≠ 0 → x₂ ≠ 5 →
      fig10EdgeWeight x₁ = fig10EdgeWeight x₂ → x₁ = x₂ := by decide
  have hmem_wt : ∀ x : Fin 14, x ≠ 0 → x ≠ 5 → fig10EdgeWeight x ∈ Set.Icc 1 12 := by decide
  have hadj_parent : ∀ x : Fin 14, x ≠ 0 → x ≠ 5 → fig10Forest.Adj x (fig10Parent x) := by
    intro x hx0 hx5
    change x ≠ fig10Parent x ∧ (fig10Parent x = fig10Parent x ∨ fig10Parent (fig10Parent x) = x)
    revert x; decide
  have hvals : ∀ j : Fin 12,
      ∃ u : Fin 14, u ≠ 0 ∧ u ≠ 5 ∧ fig10EdgeWeight u = j.val + 1 := by decide
  have hcard : fig10Forest.edgeSet.ncard = 12 := by
    let S : Finset (Fin 14) := Finset.univ.filter fun x ↦ x ≠ 0 ∧ x ≠ 5
    let emb : S → fig10Forest.edgeSet := fun x ↦
      have hx := Finset.mem_filter.mp x.2
      ⟨s(x.1, fig10Parent x.1), fig10Forest.mem_edgeSet.mpr (hadj_parent x.1 hx.2.1 hx.2.2)⟩
    have hbij : Function.Bijective emb := by
      refine ⟨fun x y h ↦ ?_, fun e ↦ ?_⟩
      · have hx := Finset.mem_filter.mp x.2
        have hy := Finset.mem_filter.mp y.2
        exact Subtype.ext (hinj_pair x.1 y.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2
          (congrArg Subtype.val h))
      · obtain ⟨x, hx0, hx5, hxe⟩ := hedge_child e
        exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hx5⟩⟩, Subtype.ext hxe.symm⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective emb hbij),
      Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have hbij : fig10Forest.IsBijectiveEdgeLabeling fig10Labeling := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hcard]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨x, hx0, hx5, hxe⟩ := hedge_child e
      change fig10LabelFn e.1 ∈ Set.Icc 1 12
      rw [hxe, hval_child x hx0 hx5]
      exact hmem_wt x hx0 hx5
    · obtain ⟨x₁, hx₁0, hx₁5, hxe₁⟩ := hedge_child e₁
      obtain ⟨x₂, hx₂0, hx₂5, hxe₂⟩ := hedge_child e₂
      have heq' : fig10EdgeWeight x₁ = fig10EdgeWeight x₂ := by
        have h0 : fig10LabelFn e₁.1 = fig10LabelFn e₂.1 := heq
        rwa [hxe₁, hxe₂, hval_child x₁ hx₁0 hx₁5, hval_child x₂ hx₂0 hx₂5] at h0
      apply Subtype.ext
      rw [hxe₁, hxe₂, hinj_wt x₁ x₂ hx₁0 hx₁5 hx₂0 hx₂5 heq']
    · obtain ⟨hk1, hk12⟩ := hk
      obtain ⟨u, hu0, hu5, hwu⟩ := hvals ⟨k - 1, by omega⟩
      refine ⟨⟨s(u, fig10Parent u), fig10Forest.mem_edgeSet.mpr (hadj_parent u hu0 hu5)⟩,
        Set.mem_univ _, ?_⟩
      change fig10LabelFn s(u, fig10Parent u) = k
      dsimp only at hwu
      rw [hval_child u hu0 hu5, hwu]
      omega
  have hwt_eq : ∀ u : Fin 14,
      fig10Forest.inducedWeight fig10Labeling u =
        ∑ v : Fin 14,
          if u ≠ v ∧ (fig10Parent u = v ∨ fig10Parent v = u) then fig10LabelFn s(u, v) else 0 := by
    let _ : DecidableRel fig10Forest.Adj := fun u v ↦
      inferInstanceAs (Decidable (u ≠ v ∧ (fig10Parent u = v ∨ fig10Parent v = u)))
    intro u
    rw [inducedWeight_eq_sum_neighborFinset]
    dsimp only [fig10Labeling]
    rw [Finset.sum_attach (fig10Forest.neighborFinset u) (fun v ↦ fig10LabelFn s(u, v)),
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    rfl
  have hinj_sum : ∀ u v : Fin 14,
      (∑ x : Fin 14,
        if u ≠ x ∧ (fig10Parent u = x ∨ fig10Parent x = u) then fig10LabelFn s(u, x) else 0) =
      (∑ x : Fin 14,
        if v ≠ x ∧ (fig10Parent v = x ∨ fig10Parent x = v) then fig10LabelFn s(v, x) else 0) →
      u = v := by decide
  refine SimpleGraph.isAntimagic_iff.mpr ⟨fig10Labeling,
    SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hbij, fun u v huv ↦ ?_⟩⟩
  rw [hwt_eq u, hwt_eq v] at huv
  exact hinj_sum u v huv

end FigureWitnesses

end Papers.arxiv_2307_16836
