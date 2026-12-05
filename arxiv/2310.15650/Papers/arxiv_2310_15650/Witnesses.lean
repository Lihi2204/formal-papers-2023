/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxin Ma, Hongliang Lu, "A
   characterization on orientations of graphs avoiding given lists on out-degrees",
   arXiv:2310.15650, https://arxiv.org/abs/2310.15650v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15650/README.md.
-/

public import Papers.arxiv_2310_15650.Corollaries

/-!
# Non-Vacuity Witnesses and Abstract Corollary Counterexample

This module supplies concrete finite witnesses verifying joint satisfiability of the main theorem
and corollary hypotheses from Xinxin Ma and Hongliang Lu, *A characterization on orientations of
graphs avoiding given lists on out-degrees* (`arXiv:2310.15650v1`), together with the `K₃`
counterexample for the Abstract bound discrepancy (`main.tex:64`):

* `witness_k3_no_orientation`: 2-connected negative witness on `K₃` with `H v = {0, 2}`.
* `counterexample_abstract_corollary`: counterexample on `K₃` with `F v = {1}` disproving
  the literal Abstract bound `|F(v)| ≤ (d_G(v) + 1)/2` (`main.tex:64`).
* `witness_cut_vertex_has_orientation`: dense graph with cut vertex and non-fixed parity list
  admitting an `H`-orientation.
* `witness_cut_vertex_no_orientation`: dense graph with cut vertex and non-fixed parity list
  admitting no `H`-orientation and yielding a witnessing parity trace.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Abstract (`L64`): `counterexample_abstract_corollary`.
* Theorem `\label{3}` (`L212-214`), Theorem `\label{main}` (`L126-128`): non-vacuity witnesses
  `witness_k3_no_orientation`, `witness_cut_vertex_has_orientation`,
  `witness_cut_vertex_no_orientation`.

## Formalization Notes

* Abstract bound discrepancy at `main.tex:64` (`arXiv:2310.15650v1`): the corollary summary
  (fifth sentence) of the Abstract states `|F(v)| ≤ (d_G(v) + 1)/2` rather than
  `|F(v)| ≤ (d_G(v) - 1)/2`; disproved on `K₃` by `counterexample_abstract_corollary` and repaired
  by `corollary_1` and `remark_cor1`.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

section NonVacuityWitnesses

private abbrev triSimple : SimpleGraph (Fin 3) := ⊤

private lemma triSimple_connected : (Graph.ofSimpleGraph triSimple).Connected := by
  let G := Graph.ofSimpleGraph triSimple
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ _⟩, fun a b ha hb ↦ ?_⟩
  have ha0 : G.Reachable a 0 := by
    by_cases h : a = 0
    · exact h ▸ Graph.Reachable.refl ha
    · refine Graph.IsLink.reachable (e := s(a, 0)) ?_
      simp [G, h]
  have hb0 : G.Reachable b 0 := by
    by_cases h : b = 0
    · exact h ▸ Graph.Reachable.refl hb
    · refine Graph.IsLink.reachable (e := s(b, 0)) ?_
      simp [G, h]
  exact ha0.trans hb0.symm

/-- Non-vacuity witness for `theorem_3` and `theorem_main` (negative case on `K₃`):
`H v = {0, 2}` is dense, every vertex has fixed even parity (`|V^1_0| = 0`), while `|E(K₃)| = 3`
is odd, so `K₃` admits no `H`-orientation. -/
theorem witness_k3_no_orientation :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (_ : G.Loopless) (_ : Fintype E(G)) (_ : Finite V(G))
      (H : V(G) → Set ℕ),
      IsDense G H ∧ (∀ x : V(G), HasFixedParity (H x)) ∧
        ¬ ((V1Init G H).ncard ≡ E(G).ncard [MOD 2]) ∧ ¬ HasHOrientation G H := by
  classical
  let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph triSimple
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hdeg : ∀ v : V(G), G.degree v.1 = 2 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    simp
  let H : V(G) → Set ℕ := fun _ ↦ {0, 2}
  have hdense : IsDense G H := by
    refine ⟨triSimple_connected, fun _ ↦ ⟨0, by simp [H]⟩, fun v k hk ↦ ?_, fun v i hid hi ↦ ?_⟩
    · rw [hdeg v]
      simp only [Set.mem_Icc]
      rcases hk with rfl | rfl <;> omega
    · rw [hdeg v] at hid
      simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
      omega
  have hfix : ∀ x : V(G), HasFixedParity (H x) := fun x ↦
    (hasFixedParity_def _).mpr (Or.inr ((isEvenSet_def _).mpr ⟨⟨0, by simp [H]⟩, fun k hk ↦ by
      rcases hk with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩⟩))
  have hV1 : (V1Init G H).ncard = 0 := by
    have h_emp : V1Init G H = ∅ := by
      ext x
      simp only [mem_V1Init, isOddSet_def, Set.mem_empty_iff_false, iff_false]
      intro h
      exact absurd (h.2 0 (by simp [H])) (by decide)
    rw [h_emp, Set.ncard_empty]
  have hE : E(G).ncard = 3 := by
    have htot := G.sum_degree_eq_two_mul_card_edgeSet
    have hV : Fintype.card V(G) = 3 := by
      refine (Fintype.card_of_bijective (f := fun i : Fin 3 ↦ (⟨i, Set.mem_univ _⟩ : V(G)))
        ⟨fun _ _ h ↦ Subtype.mk.inj h, fun v ↦ ⟨v.1, Subtype.ext rfl⟩⟩).symm
    have hsum : ∑ v : V(G), G.degree v.1 = 6 := by
      simp_rw [hdeg]
      simp [hV]
    rw [hsum] at htot
    rw [← Set.fintypeCard_eq_ncard E(G)]
    omega
  have hmod : ¬ ((V1Init G H).ncard ≡ E(G).ncard [MOD 2]) := by
    rw [hV1, hE]
    decide
  have hnotcut : ∀ v : V(G), ¬ G.IsCutVertex v.1 := by
    intro v hcut
    rw [Graph.isCutVertex_def] at hcut
    obtain ⟨u, w, huv, hwv, _, hnot⟩ := hcut
    by_cases huw : u = w
    · subst huw
      have h0 : ∃ z : Fin 3, z ≠ v.1 ∧ z ≠ u := by
        by_cases c0 : (0 : Fin 3) ≠ v.1 ∧ (0 : Fin 3) ≠ u
        · exact ⟨0, c0⟩
        · by_cases c1 : (1 : Fin 3) ≠ v.1 ∧ (1 : Fin 3) ≠ u
          · exact ⟨1, c1⟩
          · exact ⟨2, by omega, by omega⟩
      obtain ⟨z, hzv, hzu⟩ := h0
      have hlink : (G.deleteVerts {v.1}).IsLink s(u, z) u z := by
        simp [G, Graph.deleteVerts_isLink, hzu.symm, huv, hzv]
      exact hnot (hlink.reachable.trans hlink.symm.reachable)
    · have hlink : (G.deleteVerts {v.1}).IsLink s(u, w) u w := by
        simp [G, Graph.deleteVerts_isLink, huw, huv, hwv]
      exact hnot hlink.reachable
  have hno := (theorem_3_of_forall_not_isCutVertex G hdense hnotcut).mpr ⟨hfix, hmod⟩
  exact ⟨G, inferInstance, Fintype.ofFinite E(G), inferInstance, H, hdense, hfix, hmod, hno⟩

/-- Counterexample to the literal abstract claim (`main.tex:64`, `arXiv:2310.15650v1`) omitting
the `- 1` bound from `\label{cor1}`: on the connected finite loopless graph `K₃`, the
forbidden list `F v = {1}` satisfies `F v ⊆ [0, d_G(v)]`, `2 * #(F v) ≤ d_G(v) + 1`, and
contains no two consecutive integers, yet `K₃` admits no `F`-avoiding orientation. The sharp
repaired statements are `corollary_1` (`2 * #(F v) < d_G(v)`) and `remark_cor1`. -/
theorem counterexample_abstract_corollary :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (_ : G.Loopless) (_ : Fintype E(G)) (_ : Finite V(G))
      (F : V(G) → Finset ℕ),
      G.Connected ∧
      (∀ v : V(G), (F v : Set ℕ) ⊆ Set.Icc 0 (G.degree v.1)) ∧
      (∀ v : V(G), 2 * (F v).card ≤ G.degree v.1 + 1) ∧
      (∀ v : V(G), ∀ i : ℕ, i ∈ F v → i + 1 ∉ F v) ∧
      ¬ ∃ o : G.Orientation, o.IsAvoiding F := by
  classical
  let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph triSimple
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hdeg : ∀ v : V(G), G.degree v.1 = 2 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    simp
  let F : V(G) → Finset ℕ := fun _ ↦ {1}
  refine ⟨G, inferInstance, Fintype.ofFinite E(G), inferInstance, F, triSimple_connected,
    fun v k hk ↦ ?_, fun v ↦ ?_, fun v i hi hi1 ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_singleton, F] at hk
    subst hk
    rw [hdeg v]
    exact ⟨Nat.zero_le _, by decide⟩
  · rw [hdeg v]
    simp [F]
  · simp only [Finset.mem_singleton, F] at hi hi1
    omega
  · rintro ⟨o, ho⟩
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have hmod : ∀ v : V(G), o.outdegree v % 2 = 0 := by
      intro v
      have hle : o.outdegree v ≤ 2 := by
        have := o.indegree_add_outdegree_eq_degree v
        have hd := hdeg v
        omega
      have hne1 : o.outdegree v ≠ 1 := by
        simpa [F] using (Graph.Orientation.isAvoiding_def o F).mp ho v
      omega
    have hsum_mod : (∑ v : V(G), o.outdegree v) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      simp [hmod]
    rw [o.sum_outdegree] at hsum_mod
    have htot := G.sum_degree_eq_two_mul_card_edgeSet
    have hV : Fintype.card V(G) = 3 :=
      (Fintype.card_of_bijective (f := fun i : Fin 3 ↦ (⟨i, Set.mem_univ _⟩ : V(G)))
        ⟨fun _ _ h ↦ Subtype.mk.inj h, fun v ↦ ⟨v.1, Subtype.ext rfl⟩⟩).symm
    have hsum : ∑ v : V(G), G.degree v.1 = 6 := by
      simp_rw [hdeg]
      simp [hV]
    omega

/-- Triangle `{0, 1, 2}` plus pendant edge `{2, 3}` on `Fin 4` (with cut vertex `2`). -/
private def triPendantSimple : SimpleGraph (Fin 4) where
  Adj u v := (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)⟩

private instance : DecidableRel triPendantSimple.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

private lemma triPendant_connected : (Graph.ofSimpleGraph triPendantSimple).Connected := by
  let G := Graph.ofSimpleGraph triPendantSimple
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨2, Set.mem_univ _⟩, fun a b ha hb ↦ ?_⟩
  have ha2 : G.Reachable a 2 := by
    by_cases h : a = 2
    · exact h ▸ Graph.Reachable.refl ha
    · refine Graph.IsLink.reachable (e := s(a, 2)) ?_
      simp only [G, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, true_and]
      fin_cases a
      · decide
      · decide
      · exact absurd rfl h
      · decide
  have hb2 : G.Reachable b 2 := by
    by_cases h : b = 2
    · exact h ▸ Graph.Reachable.refl hb
    · refine Graph.IsLink.reachable (e := s(b, 2)) ?_
      simp only [G, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, true_and]
      fin_cases b
      · decide
      · decide
      · exact absurd rfl h
      · decide
  exact ha2.trans hb2.symm

private lemma triPendant_isCutVertex_two :
    (Graph.ofSimpleGraph triPendantSimple).IsCutVertex (2 : Fin 4) := by
  let G := Graph.ofSimpleGraph triPendantSimple
  rw [Graph.isCutVertex_def]
  refine ⟨0, 3, by decide, by decide, ?_, fun hreach ↦ ?_⟩
  · have h0_link : G.IsLink s(0, 2) 0 2 := by simp [G, triPendantSimple]
    have h3_link : G.IsLink s(2, 3) 2 3 := by simp [G, triPendantSimple]
    exact h0_link.reachable.trans h3_link.reachable
  · refine hreach.elim fun p ↦ ?_
    have hp_end : ∀ {x y : Fin 4}, (G.deleteVerts {(2 : Fin 4)}).Walk x y →
        x.1 < 2 → y.1 < 2 := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | @cons a b c e hab _ ih =>
        have hab_del : G.IsLink e a b ∧ a ≠ 2 ∧ b ≠ 2 := by
          simpa [Graph.deleteVerts_isLink] using hab
        have hadj : triPendantSimple.Adj a b := by
          obtain ⟨rfl, he⟩ := (Graph.ofSimpleGraph_isLink triPendantSimple e a b).mp hab_del.1
          simpa using he
        have hb_lt : b.1 < 2 := by
          fin_cases a <;> fin_cases b <;> simp_all [triPendantSimple]
        exact ih hb_lt
    have hlt := hp_end p (by decide)
    omega

private lemma triPendant_edge_cases (e : Sym2 (Fin 4))
    (he : e ∈ (Graph.ofSimpleGraph triPendantSimple).edgeSet) :
    e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  rw [Graph.edgeSet_ofSimpleGraph] at he
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : triPendantSimple.Adj a b := by simpa using he
    fin_cases a <;> fin_cases b <;> simp_all [triPendantSimple, Sym2.eq_swap]

/-- Non-vacuity witness on a graph with a cut vertex (`Fin 4`, triangle `{0,1,2}` plus pendant
`{2,3}`): `(G, H)` is dense, cut vertex `2` has non-fixed-parity list `{1, 2}`, and `G` admits an
`H`-orientation (`|V^1| = 2 ≡ 4 = e(G) [MOD 2]`). -/
theorem witness_cut_vertex_has_orientation :
    ∃ (G : Graph (Fin 4) (Sym2 (Fin 4))) (_ : G.Loopless) (_ : Fintype E(G)) (_ : Finite V(G))
      (H : V(G) → Set ℕ) (u : V(G)),
      IsDense G H ∧ G.IsCutVertex u.1 ∧ ¬ HasFixedParity (H u) ∧ HasHOrientation G H := by
  classical
  let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph triPendantSimple
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hdeg0 : G.degree 0 = 2 := by rw [Graph.degree_ofSimpleGraph]; decide
  have hdeg1 : G.degree 1 = 2 := by rw [Graph.degree_ofSimpleGraph]; decide
  have hdeg2 : G.degree 2 = 3 := by rw [Graph.degree_ofSimpleGraph]; decide
  have hdeg3 : G.degree 3 = 1 := by rw [Graph.degree_ofSimpleGraph]; decide
  let H : V(G) → Set ℕ := fun v ↦
    if v.1 = 0 then {0, 2}
    else if v.1 = 1 then {0, 2}
    else if v.1 = 2 then {1, 2}
    else {1}
  have hdense : IsDense G H := by
    refine ⟨triPendant_connected, fun v ↦ ?_, fun v k hk ↦ ?_, fun v i hid hi ↦ ?_⟩
    · have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
      rcases hv with h | h | h | h <;> simp [H, h]
    · have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
      rcases hv with h | h | h | h
      · rw [h, hdeg0]
        have hk' : k = 0 ∨ k = 2 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
      · rw [h, hdeg1]
        have hk' : k = 0 ∨ k = 2 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
      · rw [h, hdeg2]
        have hk' : k = 1 ∨ k = 2 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
      · rw [h, hdeg3]
        have hk' : k = 1 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
    · have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
      rcases hv with h | h | h | h
      · rw [h, hdeg0] at hid; simp [H, h] at hi ⊢; omega
      · rw [h, hdeg1] at hid; simp [H, h] at hi ⊢; omega
      · rw [h, hdeg2] at hid; simp [H, h] at hi ⊢; omega
      · rw [h, hdeg3] at hid; simp [H, h] at hi ⊢; omega
  have hnotfix2 : ¬ HasFixedParity (H ⟨2, Set.mem_univ _⟩) :=
    not_hasFixedParity_of_consecutive (i := 1) (by simp [H]) (by simp [H])
  let orientTail : E(G) → V(G) := fun e ↦
    if e.1 = s(0, 1) then ⟨1, Set.mem_univ _⟩
    else if e.1 = s(0, 2) then ⟨2, Set.mem_univ _⟩
    else if e.1 = s(1, 2) then ⟨1, Set.mem_univ _⟩
    else ⟨3, Set.mem_univ _⟩
  let orientHead : E(G) → V(G) := fun e ↦
    if e.1 = s(0, 1) then ⟨0, Set.mem_univ _⟩
    else if e.1 = s(0, 2) then ⟨0, Set.mem_univ _⟩
    else if e.1 = s(1, 2) then ⟨2, Set.mem_univ _⟩
    else ⟨2, Set.mem_univ _⟩
  have ho_link : ∀ e : E(G), G.IsLink e.1 (orientTail e).1 (orientHead e).1 := by
    intro e
    rcases triPendant_edge_cases e.1 e.2 with h | h | h | h
    · simp only [orientTail, orientHead, h, ↓reduceIte]
      simp [G, Sym2.eq_swap, triPendantSimple]
    · have hne1 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
      simp only [orientTail, orientHead, h, hne1, ↓reduceIte]
      simp [G, Sym2.eq_swap, triPendantSimple]
    · have hne1 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
      have hne2 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
      simp only [orientTail, orientHead, h, hne1, hne2, ↓reduceIte]
      simp [G, triPendantSimple]
    · have hne1 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
      have hne2 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
      have hne3 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 2) := by decide
      simp only [orientTail, orientHead, h, hne1, hne2, hne3, ↓reduceIte]
      simp [G, Sym2.eq_swap, triPendantSimple]
  let o : G.Orientation := ⟨orientTail, orientHead, ho_link⟩
  let e01 : E(G) := ⟨s(0, 1), by dsimp only [G]; simp [triPendantSimple]⟩
  let e02 : E(G) := ⟨s(0, 2), by dsimp only [G]; simp [triPendantSimple]⟩
  let e12 : E(G) := ⟨s(1, 2), by dsimp only [G]; simp [triPendantSimple]⟩
  let e23 : E(G) := ⟨s(2, 3), by dsimp only [G]; simp [triPendantSimple]⟩
  have huniv_E : (Finset.univ : Finset E(G)) = {e01, e02, e12, e23} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    exact triPendant_edge_cases e.1 e.2
  have ho_feas : IsHOrientation G o H := by
    rw [isHOrientation_def]
    intro v
    rw [o.outdegree_def, huniv_E]
    have ht01 : o.tail e01 = ⟨1, Set.mem_univ _⟩ := by simp [o, orientTail, e01]
    have ht02 : o.tail e02 = ⟨2, Set.mem_univ _⟩ := by
      have hne : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
      simp [o, orientTail, e02, hne]
    have ht12 : o.tail e12 = ⟨1, Set.mem_univ _⟩ := by
      have hne1 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
      have hne2 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
      simp [o, orientTail, e12, hne1, hne2]
    have ht23 : o.tail e23 = ⟨3, Set.mem_univ _⟩ := by
      have hne1 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
      have hne2 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
      have hne3 : (s(2, 3) : Sym2 (Fin 4)) ≠ s(1, 2) := by decide
      simp [o, orientTail, e23, hne1, hne2, hne3]
    have hne_01_12 : e01 ≠ e12 := by simp [e01, e12, Subtype.ext_iff]
    have hfilt : ∀ w : V(G), (({e01, e02, e12, e23} : Finset E(G)).filter fun e ↦ o.tail e = w) =
        (if o.tail e01 = w then {e01} else ∅) ∪
        (if o.tail e02 = w then {e02} else ∅) ∪
        (if o.tail e12 = w then {e12} else ∅) ∪
        (if o.tail e23 = w then {e23} else ∅) := by
      intro w
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro ⟨(rfl | rfl | rfl | rfl), h⟩
        · left; left; left; simp [h]
        · left; left; right; simp [h]
        · left; right; simp [h]
        · right; simp [h]
      · rintro (((h | h) | h) | h) <;> split_ifs at h with h' <;>
          first
          | exact absurd h (Finset.notMem_empty _)
          | (rw [Finset.mem_singleton] at h; subst h; simp [h'])
    rcases v with ⟨m, _⟩
    fin_cases m
    · have hcard0 : (({e01, e02, e12, e23} : Finset E(G)).filter
          fun e ↦ o.tail e = ⟨0, Set.mem_univ _⟩).card = 0 := by
        rw [hfilt]
        simp [ht01, ht02, ht12, ht23, Subtype.ext_iff]
      simp [H, hcard0]
    · have hcard1 : (({e01, e02, e12, e23} : Finset E(G)).filter
          fun e ↦ o.tail e = ⟨1, Set.mem_univ _⟩).card = 2 := by
        rw [hfilt]
        simp [ht01, ht02, ht12, ht23, Subtype.ext_iff, Finset.card_pair hne_01_12]
      simp [H, hcard1]
    · have hcard2 : (({e01, e02, e12, e23} : Finset E(G)).filter
          fun e ↦ o.tail e = ⟨2, Set.mem_univ _⟩).card = 1 := by
        rw [hfilt]
        simp [ht01, ht02, ht12, ht23, Subtype.ext_iff]
      simp [H, hcard2]
    · have hcard3 : (({e01, e02, e12, e23} : Finset E(G)).filter
          fun e ↦ o.tail e = ⟨3, Set.mem_univ _⟩).card = 1 := by
        rw [hfilt]
        simp [ht01, ht02, ht12, ht23, Subtype.ext_iff]
      simp [H, hcard3]
  exact ⟨G, inferInstance, Fintype.ofFinite E(G), inferInstance, H, ⟨2, Set.mem_univ _⟩,
    hdense, triPendant_isCutVertex_two, hnotfix2, (hasHOrientation_def G H).mpr ⟨o, ho_feas⟩⟩

/-- Non-vacuity witness for `theorem_main` in the cut-vertex non-fixed-parity regime (`Fin 4`,
triangle `{0,1,2}` plus pendant `{2,3}`): `H 2 = {0, 2, 3}` has non-fixed parity at cut vertex
`2`, `(G, H)` is dense, `G` admits no `H`-orientation, and hence `theorem_main` guarantees a
non-empty parity trace failing `|V^1| ≡ e(G) [MOD 2]`. -/
theorem witness_cut_vertex_no_orientation :
    ∃ (G : Graph (Fin 4) (Sym2 (Fin 4))) (_ : G.Loopless) (_ : Fintype E(G)) (_ : Finite V(G))
      (H : V(G) → Set ℕ) (u : V(G)),
      IsDense G H ∧ G.IsCutVertex u.1 ∧ ¬ HasFixedParity (H u) ∧
        ¬ HasHOrientation G H ∧
        ∃ T : ParityTrace G H, ¬ (T.V1.ncard ≡ E(G).ncard [MOD 2]) := by
  classical
  let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph triPendantSimple
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hdeg0 : G.degree 0 = 2 := by rw [Graph.degree_ofSimpleGraph]; decide
  have hdeg1 : G.degree 1 = 2 := by rw [Graph.degree_ofSimpleGraph]; decide
  have hdeg2 : G.degree 2 = 3 := by rw [Graph.degree_ofSimpleGraph]; decide
  have hdeg3 : G.degree 3 = 1 := by rw [Graph.degree_ofSimpleGraph]; decide
  let H : V(G) → Set ℕ := fun v ↦
    if v.1 = 0 then {0, 2}
    else if v.1 = 1 then {0, 2}
    else if v.1 = 2 then {0, 2, 3}
    else {1}
  have hdense : IsDense G H := by
    refine ⟨triPendant_connected, fun v ↦ ?_, fun v k hk ↦ ?_, fun v i hid hi ↦ ?_⟩
    · have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
      rcases hv with h | h | h | h <;> simp [H, h]
    · have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
      rcases hv with h | h | h | h
      · rw [h, hdeg0]
        have hk' : k = 0 ∨ k = 2 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
      · rw [h, hdeg1]
        have hk' : k = 0 ∨ k = 2 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
      · rw [h, hdeg2]
        have hk' : k = 0 ∨ k = 2 ∨ k = 3 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
      · rw [h, hdeg3]
        have hk' : k = 1 := by simpa [H, h] using hk
        simp only [Set.mem_Icc]; omega
    · have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
      rcases hv with h | h | h | h
      · rw [h, hdeg0] at hid; simp [H, h] at hi ⊢; omega
      · rw [h, hdeg1] at hid; simp [H, h] at hi ⊢; omega
      · rw [h, hdeg2] at hid; simp [H, h] at hi ⊢; omega
      · rw [h, hdeg3] at hid; simp [H, h] at hi ⊢; omega
  have hnotfix2 : ¬ HasFixedParity (H ⟨2, Set.mem_univ _⟩) :=
    not_hasFixedParity_of_consecutive (i := 2) (by simp [H]) (by simp [H])
  have hno : ¬ HasHOrientation G H := by
    rintro ho_ex
    rw [hasHOrientation_def] at ho_ex
    obtain ⟨o, ho⟩ := ho_ex
    rw [isHOrientation_def] at ho
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    let e01 : E(G) := ⟨s(0, 1), by dsimp only [G]; simp [triPendantSimple]⟩
    let e02 : E(G) := ⟨s(0, 2), by dsimp only [G]; simp [triPendantSimple]⟩
    let e12 : E(G) := ⟨s(1, 2), by dsimp only [G]; simp [triPendantSimple]⟩
    let e23 : E(G) := ⟨s(2, 3), by dsimp only [G]; simp [triPendantSimple]⟩
    have huniv_E : (Finset.univ : Finset E(G)) = {e01, e02, e12, e23} := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      exact triPendant_edge_cases e.1 e.2
    have hEcard : Fintype.card E(G) = 4 := by
      have htot := G.sum_degree_eq_two_mul_card_edgeSet
      have hV : Fintype.card V(G) = 4 :=
        (Fintype.card_of_bijective (f := fun i : Fin 4 ↦ (⟨i, Set.mem_univ _⟩ : V(G)))
          ⟨fun _ _ h ↦ Subtype.mk.inj h, fun v ↦ ⟨v.1, Subtype.ext rfl⟩⟩).symm
      have hsum : ∑ v : V(G), G.degree v.1 = 8 := by
        have hv_univ : (Finset.univ : Finset V(G)) =
            {⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩,
             ⟨2, Set.mem_univ _⟩, ⟨3, Set.mem_univ _⟩} := by
          ext v; rcases v with ⟨m, _⟩; fin_cases m <;> simp [Subtype.ext_iff]
        rw [hv_univ]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton,
          hdeg0, hdeg1, hdeg2, hdeg3]
        rfl
      omega
    have h3_out : o.outdegree ⟨3, Set.mem_univ _⟩ = 1 := by
      have hm := ho ⟨3, Set.mem_univ _⟩
      simpa [H] using hm
    have h23_tail : o.tail e23 = ⟨3, Set.mem_univ _⟩ := by
      have hnot3 : ∀ e : E(G), e ≠ e23 → o.tail e ≠ ⟨3, Set.mem_univ _⟩ := by
        intro e hne ht
        have hinc : G.Inc e.1 3 := by
          have hi := o.tail_inc e
          rw [congrArg Subtype.val ht] at hi
          exact hi
        obtain ⟨y, hy⟩ := hinc
        rw [Graph.ofSimpleGraph_isLink] at hy
        rcases triPendant_edge_cases e.1 e.2 with he | he | he | he
        · have : s(0, 1) = s(3, y) := he ▸ hy.1
          simp at this
        · have : s(0, 2) = s(3, y) := he ▸ hy.1
          simp at this
        · have : s(1, 2) = s(3, y) := he ▸ hy.1
          simp at this
        · exact hne (Subtype.ext he)
      by_contra hne_tail
      have h_emp :
          Finset.univ.filter (fun e : E(G) ↦ o.tail e = ⟨3, Set.mem_univ _⟩) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ht
        by_cases h23 : e = e23
        · exact hne_tail (h23 ▸ ht)
        · exact hnot3 e h23 ht
      rw [o.outdegree_def, h_emp, Finset.card_empty] at h3_out
      omega
    have h2_out_le : o.outdegree ⟨2, Set.mem_univ _⟩ ≤ 2 := by
      rw [o.outdegree_def]
      have hsub : (Finset.univ.filter fun e : E(G) ↦ o.tail e = ⟨2, Set.mem_univ _⟩) ⊆
          {e02, e12} := by
        intro e he
        have hmem : e ∈ ({e01, e02, e12, e23} : Finset E(G)) := huniv_E ▸ Finset.mem_univ e
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl | rfl
        · exfalso
          have ht := (Finset.mem_filter.mp he).2
          have hinc : G.Inc s(0, 1) 2 := by
            have hi := o.tail_inc e01
            rw [congrArg Subtype.val ht] at hi
            exact hi
          obtain ⟨y, hy⟩ := hinc
          rw [Graph.ofSimpleGraph_isLink] at hy
          have : s(0, 1) = s(2, y) := hy.1
          simp at this
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have ht := (Finset.mem_filter.mp he).2
          rw [h23_tail] at ht
          have ht' : (3 : Fin 4) = 2 := Subtype.mk.inj ht
          exact absurd ht' (by decide)
      have hle2 : ({e02, e12} : Finset E(G)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      exact (Finset.card_le_card hsub).trans hle2
    have hev0 : o.outdegree ⟨0, Set.mem_univ _⟩ % 2 = 0 := by
      have hm := ho ⟨0, Set.mem_univ _⟩
      simp only [H, Fin.isValue, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h <;> rw [h]
    have hev1 : o.outdegree ⟨1, Set.mem_univ _⟩ % 2 = 0 := by
      have hm := ho ⟨1, Set.mem_univ _⟩
      simp only [H, Fin.isValue, Fin.reduceEq, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hm
      rcases hm with h | h <;> rw [h]
    have hev2 : o.outdegree ⟨2, Set.mem_univ _⟩ % 2 = 0 := by
      have hm := ho ⟨2, Set.mem_univ _⟩
      simp only [H, Fin.isValue, Fin.reduceEq, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hm
      rcases hm with h | h | h <;> omega
    have hsum_deg := o.sum_outdegree
    have hv_univ : (Finset.univ : Finset V(G)) =
        {⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩,
         ⟨2, Set.mem_univ _⟩, ⟨3, Set.mem_univ _⟩} := by
      ext v; rcases v with ⟨m, _⟩; fin_cases m <;> simp [Subtype.ext_iff]
    rw [hv_univ, hEcard] at hsum_deg
    have hsum_exp : ∑ v ∈ ({⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩, ⟨2, Set.mem_univ _⟩,
        ⟨3, Set.mem_univ _⟩} : Finset V(G)), o.outdegree v =
        o.outdegree ⟨0, Set.mem_univ _⟩ + o.outdegree ⟨1, Set.mem_univ _⟩ +
        o.outdegree ⟨2, Set.mem_univ _⟩ + o.outdegree ⟨3, Set.mem_univ _⟩ := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, add_assoc]
    rw [hsum_exp] at hsum_deg
    omega
  have htrace : ∃ T : ParityTrace G H, ¬ (T.V1.ncard ≡ E(G).ncard [MOD 2]) := by
    by_contra hnone
    exact hno ((theorem_main G hdense).mpr hnone)
  exact ⟨G, inferInstance, Fintype.ofFinite E(G), inferInstance, H, ⟨2, Set.mem_univ _⟩,
    hdense, triPendant_isCutVertex_two, hnotfix2, hno, htrace⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_15650
