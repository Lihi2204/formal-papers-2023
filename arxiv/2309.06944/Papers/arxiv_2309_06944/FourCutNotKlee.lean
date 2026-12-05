module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.FourCutOps
public import Papers.arxiv_2309_06944.KleeLadders
public import Papers.arxiv_2309_06944.Ladders

import Mathlib.Tactic.FinCases

/-!
# Non-Klee Structure of Cyclic 4-Edge-Cut Gluings

This module establishes that the glued auxiliary graphs `fourCutGlue G S a b c d` arising from
cyclic 4-edge-cuts are not Klee-graphs in the two regimes of Section 3 of `arXiv:2309.06944`:

1. **4-cycle cyclic 4-edge-cut** (`fourCutGlue_not_isKleeGraph_of_fourCycle`): when `G` is a
   finite cyclically 4-edge-connected cubic graph on at least 8 vertices containing a 4-cycle `C`
   and `G` is not a ladder, Möbius ladder, or quasi-ladder, gluing across the 4-cut around `C`
   never yields a Klee-graph.
2. **4-cycle-free cyclic 4-edge-cut** (`fourCutGlue_not_isKleeGraph_of_no_fourCycle`): when `G`
   has no 3-cycles or 4-cycles and `4 ≤ S.ncard`, `fourCutGlue G S a b c d` is never a Klee-graph.

## Main declarations
- `fourCutGlue_not_isKleeGraph_of_fourCycle`
- `fourCutGlue_not_isKleeGraph_of_no_fourCycle`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (4-cycle gluing non-Klee argument, line 334):
  `fourCutGlue_not_isKleeGraph_of_fourCycle`.
- Section 3 (4-cycle-free gluing non-Klee argument, line 370):
  `fourCutGlue_not_isKleeGraph_of_no_fourCycle`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

section FourCutNotKlee

variable {V : Type*}

private lemma fourCutGlue_exists_iso_kleeLadderGraph {G : SimpleGraph V}
    (htri : ∀ C : SimpleCycle G, C.length ≠ 3) {S : Set V} [Fintype S] (hS4 : 4 ≤ S.ncard)
    {a b c d : {x : V // x ∈ S}} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hKlee : IsKleeGraph (fourCutGlue G S a b c d)) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (φ : fourCutGlue G S a b c d ≃g kleeLadderGraph k),
      φ (Sum.inr false) = Sum.inr false ∧ φ (Sum.inr true) = Sum.inr true := by
  classical
  let H := fourCutGlue G S a b c d
  have hcard6 : 6 ≤ Fintype.card ({x : V // x ∈ S} ⊕ Bool) := by
    rw [fourCutGlue_card_eq S]; omega
  obtain ⟨h2le, _⟩ := hKlee.two_le_card_triangles_and_disjoint hcard6
  obtain ⟨T₁, T₂, hT₁, hT₂, hne12⟩ :=
    (Set.one_lt_ncard_iff (s := {T : SimpleCycle H | T.length = 3}) (Set.toFinite _)).mp
      (by exact Nat.lt_of_lt_of_le Nat.one_lt_two h2le)
  let A : Set ({x : V // x ∈ S} ⊕ Bool) := {Sum.inl a, Sum.inl b, Sum.inr false}
  let B : Set ({x : V // x ∈ S} ⊕ Bool) := {Sum.inl c, Sum.inl d, Sum.inr true}
  have htri_AB : ∀ T : SimpleCycle H, T.length = 3 → cycleVerts T = A ∨ cycleVerts T = B :=
    fun T hT ↦ (fourCutGlue_triangle_verts htri hac had hbc hbd hT).imp And.left And.left
  have hex_pair : ∃ Ta Tb : SimpleCycle H, Ta.length = 3 ∧ Tb.length = 3 ∧ Ta ≠ Tb ∧
      cycleVerts Ta = A ∧ cycleVerts Tb = B := by
    rcases htri_AB T₁ hT₁ with h1 | h1 <;> rcases htri_AB T₂ hT₂ with h2 | h2
    · exact (hne12 (cycle_ext_of_verts_eq_of_length_three hT₁ hT₂ (h1.trans h2.symm))).elim
    · exact ⟨T₁, T₂, hT₁, hT₂, hne12, h1, h2⟩
    · exact ⟨T₂, T₁, hT₂, hT₁, hne12.symm, h2, h1⟩
    · exact (hne12 (cycle_ext_of_verts_eq_of_length_three hT₁ hT₂ (h1.trans h2.symm))).elim
  obtain ⟨Ta, Tb, hTa, hTb, hneab, hTaV, hTbV⟩ := hex_pair
  have hset_eq : {T : SimpleCycle H | T.length = 3} = {Ta, Tb} := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (· ▸ hTa) (· ▸ hTb)⟩
    rcases htri_AB T hT with hV | hV
    · exact Or.inl (cycle_ext_of_verts_eq_of_length_three hT hTa (hV.trans hTaV.symm))
    · exact Or.inr (cycle_ext_of_verts_eq_of_length_three hT hTb (hV.trans hTbV.symm))
  have h2eq : {T : SimpleCycle H | T.length = 3}.ncard = 2 := by
    rw [hset_eq, Set.ncard_pair hneab]
  have hf_mem : Sum.inr false ∈ cycleVerts Ta := by rw [hTaV]; simp [A]
  have ht_mem : Sum.inr true ∈ cycleVerts Tb := by rw [hTbV]; simp [B]
  have hft : H.Adj (Sum.inr false) (Sum.inr true) :=
    (fourCutGlue_adj_inr_inr G S a b c d false true).mpr (by decide)
  exact hKlee.exists_iso_kleeLadderGraph_of_adj_two_triangles hcard6 h2eq hTa hTb hneab
    hf_mem ht_mem hft

private lemma fourCutGlue_iso_kleeLadder_inl_equiv {G : SimpleGraph V} {S : Set V}
    {a b c d : {x : V // x ∈ S}} {k : ℕ} (φ : fourCutGlue G S a b c d ≃g kleeLadderGraph k)
    (hfalse : φ (Sum.inr false) = Sum.inr false) (htrue : φ (Sum.inr true) = Sum.inr true) :
    ∃ eS : {x : V // x ∈ S} ≃ Fin 2 × Fin k,
      (∀ u : {x : V // x ∈ S}, φ (Sum.inl u) = Sum.inl (eS u)) ∧
      (∀ p : Fin 2 × Fin k, φ.symm (Sum.inl p) = Sum.inl (eS.symm p)) := by
  have hfwd : ∀ u : {x : V // x ∈ S}, ∃ p : Fin 2 × Fin k, φ (Sum.inl u) = Sum.inl p := fun u ↦ by
    cases h : φ (Sum.inl u) with
    | inl p => exact ⟨p, rfl⟩
    | inr b =>
      cases b
      · exact absurd (φ.injective (h.trans hfalse.symm)) (by simp)
      · exact absurd (φ.injective (h.trans htrue.symm)) (by simp)
  have hbwd : ∀ p : Fin 2 × Fin k, ∃ u : {x : V // x ∈ S}, φ.symm (Sum.inl p) = Sum.inl u :=
    fun p ↦ by
      cases h : φ.symm (Sum.inl p) with
      | inl u => exact ⟨u, rfl⟩
      | inr b =>
        cases b
        · have h1 := congrArg φ h; rw [φ.apply_symm_apply, hfalse] at h1; cases h1
        · have h1 := congrArg φ h; rw [φ.apply_symm_apply, htrue] at h1; cases h1
  choose f hf using hfwd
  choose g hg using hbwd
  let eS : {x : V // x ∈ S} ≃ Fin 2 × Fin k :=
    { toFun := f
      invFun := g
      left_inv := fun u ↦ by
        have h1 : (Sum.inl (g (f u)) : {x : V // x ∈ S} ⊕ Bool) = Sum.inl u := by
          rw [← hg (f u), ← hf u, φ.symm_apply_apply]
        exact Sum.inl.inj h1
      right_inv := fun p ↦ by
        have h1 : (Sum.inl (f (g p)) : (Fin 2 × Fin k) ⊕ Bool) = Sum.inl p := by
          rw [← hf (g p), ← hg p, φ.apply_symm_apply]
        exact Sum.inl.inj h1 }
  exact ⟨eS, hf, hg⟩

private lemma exists_fourCycle_of_four_adj {G : SimpleGraph V} {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄) (h41 : G.Adj x₄ x₁)
    (h13 : x₁ ≠ x₃) (h24 : x₂ ≠ x₄) :
    ∃ C : SimpleCycle G, C.length = 4 := by
  let w : G.Walk x₁ x₁ :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h41 Walk.nil)))
  have hw : w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [w], by simp [w, h12.ne.symm, h23.ne, h34.ne, h41.ne, h13.symm, h24]⟩
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h12.ne h1
      · exact h13 h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h13 h1
      · exact h41.ne h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h41.ne h1.symm
      · exact h24 h2
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h23.ne h1
      · exact h24 h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h24 h1
      · exact h12.ne h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h34.ne h1
      · exact h13 h1.symm
  exact ⟨SimpleCycle.ofWalk w hw, by simp [w]⟩

/-- For a finite cyclically 4-edge-connected cubic graph `G` on at least 8 vertices that is not a
ladder, Möbius ladder, or quasi-ladder, gluing across the 4-edge-cut separating a 4-cycle `C` from
its complement never yields a Klee-graph. -/
theorem fourCutGlue_not_isKleeGraph_of_fourCycle [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    (hnotL : ¬ IsLadder G) (hnotML : ¬ IsMobiusLadder G) (hnotQL : ¬ IsQuasiLadder G)
    {C : SimpleCycle G} [Fintype {x : V // x ∈ (cycleVerts C)ᶜ}] (hC : C.length = 4)
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}}
    (hv''_bij : Function.Bijective v'')
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {a b c d : {x : V // x ∈ (cycleVerts C)ᶜ}}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcov : ∀ u : {x : V // x ∈ (cycleVerts C)ᶜ},
      (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) :
    ¬ IsKleeGraph (fourCutGlue G (cycleVerts C)ᶜ a b c d) := by
  classical
  intro hKlee
  let S : Set V := (cycleVerts C)ᶜ
  have hS4 : 4 ≤ S.ncard := by
    have hsum := ncard_add_ncard_compl (cycleVerts C)
    have hCv : (cycleVerts C).ncard = 4 := by rw [card_verts_eq_length, hC]
    dsimp only [S]; omega
  have htri : ∀ T : SimpleCycle G, T.length ≠ 3 :=
    hG.no_triangle_of_isCyclicallyEdgeConnected_four (by omega) h4
  obtain ⟨k, hk, φ, hfalse, htrue⟩ :=
    fourCutGlue_exists_iso_kleeLadderGraph htri hS4 hac had hbc hbd hKlee
  obtain ⟨eS, _, heS_bwd⟩ := fourCutGlue_iso_kleeLadder_inl_equiv φ hfalse htrue
  have hinl_adj : ∀ p q : Fin 2 × Fin k,
      G.Adj (eS.symm p).1 (eS.symm q).1 ↔ (gridGraph k).Adj p q := fun p q ↦ by
    have h1 := φ.symm.map_adj_iff (v := Sum.inl p) (w := Sum.inl q)
    rw [heS_bwd p, heS_bwd q, fourCutGlue_adj_inl_inl, kleeLadderGraph_adj_inl_inl] at h1
    exact h1
  let corner : Fin 2 × Fin 2 → Fin 2 × Fin k := fun (r, c₀) ↦
    (r, if c₀ = 0 then ⟨0, by omega⟩ else ⟨k - 1, by omega⟩)
  have hcorner_inj : Function.Injective corner := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    have hr : r₁ = r₂ := congrArg Prod.fst h
    have hj : (corner (r₁, c₁)).2.1 = (corner (r₂, c₂)).2.1 :=
      congrArg (fun p : Fin 2 × Fin k ↦ p.2.1) h
    fin_cases c₁ <;> fin_cases c₂
    · exact Prod.ext hr rfl
    · simp [corner] at hj; omega
    · simp [corner] at hj; omega
    · exact Prod.ext hr rfl
  have hcorner_mem : ∀ rc : Fin 2 × Fin 2, ∃ i : Fin 4, eS.symm (corner rc) = v' i := by
    rintro ⟨r, c₀⟩
    rw [hcov]
    fin_cases c₀
    · have hadj' : (kleeLadderGraph k).Adj (Sum.inl (corner (r, 0))) (Sum.inr false) := by
        simp [corner]
      have hback := φ.symm.map_adj_iff.mpr hadj'
      rw [heS_bwd, show φ.symm (Sum.inr false) = Sum.inr false by rw [← hfalse]; simp] at hback
      rcases (fourCutGlue_adj_inl_false G S a b c d _).mp hback with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hadj' : (kleeLadderGraph k).Adj (Sum.inl (corner (r, 1))) (Sum.inr true) := by
        simp only [corner, Fin.isValue, one_ne_zero, ↓reduceIte, kleeLadderGraph_adj_inl_inr,
          reduceCtorEq, false_and, true_and, false_or]
        omega
      have hback := φ.symm.map_adj_iff.mpr hadj'
      rw [heS_bwd, show φ.symm (Sum.inr true) = Sum.inr true by rw [← htrue]; simp] at hback
      rcases (fourCutGlue_adj_inl_true G S a b c d _).mp hback with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  choose idx hidx using hcorner_mem
  have hidx_inj : Function.Injective idx := fun rc₁ rc₂ h ↦
    hcorner_inj (eS.symm.injective ((hidx rc₁).trans ((congrArg v' h).trans (hidx rc₂).symm)))
  have hidx_bij : Function.Bijective idx :=
    ⟨hidx_inj, (Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hidx_inj, by decide⟩ |>.2⟩
  let eC : Fin 2 × Fin 2 ≃ {x : V // x ∈ cycleVerts C} :=
    (Equiv.ofBijective idx hidx_bij).trans (Equiv.ofBijective v'' hv''_bij)
  let eSplit : V ≃ {x : V // x ∈ S} ⊕ {x : V // x ∈ cycleVerts C} :=
    { toFun := fun x ↦ if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, not_not.mp hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun y ↦ by
        rcases y with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have hxS : x ∉ S := fun h ↦ h hx
          simp [hxS] }
  let e : V ≃ (Fin 2 × Fin k) ⊕ (Fin 2 × Fin 2) := eSplit.trans (Equiv.sumCongr eS eC.symm)
  have he_inl : ∀ p : Fin 2 × Fin k, e.symm (Sum.inl p) = (eS.symm p).1 := fun _ ↦ rfl
  have he_inr : ∀ rc : Fin 2 × Fin 2, e.symm (Sum.inr rc) = (v'' (idx rc)).1 := fun _ ↦ rfl
  rcases isLadder_or_isMobiusLadder_or_isQuasiLadder_of_grid_plus_fourCycle hG hk e
      (fun p q ↦ by rw [he_inl, he_inl]; exact hinl_adj p q)
      (fun r ↦ by
        rw [he_inl, he_inr]
        have h1 : (eS.symm (r, ⟨0, by omega⟩)).1 = (v' (idx (r, 0))).1 :=
          congrArg Subtype.val (hidx (r, 0))
        rw [h1]; exact hadj (idx (r, 0)))
      (fun r ↦ by
        rw [he_inl, he_inr]
        have h1 : (eS.symm (r, ⟨k - 1, by omega⟩)).1 = (v' (idx (r, 1))).1 :=
          congrArg Subtype.val (hidx (r, 1))
        rw [h1]; exact hadj (idx (r, 1))) with hL | hML | hQL
  · exact hnotL hL
  · exact hnotML hML
  · exact hnotQL hQL

/-- If `G` has no 3-cycles or 4-cycles, and `S` is a finite vertex subset of size at least 4 with
boundary vertices `a, b, c, d ∈ S` satisfying `{a, b} ∩ {c, d} = ∅`, then `fourCutGlue G S a b c d`
is not a Klee-graph. -/
theorem fourCutGlue_not_isKleeGraph_of_no_fourCycle {G : SimpleGraph V}
    (htri : ∀ C : SimpleCycle G, C.length ≠ 3) (hc4 : ∀ C : SimpleCycle G, C.length ≠ 4)
    {S : Set V} [Fintype S] (hS4 : 4 ≤ S.ncard) {a b c d : {x : V // x ∈ S}}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ¬ IsKleeGraph (fourCutGlue G S a b c d) := by
  intro hKlee
  obtain ⟨k, hk, φ, hfalse, htrue⟩ :=
    fourCutGlue_exists_iso_kleeLadderGraph htri hS4 hac had hbc hbd hKlee
  obtain ⟨eS, _, heS_bwd⟩ := fourCutGlue_iso_kleeLadder_inl_equiv φ hfalse htrue
  have hinl_adj : ∀ p q : Fin 2 × Fin k,
      (gridGraph k).Adj p q → G.Adj (eS.symm p).1 (eS.symm q).1 := fun p q hpq ↦ by
    have h1 := φ.symm.map_adj_iff.mpr
      ((kleeLadderGraph_adj_inl_inl k p q).mpr hpq)
    rw [heS_bwd p, heS_bwd q, fourCutGlue_adj_inl_inl] at h1
    exact h1
  let p₁ : Fin 2 × Fin k := (0, ⟨0, by omega⟩)
  let p₂ : Fin 2 × Fin k := (1, ⟨0, by omega⟩)
  let p₃ : Fin 2 × Fin k := (1, ⟨1, by omega⟩)
  let p₄ : Fin 2 × Fin k := (0, ⟨1, by omega⟩)
  obtain ⟨C, hC4⟩ := exists_fourCycle_of_four_adj
    (hinl_adj p₁ p₂ (by simp [p₁, p₂, gridGraph_adj]))
    (hinl_adj p₂ p₃ (by simp [p₂, p₃, gridGraph_adj]))
    (hinl_adj p₃ p₄ (by simp [p₃, p₄, gridGraph_adj]))
    (hinl_adj p₄ p₁ (by simp [p₄, p₁, gridGraph_adj]))
    (fun h ↦ by
      have hp := eS.symm.injective (Subtype.ext h)
      exact absurd (congrArg Prod.fst hp) (by simp [p₁, p₃]))
    (fun h ↦ by
      have hp := eS.symm.injective (Subtype.ext h)
      exact absurd (congrArg Prod.fst hp) (by simp [p₂, p₄]))
  exact hc4 C hC4

end FourCutNotKlee

end Papers.arxiv_2309_06944
