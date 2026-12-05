module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A contraction-recursive
   algorithm for treewidth", arXiv:2307.01318, https://arxiv.org/abs/2307.01318. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2307_01318.SafeSeparators

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Edge Ordering, Almost-Clique Contraction, and Suppressed Edges (Sections 9–10)

This module formalizes Sections 9 and 10 (`main.tex:978-1036`) of Tamaki's paper, together with
the concrete counterexamples on `pawGraph : SimpleGraph (Fin 4)` and `completeGraph (Fin 3)` for
the literal source claims in Sections 8 and 9:

1. **Almost-clique contraction and counterexamples** (Section 9, `main.tex:978-995`):
   - `pawGraph : SimpleGraph (Fin 4)` with `pawGraph_treewidth` and
     `pawGraph_contractEdge_treewidth`.
   - Public disproofs `pawGraph_disproves_prop_almost_clique_contraction` and
     `completeGraph_fin3_disproves_prop_almost_clique_contraction` of the literal statement of
     Proposition 2 (`main.tex:987-992`), plus
     `pawGraph_disproves_safe_contractor_equality` for `main.tex:956-959`.
   - Three sharp repaired theorems: `treewidth_le_max_contractEdge_of_almostClique`,
     `treewidth_contractEdge_eq_of_almostClique_lt_treewidth`, and
     `treewidth_contractEdge_eq_of_almostClique_isMinimalSeparator`.
2. **Deficiency and edge values** (`main.tex:996-1010`):
   `deficiency`, `deficiency_eq_zero_iff`, `directedDeficiency`,
   `directedDeficiency_eq_zero_iff`, `edgeValue`, and `edgeValue_symm`.
3. **Suppressed edges** (Section 10, `main.tex:1012-1036`):
   `IsSuppressedEdge`, `suppressedContractor`, `isContractor_suppressedContractor`,
   `suppressedEdge_treewidth_le`, and `suppressedEdge_contractPMCs`.

## Main results

- `Papers.arxiv_2307_01318.pawGraph_disproves_prop_almost_clique_contraction`
- `Papers.arxiv_2307_01318.completeGraph_fin3_disproves_prop_almost_clique_contraction`
- `Papers.arxiv_2307_01318.pawGraph_disproves_safe_contractor_equality`
- `Papers.arxiv_2307_01318.treewidth_contractEdge_eq_of_almostClique_isMinimalSeparator`
- `Papers.arxiv_2307_01318.treewidth_le_max_contractEdge_of_almostClique`
- `Papers.arxiv_2307_01318.treewidth_contractEdge_eq_of_almostClique_lt_treewidth`
- `Papers.arxiv_2307_01318.directedDeficiency_eq_zero_iff`
- `Papers.arxiv_2307_01318.isContractor_suppressedContractor`
- `Papers.arxiv_2307_01318.suppressedEdge_treewidth_le`
- `Papers.arxiv_2307_01318.suppressedEdge_contractPMCs`
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Edge Ordering, Almost-Clique Contraction, and Counterexamples (Section 9) -/

section EdgeOrdering

variable {V : Type*}

/-- Helper isomorphism: when `G.Adj u v` and `G.IsClique (G.neighborSet v \ {u})`, contracting
edge `s(u, v)` is isomorphic to `(fillClique G (G.neighborSet v)).induce {v}ᶜ`. -/
private noncomputable def contractEdge_iso_fillClique_compl {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hcl : G.IsClique (G.neighborSet v \ {u})) :
    G.contractEdge s(u, v) ≃g (fillClique G (G.neighborSet v)).induce ({v}ᶜ : Set V) := by
  classical
  let e : Sym2 V := s(u, v)
  have huv_ne : u ≠ v := huv.ne
  have hmk : ∀ z : V, contractProj e z = ⟦z⟧ := fun _ ↦ rfl
  let toF : Quotient (edgeSetoid e) → ↥({v}ᶜ : Set V) :=
    Quotient.lift (fun x ↦ if hx : x = v then ⟨u, huv_ne⟩ else ⟨x, hx⟩) (by
      intro a b hab
      rcases hab with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [huv_ne]
        · simp [huv_ne])
  let invF : ↥({v}ᶜ : Set V) → Quotient (edgeSetoid e) := fun x ↦ ⟦x.1⟧
  have htoF_mk : ∀ z : V, toF ⟦z⟧ = if hz : z = v then ⟨u, huv_ne⟩ else ⟨z, hz⟩ := fun _ ↦ rfl
  have hlift_eq : ∀ z : V, (toF ⟦z⟧).1 = if z = v then u else z := fun z ↦ by
    rw [htoF_mk]; by_cases hzv : z = v <;> simp [hzv]
  refine
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun q ↦ by
            obtain ⟨x, rfl⟩ := Quotient.exists_rep q
            change invF (toF ⟦x⟧) = ⟦x⟧
            rw [htoF_mk]
            by_cases hxv : x = v
            · subst hxv
              simp only [↓reduceDIte, invF]
              exact Quotient.sound (Or.inr rfl)
            · simp only [hxv, ↓reduceDIte, invF]
          right_inv := fun ⟨x, hx⟩ ↦ by
            change toF ⟦x⟧ = ⟨x, hx⟩
            rw [htoF_mk]
            exact dite_eq_right_of_eq_false (eq_false hx) }
      map_rel_iff' := fun {a b} ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a
        obtain ⟨y, rfl⟩ := Quotient.exists_rep b
        change (fillClique G (G.neighborSet v)).Adj (toF ⟦x⟧).1 (toF ⟦y⟧).1 ↔
          (G.contractEdge e).Adj ⟦x⟧ ⟦y⟧
        rw [hlift_eq x, hlift_eq y, fillClique_adj_iff]
        have hproj_ne_iff : ∀ a' b' : V, (if a' = v then u else a') ≠ (if b' = v then u else b') ↔
            (⟦a'⟧ : Quotient (edgeSetoid e)) ≠ ⟦b'⟧ := by
          intro a' b'
          constructor
          · intro h hEq
            rcases Quotient.exact hEq with rfl | hpair
            · exact h rfl
            · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv_ne] at h
          · intro h hEq
            apply h
            by_cases ha' : a' = v <;> by_cases hb' : b' = v
            · subst ha' hb'; rfl
            · subst ha'; simp only [↓reduceIte, hb'] at hEq; subst hEq
              exact Quotient.sound (Or.inr Sym2.eq_swap)
            · subst hb'; simp only [↓reduceIte, ha'] at hEq; subst hEq
              exact Quotient.sound (Or.inr rfl)
            · simp only [ha', hb', ↓reduceIte] at hEq; subst hEq; rfl
        have hmk_if : ∀ z : V,
            (⟦if z = v then u else z⟧ : Quotient (edgeSetoid e)) = ⟦z⟧ := fun z ↦ by
          by_cases hzv : z = v
          · simp only [hzv, ↓reduceIte]; exact Quotient.sound (Or.inr rfl)
          · simp only [hzv, ↓reduceIte]
        have hmk_v : ∀ z : V, (if z = v then u else z) = u →
            (⟦v⟧ : Quotient (edgeSetoid e)) = ⟦z⟧ := fun z hzu ↦ by
          by_cases hzv : z = v
          · rw [hzv]
          · simp only [hzv, ↓reduceIte] at hzu; rw [hzu]; exact Quotient.sound (Or.inr Sym2.eq_swap)
        constructor
        · rintro (hG | ⟨hne, hxN, hyN⟩)
          · exact ⟨(hproj_ne_iff x y).mp hG.ne,
              (if x = v then u else x), (if y = v then u else y), hG, hmk_if x, hmk_if y⟩
          · have hne' := (hproj_ne_iff x y).mp hne
            by_cases hxu : (if x = v then u else x) = u
            · exact ⟨hne', v, (if y = v then u else y), hyN, hmk_v x hxu, hmk_if y⟩
            · by_cases hyu : (if y = v then u else y) = u
              · exact ⟨hne', (if x = v then u else x), v, hxN.symm, hmk_if x, hmk_v y hyu⟩
              · exact ⟨hne', (if x = v then u else x), (if y = v then u else y),
                  hcl ⟨hxN, hxu⟩ ⟨hyN, hyu⟩ hne, hmk_if x, hmk_if y⟩
        · rintro ⟨hne', a', b', hab', ha', hb'⟩
          have hne := (hproj_ne_iff x y).mpr hne'
          have ha_eq : (if a' = v then u else a') = (if x = v then u else x) := by
            by_contra hdiff
            exact ((hproj_ne_iff a' x).mp hdiff) ha'
          have hb_eq : (if b' = v then u else b') = (if y = v then u else y) := by
            by_contra hdiff
            exact ((hproj_ne_iff b' y).mp hdiff) hb'
          rw [← ha_eq, ← hb_eq] at hne ⊢
          by_cases hav : a' = v
          · have hbv : b' ≠ v := fun h ↦ hab'.ne (hav.trans h.symm)
            simp only [hav, hbv, ↓reduceIte] at hne ⊢
            exact Or.inr ⟨hne, huv.symm, hav ▸ hab'⟩
          · by_cases hbv : b' = v
            · simp only [hav, hbv, ↓reduceIte] at hne ⊢
              exact Or.inr ⟨hne, hbv ▸ hab'.symm, huv.symm⟩
            · simp only [hav, hbv, ↓reduceIte]
              exact Or.inl hab' }

/-- The 4-vertex **paw graph** (`K_3` on `{0, 1, 2}` plus pendant edge `0 ~ 3`), a connected
non-complete graph of treewidth `2` whose contraction along `s(0, 1)` is isomorphic to `P_3`
(treewidth `1`). -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
    h.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩)
      (fun h' ↦ h'.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- `pawGraph` has treewidth `2`. -/
theorem pawGraph_treewidth : pawGraph.treewidth = 2 := by
  have hle : pawGraph.treewidth ≤ 2 := by
    let T : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    let bag : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then {0, 1, 2} else {0, 3}
    have hT : T.IsTree := by
      have hconn : T.Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
        by_cases h : a = b
        · subst h; exact .refl _
        · exact Adj.reachable h
      refine ⟨hconn, fun u c hc ↦ ?_⟩
      have h3 := hc.three_le_length
      have h01 := hc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 1 ≤ c.length - 1)
      have h02 := hc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 2 ≤ c.length - 1)
      have h12 := hc.getVert_injOn' (by omega : 1 ≤ c.length - 1) (by omega : 2 ≤ c.length - 1)
      have ha : c.getVert 0 ≠ c.getVert 1 := fun h ↦ by have := h01 h; omega
      have hb : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by have := h02 h; omega
      have hd : c.getVert 1 ≠ c.getVert 2 := fun h ↦ by have := h12 h; omega
      have h0 := (c.getVert 0).isLt
      have h1 := (c.getVert 1).isLt
      have h2 := (c.getVert 2).isLt
      omega
    have hTD : pawGraph.IsTreeDecomposition T bag := by
      refine ⟨hT, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        fin_cases v
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨1, by simp [bag]⟩
      · intro u v huv
        rcases huv with ⟨-, ⟨hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨0, by fin_cases u <;> simp_all [bag], by fin_cases v <;> simp_all [bag]⟩
        · exact ⟨1, by simp [bag], by simp [bag]⟩
        · exact ⟨1, by simp [bag], by simp [bag]⟩
      · intro v ⟨a, ha⟩ ⟨b, hb⟩
        by_cases hab : a = b
        · subst hab; exact .refl _
        · exact Adj.reachable (G := T.induce {i | v ∈ bag i}) hab
    refine pawGraph.treewidth_le_iff.mpr ⟨2, T, bag, hTD, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
    fin_cases i
    · change (bag 0).ncard ≤ 2 + 1
      have hbag0 : bag 0 = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; simp [bag]
      rw [hbag0, Set.ncard_coe_finset]
      decide
    · change (bag 1).ncard ≤ 2 + 1
      have hbag1 : bag 1 = (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; simp [bag]
      rw [hbag1, Set.ncard_coe_finset]
      decide
  have hge : 2 ≤ pawGraph.treewidth := by
    have hK3 : IsMinor (completeGraph (Fin 3)) pawGraph := by
      let B : Fin 3 → Set (Fin 4) := fun i ↦ {⟨i.val, by omega⟩}
      refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr
        ⟨fun i ↦ ⟨_, rfl⟩,
         fun i ↦ by rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨_, rfl⟩⟩⟩,
         fun i j hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Fin.ext (by
           have := congrArg Fin.val (h1.symm.trans h2); simpa using this)),
         fun i j hne ↦ ⟨⟨i.val, by omega⟩, rfl, ⟨j.val, by omega⟩, rfl,
           ⟨fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)),
             Or.inl ⟨by change i.val ≤ 2; have := i.isLt; omega,
               by change j.val ≤ 2; have := j.isLt; omega⟩⟩⟩⟩⟩
    have hle' := hK3.treewidth_le
    rw [treewidth_completeGraph_fin] at hle'
    exact hle'
  omega

/-- Helper isomorphism: removing vertex `1` from `fillClique pawGraph (pawGraph.neighborSet 1)`
yields a graph isomorphic to `pathGraph 3`. -/
private def pawGraph_fill_compl_iso_path3 :
    (fillClique pawGraph (pawGraph.neighborSet 1)).induce ({(1 : Fin 4)}ᶜ : Set (Fin 4)) ≃g
      pathGraph 3 :=
  { toEquiv :=
      { toFun := fun ⟨x, hx⟩ ↦
          match x with
          | ⟨0, _⟩ => 1
          | ⟨1, _⟩ => absurd rfl hx
          | ⟨2, _⟩ => 0
          | ⟨3, _⟩ => 2
        invFun := fun i ↦
          match i with
          | ⟨0, _⟩ => ⟨2, by decide⟩
          | ⟨1, _⟩ => ⟨0, by decide⟩
          | ⟨2, _⟩ => ⟨3, by decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> [rfl; exact (hx rfl).elim; rfl; rfl]
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    map_rel_iff' := fun {a b} ↦ by
      rcases a with ⟨u, hu⟩; rcases b with ⟨v, hv⟩
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact (hu rfl).elim
        | exact (hv rfl).elim
        | (simp [pathGraph_adj, fillClique_adj_iff, pawGraph]) }

/-- Contracting edge `s(0, 1)` in `pawGraph` yields a graph isomorphic to `pathGraph 3`, hence of
treewidth `1`. -/
theorem pawGraph_contractEdge_treewidth :
    (pawGraph.contractEdge s((0 : Fin 4), 1)).treewidth = 1 := by
  have h01 : pawGraph.Adj 0 1 := ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hN1 : pawGraph.neighborSet 1 = ({0, 2} : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [pawGraph]
  have hcl : pawGraph.IsClique (pawGraph.neighborSet 1 \ {0}) := by
    rw [hN1]
    intro a ha b hb hne
    have ha2 : a = 2 := by
      rcases ha.1 with rfl | rfl
      · exact (ha.2 rfl).elim
      · rfl
    have hb2 : b = 2 := by
      rcases hb.1 with rfl | rfl
      · exact (hb.2 rfl).elim
      · rfl
    exact (hne (ha2.trans hb2.symm)).elim
  have hiso : pawGraph.contractEdge s((0 : Fin 4), 1) ≃g pathGraph 3 :=
    (contractEdge_iso_fillClique_compl h01 hcl).trans pawGraph_fill_compl_iso_path3
  rw [hiso.treewidth_eq, treewidth_pathGraph_three]

/-- **Disproof of literal Proposition 2 (`main.tex:987-992`) on a
connected non-complete graph**: on `pawGraph : SimpleGraph (Fin 4)`, edge `e = s(0, 1)` has
`S = N(1) = {0, 2}`, which is a vertex separator of `pawGraph` with `S \ {0} = {2}` a clique, yet
`tw(pawGraph / e) = 1 ≠ 2 = tw(pawGraph)`. -/
theorem pawGraph_disproves_prop_almost_clique_contraction :
    pawGraph.Connected ∧ pawGraph ≠ ⊤ ∧
      pawGraph.Adj 0 1 ∧
      pawGraph.IsVertexSep 1 3 (pawGraph.neighborSet 1) ∧
      pawGraph.IsClique (pawGraph.neighborSet 1 \ {0}) ∧
      (pawGraph.contractEdge s((0 : Fin 4), 1)).treewidth ≠ pawGraph.treewidth := by
  have hconn : pawGraph.Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
    have hto0 : ∀ x : Fin 4, pawGraph.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact .refl _
      · exact Adj.reachable ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
      · exact Adj.reachable ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
      · exact Adj.reachable ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    exact (hto0 a).trans (hto0 b).symm
  have hne_top : pawGraph ≠ ⊤ := fun h ↦ by
    have : pawGraph.Adj 1 3 := by rw [h, top_adj]; decide
    simp [pawGraph] at this
  have h01 : pawGraph.Adj 0 1 := ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hN1 : pawGraph.neighborSet 1 = ({0, 2} : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [pawGraph]
  have hsep : pawGraph.IsVertexSep 1 3 (pawGraph.neighborSet 1) := by
    rw [hN1]
    refine isVertexSep_iff.mpr ⟨by simp, by simp, fun p ↦ ?_⟩
    cases p with
    | @cons _ w _ h1w _ =>
      have hw : w ∈ ({0, 2} : Set (Fin 4)) := by fin_cases w <;> simp_all [pawGraph]
      exact ⟨w, by simp, hw⟩
  have hcl : pawGraph.IsClique (pawGraph.neighborSet 1 \ {0}) := by
    rw [hN1]
    intro a ha b hb hne
    have ha2 : a = 2 := by
      rcases ha.1 with rfl | rfl
      · exact (ha.2 rfl).elim
      · rfl
    have hb2 : b = 2 := by
      rcases hb.1 with rfl | rfl
      · exact (hb.2 rfl).elim
      · rfl
    exact (hne (ha2.trans hb2.symm)).elim
  refine ⟨hconn, hne_top, h01, hsep, hcl, ?_⟩
  rw [pawGraph_contractEdge_treewidth, pawGraph_treewidth]; decide

/-- **Disproof of literal Proposition 2 (`main.tex:987-992`) on `K_3`**:
`S = N_{K_3}(1) = {0, 2}` has `S \ {0}` a clique, yet `tw(K_3 / s(0, 1)) = 1 ≠ 2 = tw(K_3)`. -/
theorem completeGraph_fin3_disproves_prop_almost_clique_contraction :
    let G := completeGraph (Fin 3)
    G.Adj 0 1 ∧ G.IsClique (G.neighborSet 1 \ {0}) ∧
      (G.contractEdge s((0 : Fin 3), 1)).treewidth ≠ G.treewidth := by
  let G := completeGraph (Fin 3)
  have h01 : G.Adj 0 1 := by decide
  have hcl : G.IsClique (G.neighborSet 1 \ {0}) := fun _ _ _ _ hne ↦ hne
  have htwG : G.treewidth = 2 := by simp [G, treewidth_completeGraph_fin]
  have htwC : (G.contractEdge s((0 : Fin 3), 1)).treewidth ≤ 1 := by
    have hcard : Nat.card (Quotient (edgeSetoid s((0 : Fin 3), 1))) + 1 = Nat.card (Fin 3) :=
      h01.natCard_quotient_edgeSetoid_add_one
    have hle := (G.contractEdge s((0 : Fin 3), 1)).treewidth_le_natCard_sub_one
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  refine ⟨h01, hcl, ?_⟩
  change (G.contractEdge s((0 : Fin 3), 1)).treewidth ≠ G.treewidth
  omega

/-- **Disproof of literal safe-contractor equality `tw(G / γ') = tw(G)`**
(`main.tex:956-959`): on `pawGraph`, with `C = {1}`, `S = N(C) = {0, 2}`, `lb = 2 = tw(pawGraph)`,
and the rooted contractor `γ` on `C ∪ S` contracting `1` into `0`, all hypotheses of Theorem 1 (2)
hold, yet `tw(pawGraph / γ') = 1 ≠ 2 = tw(pawGraph)`. -/
theorem pawGraph_disproves_safe_contractor_equality :
    ∃ (C : Set (Fin 4)) (W : Type) (_ : Finite W)
      (γ : ↥(C ∪ openNeighborhood pawGraph C) → W)
      (hroot : IsRootedContractorOn (pawGraph.induce (C ∪ openNeighborhood pawGraph C))
        (Subtype.val ⁻¹' openNeighborhood pawGraph C) γ),
      (pawGraph.induce C).Connected ∧
      ((fillClique pawGraph (openNeighborhood pawGraph C)).induce
        (C ∪ openNeighborhood pawGraph C)).treewidth ≤ pawGraph.treewidth ∧
      contractGraph (pawGraph.induce (C ∪ openNeighborhood pawGraph C)) γ = ⊤ ∧
      (contractGraph pawGraph (safeContractorMap hroot)).treewidth ≠ pawGraph.treewidth := by
  let C : Set (Fin 4) := {1}
  have hS : openNeighborhood pawGraph C = pawGraph.neighborSet 1 :=
    openNeighborhood_singleton pawGraph 1
  have hS_eq : openNeighborhood pawGraph C = ({0, 2} : Set (Fin 4)) := by
    rw [hS]; ext x; fin_cases x <;> simp [pawGraph]
  have h0S : (0 : Fin 4) ∈ openNeighborhood pawGraph C := by rw [hS_eq]; simp
  have h2S : (2 : Fin 4) ∈ openNeighborhood pawGraph C := by rw [hS_eq]; simp
  have h10 : pawGraph.Adj 1 0 := ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have h02 : pawGraph.Adj 0 2 := ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hCconn : (pawGraph.induce C).Connected := by
    rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨1, rfl⟩⟩⟩
  let γ : ↥(C ∪ openNeighborhood pawGraph C) → Fin 2 := fun x ↦ if x.1 = 2 then 1 else 0
  have hroot : IsRootedContractorOn (pawGraph.induce (C ∪ openNeighborhood pawGraph C))
      (Subtype.val ⁻¹' openNeighborhood pawGraph C) γ := by
    refine isRootedContractorOn_iff.mpr ⟨isContractor_iff.mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun w ↦ ?_⟩
    · fin_cases w
      · exact ⟨⟨0, Or.inr h0S⟩, by simp [γ]⟩
      · exact ⟨⟨2, Or.inr h2S⟩, by simp [γ]⟩
    · fin_cases w
      · rw [connected_iff]
        have h0in : (⟨0, Or.inr h0S⟩ : ↥(C ∪ openNeighborhood pawGraph C)) ∈
            γ ⁻¹' {0} := by simp [γ]
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨⟨0, Or.inr h0S⟩, h0in⟩⟩⟩
        have hto0 : ∀ x : ↥(γ ⁻¹' ({0} : Set (Fin 2))),
            ((pawGraph.induce (C ∪ openNeighborhood pawGraph C)).induce (γ ⁻¹' {0})).Reachable x
              ⟨⟨0, Or.inr h0S⟩, h0in⟩ := by
          rintro ⟨⟨u, hu⟩, hγu⟩
          fin_cases u
          · exact .refl _
          · exact Adj.reachable
              (G := (pawGraph.induce (C ∪ openNeighborhood pawGraph C)).induce (γ ⁻¹' {0})) h10
          · simp [γ] at hγu
          · simp [C, hS_eq] at hu
        exact (hto0 ⟨a, ha⟩).trans (hto0 ⟨b, hb⟩).symm
      · rw [connected_iff]
        have h2in : (⟨2, Or.inr h2S⟩ : ↥(C ∪ openNeighborhood pawGraph C)) ∈
            γ ⁻¹' {1} := by simp [γ]
        refine ⟨fun ⟨⟨a, ha⟩, hγa⟩ ⟨⟨b, hb⟩, hγb⟩ ↦ ?_, ⟨⟨⟨2, Or.inr h2S⟩, h2in⟩⟩⟩
        have ha2 : a = 2 := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, γ] at hγa
          fin_cases a <;> simp at hγa ⊢
        have hb2 : b = 2 := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, γ] at hγb
          fin_cases b <;> simp at hγb ⊢
        have hEq : (⟨⟨a, ha⟩, hγa⟩ : ↥(γ ⁻¹' ({1} : Set (Fin 2)))) = ⟨⟨b, hb⟩, hγb⟩ :=
          Subtype.ext (Subtype.ext (ha2.trans hb2.symm))
        rw [hEq]
    · fin_cases w
      · refine ⟨⟨0, Or.inr h0S⟩, ⟨by simp [γ], h0S⟩, ?_⟩
        rintro ⟨u, _⟩ ⟨hγu, huS⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, γ] at hγu
        change u ∈ openNeighborhood pawGraph C at huS
        rw [hS_eq] at huS
        apply Subtype.ext
        fin_cases u <;> simp at hγu huS ⊢
      · refine ⟨⟨2, Or.inr h2S⟩, ⟨by simp [γ], h2S⟩, ?_⟩
        rintro ⟨u, _⟩ ⟨hγu, huS⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, γ] at hγu
        change u ∈ openNeighborhood pawGraph C at huS
        rw [hS_eq] at huS
        apply Subtype.ext
        fin_cases u <;> simp at hγu huS ⊢
  have htop : contractGraph (pawGraph.induce (C ∪ openNeighborhood pawGraph C)) γ = ⊤ := by
    ext x y
    rw [contractGraph_adj_iff, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · exact ⟨⟨0, Or.inr h0S⟩, ⟨2, Or.inr h2S⟩, h02, by simp [γ], by simp [γ]⟩
    · exact ⟨⟨2, Or.inr h2S⟩, ⟨0, Or.inr h0S⟩, h02.symm, by simp [γ], by simp [γ]⟩
    · exact (hne rfl).elim
  have htwCS : ((fillClique pawGraph (openNeighborhood pawGraph C)).induce
      (C ∪ openNeighborhood pawGraph C)).treewidth ≤ pawGraph.treewidth := by
    rw [pawGraph_treewidth]
    have hcard : Nat.card ↥(C ∪ openNeighborhood pawGraph C) ≤ 3 := by
      rw [Nat.card_coe_set_eq]
      have hU : C ∪ openNeighborhood pawGraph C = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; fin_cases x <;> simp [C, hS_eq]
      rw [hU, Set.ncard_coe_finset]; decide
    have hle := ((fillClique pawGraph (openNeighborhood pawGraph C)).induce
      (C ∪ openNeighborhood pawGraph C)).treewidth_le_natCard_sub_one
    omega
  have hcon_eq : (contractGraph pawGraph (safeContractorMap hroot)).treewidth = 1 := by
    rw [(safeContractorMap_spec hroot htop).2, hS,
      pawGraph_fill_compl_iso_path3.treewidth_eq, treewidth_pathGraph_three]
  refine ⟨C, Fin 2, inferInstance, γ, hroot, hCconn, htwCS, htop, ?_⟩
  rw [hcon_eq, pawGraph_treewidth]; decide

/-- **Sharp repair (iii) for `prop:almost_clique_contraction` (`main.tex:987-992`)**:
unconditional treewidth sandwich for contracting an edge `s(u, v)` whose neighborhood
`S = N_G(v)` satisfies `S \ {u}` is a clique:
`tw(G / s(u, v)) ≤ tw(G) ≤ max tw(G / s(u, v)) |N_G(v)|`. -/
theorem treewidth_le_max_contractEdge_of_almostClique [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hcl : G.IsClique (G.neighborSet v \ {u})) :
    (G.contractEdge s(u, v)).treewidth ≤ G.treewidth ∧
      G.treewidth ≤ max (G.contractEdge s(u, v)).treewidth (G.neighborSet v).ncard := by
  let S := G.neighborSet v
  have hlow : (G.contractEdge s(u, v)).treewidth ≤ G.treewidth :=
    (IsContractionOf.of_contractEdge (G.mem_edgeSet.mpr huv)).treewidth_le
  refine ⟨hlow, (treewidth_le_fillClique G S).trans ?_⟩
  let F := fillClique G S
  have hAB : Disjoint ({v} : Set V) (({v} ∪ S)ᶜ) :=
    Set.disjoint_right.mpr fun _ h1 h2 ↦ h1 (Or.inl h2)
  have hcov : ({v} : Set V) ∪ ({v} ∪ S)ᶜ ∪ S = Set.univ := by
    ext x; by_cases hxv : x = v <;> by_cases hxS : x ∈ S <;> simp [hxv, hxS]
  have hanti : IsAntiCompleteBetween F {v} ({v} ∪ S)ᶜ :=
    isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ by
      rw [Set.mem_singleton_iff] at ha; subst ha
      rcases fillClique_adj_iff.mp hab with hG | ⟨_, hvS, _⟩
      · exact hb (Or.inr hG)
      · exact hvS.ne rfl
  have htw := treewidth_of_clique_sep hAB hcov hanti (isClique_fillClique G S)
  have hEqB : (({v} : Set V) ∪ S)ᶜ ∪ S = ({v} : Set V)ᶜ := by
    ext x
    by_cases hxv : x = v
    · subst hxv; simp [S]
    · simp only [hxv, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, not_or,
        not_false_eq_true, true_and, iff_true]
      exact (Classical.em (x ∈ S)).symm
  have heB : F.induce ((({v} : Set V) ∪ S)ᶜ ∪ S) ≃g F.induce ({v}ᶜ : Set V) :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hEqB ▸ hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, hEqB.symm ▸ hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  rw [htw, heB.treewidth_eq, ← (contractEdge_iso_fillClique_compl huv hcl).treewidth_eq, max_comm]
  refine max_le_max_left _ ?_
  have hcard : Nat.card ↥(({v} : Set V) ∪ S) = S.ncard + 1 := by
    rw [Nat.card_coe_set_eq, ← Set.insert_eq,
      Set.ncard_insert_of_notMem (G.loopless.irrefl v) (Set.toFinite S)]
  have hle := (F.induce (({v} : Set V) ∪ S)).treewidth_le_natCard_sub_one
  change (F.induce (({v} : Set V) ∪ S)).treewidth ≤ S.ncard
  omega

/-- **Sharp repair (ii) for `prop:almost_clique_contraction` (`main.tex:987-992`)**:
if `|N_G(v)| < tw(G)` and `N_G(v) \ {u}` is a clique, then `tw(G / s(u, v)) = tw(G)`. -/
theorem treewidth_contractEdge_eq_of_almostClique_lt_treewidth [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hcl : G.IsClique (G.neighborSet v \ {u}))
    (hlt : (G.neighborSet v).ncard < G.treewidth) :
    (G.contractEdge s(u, v)).treewidth = G.treewidth := by
  obtain ⟨h1, h2⟩ := treewidth_le_max_contractEdge_of_almostClique huv hcl
  omega

/-- **Sharp repair (i) for `prop:almost_clique_contraction` (`main.tex:987-992`)** (the exact
corollary of `thm:safe` (1) matching `main.tex:985`): if `G.Adj u v`, `S = N_G(v)` is a minimal
separator of `G`, and `S \ {u}` is a clique of `G`, then `tw(G / s(u, v)) = tw(G)`. -/
theorem treewidth_contractEdge_eq_of_almostClique_isMinimalSeparator [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hSmin : IsMinimalSeparator G (G.neighborSet v))
    (hcl : G.IsClique (G.neighborSet v \ {u})) :
    (G.contractEdge s(u, v)).treewidth = G.treewidth := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := G.neighborSet v
  have hv_comp : IsFullComponentOf G S {v} := by
    refine isFullComponentOf_iff.mpr ⟨?_, openNeighborhood_singleton G v⟩
    dsimp only [S]
    rw [← openNeighborhood_singleton G v]
    refine isConnectedComponentOf_compl_openNeighborhood ?_
    rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩
  obtain ⟨D, hDfull, hvD_disj⟩ : ∃ D : Set V, IsFullComponentOf G S D ∧ Disjoint {v} D := by
    obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hSmin
    rcases hv_comp.isConnectedComponentOf.eq_or_disjoint hC₁.isConnectedComponentOf with rfl | hd
    · exact ⟨C₂, hC₂, hdisj⟩
    · exact ⟨C₁, hC₁, hd⟩
  have hS_le : (G.neighborSet v).ncard ≤ (G.contractEdge s(u, v)).treewidth := by
    rw [(contractEdge_iso_fillClique_compl huv hcl).treewidth_eq]
    let F' := (fillClique G S).induce ({v}ᶜ : Set V)
    let K := Option S
    let B : K → Set ↥({v}ᶜ : Set V) := fun x ↦
      match x with
      | none => Subtype.val ⁻¹' D
      | some s => {⟨s.1, (G.ne_of_adj s.2).symm⟩}
    have hDsub : D ⊆ ({v} : Set V)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hvD_disj.symm
    have hM : IsMinorModel (⊤ : SimpleGraph K) F' B := by
      refine (isMinorModel_iff _ _ _).mpr ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hne ↦ ?_,
        fun x y hne ↦ ?_⟩
      · rcases x with _ | s
        · obtain ⟨d, hd⟩ := hDfull.nonempty; exact ⟨⟨d, hDsub hd⟩, hd⟩
        · exact ⟨_, rfl⟩
      · rcases x with _ | s
        · let eD : G.induce D ≃g F'.induce (Subtype.val ⁻¹' D) :=
            { toEquiv :=
                { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hDsub hx⟩, hx⟩
                  invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
                  left_inv := fun ⟨_, _⟩ ↦ rfl
                  right_inv := fun ⟨_, _⟩ ↦ rfl }
              map_rel_iff' := fun {a b} ↦ by
                change (fillClique G S).Adj a.1 b.1 ↔ G.Adj a.1 b.1
                rw [fillClique_adj_iff]
                exact ⟨fun h ↦ h.resolve_right fun ⟨_, haS, _⟩ ↦
                  hDfull.disjoint_sep.le_bot ⟨a.2, haS⟩, Or.inl⟩ }
          exact eD.connected_iff.mp hDfull.isConnectedComponentOf.connected
        · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨_, rfl⟩⟩⟩
      · refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
        rcases x with _ | s₁ <;> rcases y with _ | s₂
        · exact hne rfl
        · rw [Set.mem_singleton_iff] at hzy
          have : s₂.1 ∈ D := by rw [hzy] at hzx; exact hzx
          exact hDfull.disjoint_sep.le_bot ⟨this, s₂.2⟩
        · rw [Set.mem_singleton_iff] at hzx
          have : s₁.1 ∈ D := by rw [hzx] at hzy; exact hzy
          exact hDfull.disjoint_sep.le_bot ⟨this, s₁.2⟩
        · rw [Set.mem_singleton_iff] at hzx hzy
          exact hne (congrArg some (Subtype.ext
            (congrArg (fun z : ↥({v}ᶜ : Set V) ↦ z.1) (hzx.symm.trans hzy))))
      · rcases x with _ | s₁ <;> rcases y with _ | s₂
        · exact (hne rfl).elim
        · obtain ⟨_, d, hdD, hds⟩ :=
            mem_openNeighborhood_iff.mp (hDfull.openNeighborhood_eq.symm.subset s₂.2)
          exact ⟨⟨d, hDsub hdD⟩, hdD, ⟨s₂.1, (G.ne_of_adj s₂.2).symm⟩, rfl,
            fillClique_adj_iff.mpr (Or.inl hds)⟩
        · obtain ⟨_, d, hdD, hds⟩ :=
            mem_openNeighborhood_iff.mp (hDfull.openNeighborhood_eq.symm.subset s₁.2)
          exact ⟨⟨s₁.1, (G.ne_of_adj s₁.2).symm⟩, rfl, ⟨d, hDsub hdD⟩, hdD,
            fillClique_adj_iff.mpr (Or.inl hds.symm)⟩
        · have hne' : s₁.1 ≠ s₂.1 := fun h ↦ hne (congrArg some (Subtype.ext h))
          exact ⟨⟨s₁.1, (G.ne_of_adj s₁.2).symm⟩, rfl,
            ⟨s₂.1, (G.ne_of_adj s₂.2).symm⟩, rfl,
            fillClique_adj_iff.mpr (Or.inr ⟨hne', s₁.2, s₂.2⟩)⟩
    have hle := ((isMinor_iff _ _).mpr ⟨B, hM⟩).treewidth_le
    rw [treewidth_top, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq] at hle
    change S.ncard ≤ F'.treewidth
    omega
  obtain ⟨h1, h2⟩ := treewidth_le_max_contractEdge_of_almostClique huv hcl
  omega

/-- The **deficiency** `defic(H)` of a graph `H` is the number of edges in its complement
`Hᶜ` (`main.tex:997-998`). -/
noncomputable def deficiency (H : SimpleGraph V) : ℕ :=
  Hᶜ.edgeSet.ncard

/-- A finite graph has deficiency `0` iff it is complete (`H = ⊤`). -/
theorem deficiency_eq_zero_iff [Finite V] {H : SimpleGraph V} :
    deficiency H = 0 ↔ H = ⊤ := by
  unfold deficiency
  rw [Set.ncard_eq_zero (Set.toFinite _), edgeSet_eq_empty]
  constructor
  · intro h; rw [← compl_compl H, h, compl_bot]
  · intro h; rw [h, compl_top]

/-- The **directed deficiency** `defic_G(u, v) = defic(G[N_G(v) ∪ {v}] / {u, v})` for adjacent
vertices `u, v` of `G` (`main.tex:999-1001`). -/
noncomputable def directedDeficiency (G : SimpleGraph V) (u v : V)
    (huv : G.Adj u v) : ℕ :=
  let U : Set V := insert v (G.neighborSet v)
  deficiency ((G.induce U).contractEdge s(⟨u, Or.inr huv.symm⟩, ⟨v, Or.inl rfl⟩))

/-- `directedDeficiency G u v huv = 0` holds iff `N_G(v) \ {u}` is a clique of `G`
(`main.tex:1002-1004`). -/
theorem directedDeficiency_eq_zero_iff [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    directedDeficiency G u v huv = 0 ↔ G.IsClique (G.neighborSet v \ {u}) := by
  unfold directedDeficiency
  rw [deficiency_eq_zero_iff]
  let U : Set V := insert v (G.neighborSet v)
  let u' : U := ⟨u, Or.inr huv.symm⟩
  let v' : U := ⟨v, Or.inl rfl⟩
  let e : Sym2 U := s(u', v')
  have hu'v' : u' ≠ v' := Subtype.coe_ne_coe.mp huv.ne
  constructor
  · intro htop a ha b hb hne
    let a' : U := ⟨a, Or.inr ha.1⟩
    let b' : U := ⟨b, Or.inr hb.1⟩
    have hq_ne : contractProj e a' ≠ contractProj e b' := fun hEq ↦ by
      rcases Quotient.exact hEq with h1 | hpair
      · exact hne (congrArg Subtype.val h1)
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha.2 (congrArg Subtype.val h1)
        · exact hb.2 (congrArg Subtype.val h2)
    have hadj : ((G.induce U).contractEdge e).Adj (contractProj e a') (contractProj e b') := by
      rw [htop, top_adj]; exact hq_ne
    obtain ⟨_, x, y, hxy, hx, hy⟩ := hadj
    have hxa : x = a' := by
      rcases Quotient.exact hx with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · have hav : a = v := congrArg Subtype.val h2
          exact absurd (hav ▸ ha.1) (G.loopless.irrefl v)
        · exact absurd (congrArg Subtype.val h2) ha.2
    have hyb : y = b' := by
      rcases Quotient.exact hy with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · have hbv : b = v := congrArg Subtype.val h2
          exact absurd (hbv ▸ hb.1) (G.loopless.irrefl v)
        · exact absurd (congrArg Subtype.val h2) hb.2
    subst hxa hyb; exact hxy
  · intro hcl
    ext q₁ q₂
    rw [top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    have hne_xy : x ≠ y := fun h ↦ hne (congrArg (contractProj e) h)
    by_cases hx : x = u' ∨ x = v'
    · have hy_ne_u : y ≠ u' := fun h ↦ hne (by
        rcases hx with rfl | rfl <;> [exact congrArg _ h.symm;
          exact h ▸ Quotient.sound (Or.inr Sym2.eq_swap)])
      have hy_ne_v : y ≠ v' := fun h ↦ hne (by
        rcases hx with rfl | rfl <;> [exact h ▸ Quotient.sound (Or.inr rfl);
          exact congrArg _ h.symm])
      have hyN : y.1 ∈ G.neighborSet v := y.2.resolve_left fun h ↦ hy_ne_v (Subtype.ext h)
      exact ⟨v', y, hyN,
        by rcases hx with rfl | rfl <;> [exact Quotient.sound (Or.inr Sym2.eq_swap); rfl], rfl⟩
    · push Not at hx
      by_cases hy : y = u' ∨ y = v'
      · have hxN : x.1 ∈ G.neighborSet v := x.2.resolve_left fun h ↦ hx.2 (Subtype.ext h)
        exact ⟨x, v', hxN.symm, rfl,
          by rcases hy with rfl | rfl <;> [exact Quotient.sound (Or.inr Sym2.eq_swap); rfl]⟩
      · push Not at hy
        have hxN : x.1 ∈ G.neighborSet v := x.2.resolve_left fun h ↦ hx.2 (Subtype.ext h)
        have hyN : y.1 ∈ G.neighborSet v := y.2.resolve_left fun h ↦ hy.2 (Subtype.ext h)
        exact ⟨x, y, hcl ⟨hxN, fun h ↦ hx.1 (Subtype.ext h)⟩ ⟨hyN, fun h ↦ hy.1 (Subtype.ext h)⟩
          (Subtype.coe_ne_coe.mpr hne_xy), rfl, rfl⟩

/-- The **edge value** `min (defic_G(u, v) / |N_G(v)|) (defic_G(v, u) / |N_G(u)|)` used to sort
candidate contraction edges in non-decreasing order (`main.tex:1008-1010`). -/
noncomputable def edgeValue (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) : ℚ :=
  min ((directedDeficiency G u v huv : ℚ) / (G.neighborSet v).ncard)
    ((directedDeficiency G v u huv.symm : ℚ) / (G.neighborSet u).ncard)

/-- Symmetry of `edgeValue`. -/
theorem edgeValue_symm {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    edgeValue G u v huv = edgeValue G v u huv.symm := by
  unfold edgeValue
  exact min_comm (_ : ℚ) _

end EdgeOrdering

/-! ### 2. Suppressed Edges (Section 10, `main.tex:1012-1036`) -/

section SuppressedEdges

variable {U V : Type*}

/-- An edge `e` of `G = G' / γ` is **suppressed** by `(G', e')` under contractor `γ : U → V` if
`e' ∈ G'.edgeSet`, `e ∈ (contractGraph G' γ).edgeSet`, and `γ` maps the endpoints of `e'` to the
endpoints of `e` (Section 10, `main.tex:1014-1021`). -/
def IsSuppressedEdge (G' : SimpleGraph U) (γ : U → V) (e' : Sym2 U) (e : Sym2 V) : Prop :=
  IsContractor G' γ ∧ e' ∈ G'.edgeSet ∧ e ∈ (contractGraph G' γ).edgeSet ∧ Sym2.map γ e' = e

/-- Characterization of `IsSuppressedEdge`. -/
theorem isSuppressedEdge_iff {G' : SimpleGraph U} {γ : U → V} {e' : Sym2 U} {e : Sym2 V} :
    IsSuppressedEdge G' γ e' e ↔
      IsContractor G' γ ∧ e' ∈ G'.edgeSet ∧ e ∈ (contractGraph G' γ).edgeSet ∧
        Sym2.map γ e' = e := Iff.rfl

/-- The induced contractor `γ' : V(G' / e') → V((G' / γ) / e)` descending `γ` across the two
single-edge contractions (`main.tex:1030-1032`). -/
def suppressedContractor (γ : U → V) (e' : Sym2 U) (e : Sym2 V) (hmap : Sym2.map γ e' = e) :
    Quotient (edgeSetoid e') → Quotient (edgeSetoid e) :=
  Quotient.lift (fun u ↦ contractProj e (γ u)) (by
    intro a b hab
    rcases hab with rfl | hpair
    · rfl
    · apply Quotient.sound
      right
      have h1 : Sym2.map γ s(a, b) = s(γ a, γ b) := rfl
      rw [← hmap, ← h1, hpair])

/-- **Suppressed-edge contraction theorem (`main.tex:1019-1032`)**: `suppressedContractor` is a
valid contractor of `G' / e'` whose contraction equals `(G' / γ) / e`. -/
theorem isContractor_suppressedContractor {G' : SimpleGraph U} {γ : U → V}
    {e' : Sym2 U} {e : Sym2 V} (hsup : IsSuppressedEdge G' γ e' e) :
    IsContractor (G'.contractEdge e') (suppressedContractor γ e' e
        (isSuppressedEdge_iff.mp hsup).2.2.2) ∧
      contractGraph (G'.contractEdge e') (suppressedContractor γ e' e
          (isSuppressedEdge_iff.mp hsup).2.2.2) =
        (contractGraph G' γ).contractEdge e := by
  obtain ⟨hγ, he', -, hmap⟩ := isSuppressedEdge_iff.mp hsup
  let γ' := suppressedContractor γ e' e hmap
  have hγ'_mk : ∀ u : U, γ' ⟦u⟧ = ⟦γ u⟧ := fun _ ↦ rfl
  have hsurj : Function.Surjective γ' := fun q ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    obtain ⟨u, rfl⟩ := hγ.surjective v
    exact ⟨⟦u⟧, rfl⟩
  have hproj_conn : ∀ S : Set U, (G'.induce S).Connected →
      ((G'.contractEdge e').induce (contractProj e' '' S)).Connected := by
    intro S hS
    rw [connected_iff]
    obtain ⟨⟨u₀, hu₀⟩⟩ := hS.nonempty
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨contractProj e' u₀, u₀, hu₀, rfl⟩⟩⟩
    obtain ⟨u₁, hu₁, rfl⟩ := ha
    obtain ⟨u₂, hu₂, rfl⟩ := hb
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hS.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)
    have hlift : ∀ {x y : U} (q : G'.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
        (∀ w ∈ q.support, w ∈ S) →
        ((G'.contractEdge e').induce (contractProj e' '' S)).Reachable
          ⟨contractProj e' x, x, hx, rfl⟩ ⟨contractProj e' y, y, hy, rfl⟩ := by
      intro x y q
      induction q with
      | nil => intro hx hy _; exact .refl _
      | @cons a b _ hab _ ih =>
        intro haS hyS hsupp
        have hbS : b ∈ S := hsupp b (by simp)
        have hstep : ((G'.contractEdge e').induce (contractProj e' '' S)).Reachable
            ⟨contractProj e' a, a, haS, rfl⟩ ⟨contractProj e' b, b, hbS, rfl⟩ := by
          by_cases hEq : contractProj e' a = contractProj e' b
          · have hsub : (⟨contractProj e' a, a, haS, rfl⟩ : contractProj e' '' S) =
                ⟨contractProj e' b, b, hbS, rfl⟩ := Subtype.ext hEq
            rw [hsub]
          · exact Adj.reachable (G := (G'.contractEdge e').induce _)
              ⟨hEq, a, b, hab, rfl, rfl⟩
        exact hstep.trans (ih hbS hyS fun w hw ↦ hsupp w (by simp [hw]))
    exact hlift p hu₁ hu₂ hp
  have hfib_conn : ∀ q : Quotient (edgeSetoid e),
      ((G'.contractEdge e').induce (γ' ⁻¹' {q})).Connected := by
    intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    induction e using Sym2.ind with
    | _ v₁ v₂ =>
      induction e' using Sym2.ind with
      | _ u₁ u₂ =>
        by_cases hv : v = v₁ ∨ v = v₂
        · have hpre : γ' ⁻¹' {⟦v⟧} =
              contractProj s(u₁, u₂) '' (γ ⁻¹' {v₁} ∪ γ ⁻¹' {v₂}) := by
            ext q'
            obtain ⟨u, rfl⟩ := Quotient.exists_rep q'
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_union]
            rw [hγ'_mk]
            constructor
            · intro hEq
              rcases Quotient.exact hEq with hEqv | hpair
              · refine ⟨u, ?_, rfl⟩
                rcases hv with rfl | rfl <;> [exact Or.inl hEqv; exact Or.inr hEqv]
              · refine ⟨u, ?_, rfl⟩
                rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                  [exact Or.inl h1; exact Or.inr h1]
            · rintro ⟨u', hu', hqu⟩
              have hγ_eq : (⟦γ u'⟧ : Quotient (edgeSetoid s(v₁, v₂))) = ⟦γ u⟧ :=
                congrArg γ' hqu
              rw [← hγ_eq]
              rcases hu' with h1 | h2 <;> rcases hv with rfl | rfl
              · rw [h1]
              · rw [h1]; exact Quotient.sound (Or.inr rfl)
              · rw [h2]; exact Quotient.sound (Or.inr Sym2.eq_swap)
              · rw [h2]
          rw [hpre, Set.image_union]
          have h1conn := hproj_conn (γ ⁻¹' {v₁}) (hγ.connected_preimage v₁)
          have h2conn := hproj_conn (γ ⁻¹' {v₂}) (hγ.connected_preimage v₂)
          have hshare : contractProj s(u₁, u₂) u₁ ∈
              contractProj s(u₁, u₂) '' (γ ⁻¹' {v₁}) ∩ contractProj s(u₁, u₂) '' (γ ⁻¹' {v₂}) := by
            have hpair : s(γ u₁, γ u₂) = s(v₁, v₂) := hmap
            rcases Sym2.eq_iff.mp hpair with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩
            · exact ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, Quotient.sound (Or.inr Sym2.eq_swap)⟩⟩
            · exact ⟨⟨u₂, hu₂, Quotient.sound (Or.inr Sym2.eq_swap)⟩, ⟨u₁, hu₁, rfl⟩⟩
          set A := contractProj s(u₁, u₂) '' (γ ⁻¹' {v₁})
          set B := contractProj s(u₁, u₂) '' (γ ⁻¹' {v₂})
          set c₀ := contractProj s(u₁, u₂) u₁
          rw [connected_iff]
          refine ⟨fun a b ↦ ?_, ⟨⟨c₀, Or.inl hshare.1⟩⟩⟩
          have hto_c₀ : ∀ x : ↥(A ∪ B),
              ((G'.contractEdge s(u₁, u₂)).induce (A ∪ B)).Reachable x ⟨c₀, Or.inl hshare.1⟩ := by
            rintro ⟨x, hxA | hxB⟩
            · obtain ⟨p, hp⟩ :=
                reachable_induce_iff.mp (h1conn.preconnected ⟨x, hxA⟩ ⟨c₀, hshare.1⟩)
              exact reachable_induce_iff.mpr ⟨p, fun w hw ↦ Or.inl (hp w hw)⟩
            · obtain ⟨p, hp⟩ :=
                reachable_induce_iff.mp (h2conn.preconnected ⟨x, hxB⟩ ⟨c₀, hshare.2⟩)
              exact reachable_induce_iff.mpr ⟨p, fun w hw ↦ Or.inr (hp w hw)⟩
          exact (hto_c₀ a).trans (hto_c₀ b).symm
        · push Not at hv
          have hpre : γ' ⁻¹' {⟦v⟧} = contractProj s(u₁, u₂) '' (γ ⁻¹' {v}) := by
            ext q'
            obtain ⟨u, rfl⟩ := Quotient.exists_rep q'
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
            rw [hγ'_mk]
            constructor
            · intro hEq
              rcases Quotient.exact hEq with hEqv | hpair
              · exact ⟨u, hEqv, rfl⟩
              · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact (hv.2 h2).elim
                · exact (hv.1 h2).elim
            · rintro ⟨u', hu', hqu⟩
              have hγ_eq : (⟦γ u'⟧ : Quotient (edgeSetoid s(v₁, v₂))) = ⟦γ u⟧ :=
                congrArg γ' hqu
              rw [← hγ_eq, hu']
          rw [hpre]
          exact hproj_conn (γ ⁻¹' {v}) (hγ.connected_preimage v)
  refine ⟨isContractor_iff.mpr ⟨hsurj, hfib_conn⟩, ?_⟩
  ext q₁ q₂
  rw [contractGraph_adj_iff]
  change (q₁ ≠ q₂ ∧ ∃ a b : Quotient (edgeSetoid e'),
      (G'.contractEdge e').Adj a b ∧ γ' a = q₁ ∧ γ' b = q₂) ↔
    ((contractGraph G' γ).contractEdge e).Adj q₁ q₂
  constructor
  · rintro ⟨hne, a, b, ⟨_, u₁, u₂, hu, rfl, rfl⟩, h₁, h₂⟩
    have hγne : γ u₁ ≠ γ u₂ := fun hEq ↦
      hne (h₁.symm.trans (by rw [hγ'_mk, hEq, ← hγ'_mk, h₂]))
    exact ⟨hne, γ u₁, γ u₂, contractGraph_adj_iff.mpr ⟨hγne, u₁, u₂, hu, rfl, rfl⟩, h₁, h₂⟩
  · rintro ⟨hne, v₁, v₂, hvv, hv₁, hv₂⟩
    obtain ⟨_, u₁, u₂, hu, rfl, rfl⟩ := contractGraph_adj_iff.mp hvv
    have hqne : (⟦u₁⟧ : Quotient (edgeSetoid e')) ≠ ⟦u₂⟧ := fun hEq ↦
      hne (hv₁.symm.trans ((congrArg γ' hEq).trans hv₂))
    exact ⟨hne, ⟦u₁⟧, ⟦u₂⟧, ⟨hqne, u₁, u₂, hu, rfl, rfl⟩, hv₁, hv₂⟩

/-- **Suppressed-edge treewidth monotonicity (`main.tex:1018-1020`)**: if `e` is suppressed by
`(G', e')`, then `tw((G' / γ) / e) ≤ tw(G' / e')`. -/
theorem suppressedEdge_treewidth_le [Finite U] [Finite V] {G' : SimpleGraph U} {γ : U → V}
    {e' : Sym2 U} {e : Sym2 V} (hsup : IsSuppressedEdge G' γ e' e) :
    ((contractGraph G' γ).contractEdge e).treewidth ≤ (G'.contractEdge e').treewidth := by
  obtain ⟨hcon, hEq⟩ := isContractor_suppressedContractor hsup
  rw [← hEq]
  exact hcon.treewidth_le

/-- **Suppressed-edge PMC certificate transfer (`main.tex:1028-1035`)**: if `e` is suppressed by
`(G', e')` and `P' ⊆ Π(G' / e')` certifies `tw_{P'}(G' / e') ≤ k`, then
`P = contractPMCs (G' / e') γ' P'` satisfies `P ⊆ Π((G' / γ) / e)` and
`tw_P((G' / γ) / e) ≤ k`. -/
theorem suppressedEdge_contractPMCs [Finite U] [Finite V] {G' : SimpleGraph U} {γ : U → V}
    {e' : Sym2 U} {e : Sym2 V} (hsup : IsSuppressedEdge G' γ e' e)
    (P' : Set (Set (Quotient (edgeSetoid e')))) :
    let γ' := suppressedContractor γ e' e (isSuppressedEdge_iff.mp hsup).2.2.2
    let P := contractPMCs (G'.contractEdge e') γ' P'
    P ⊆ pmcs ((contractGraph G' γ).contractEdge e) ∧
      pmcTreewidth ((contractGraph G' γ).contractEdge e) P ≤
        pmcTreewidth (G'.contractEdge e') P' := by
  obtain ⟨hcon, hEq⟩ := isContractor_suppressedContractor hsup
  refine ⟨hEq ▸ contractPMCs_subset_pmcs (G'.contractEdge e') _ P', ?_⟩
  rw [← hEq]
  exact pmcTreewidth_contractPMCs_le hcon P'

end SuppressedEdges

end Papers.arxiv_2307_01318
