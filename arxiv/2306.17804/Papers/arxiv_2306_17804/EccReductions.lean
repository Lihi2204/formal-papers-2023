module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Hevia, Benjamin Kallus, Summer
   McClintic, Samantha Reisner, Darren Strash, Johnathan Wilson, "Solving Edge Clique Cover
   Exactly via Synergistic Data Reduction", arXiv:2306.17804, https://arxiv.org/abs/2306.17804.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17804.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# ECC Reduction Rules (Section 4.1 and Appendix A)

This module formalizes Gramm et al.'s four Edge Clique Cover (ECC) data reduction rules as
presented in Section 4.1 (`red:gramm_1`, `red:gramm_2`) and Appendix A (`red:gramm_3`,
`red:gramm_4`) of Hevia–Kallus–McClintic–Reisner–Strash–Wilson, *Solving Edge Clique Cover
Exactly via Synergistic Data Reduction* (`arXiv:2306.17804`).

## Main results

- `ecc_reduction_gramm_1` & `ecc_reduction_gramm_1_updates` (ECC Reduction 1, `red:gramm_1`,
  `main.tex:252-255`): deleting a vertex whose incident edges are all covered preserves
  `partialECCNum`, with exact update equations for `N_{w,x}` and `c_{w,x}`.
- `ecc_reduction_gramm_2` (ECC Reduction 2, `red:gramm_2`, `main.tex:259-262`): when
  `c_{u,v} = (|N_{u,v}| choose 2)` for an uncovered edge `{u, v}`, `C = N_{u,v} ∪ {u, v}` is the
  unique maximal clique containing `{u, v}`, lies in some minimum partial ECC, and reduces
  `partialECCNum` by `1`.
- `not_isLiteralPrisoner`, `not_isLiteralExit`, `ecc_reduction_gramm_3_counterexample`,
  `ecc_reduction_gramm_3_counterexample_exhaustive_gramm12`, `ecc_reduction_gramm_3_repaired`,
  and `ecc_reduction_gramm_3_uncovered` (Appendix A, `red:gramm_3`, `main.tex:707,711-714`):
  formalization notes showing the literal `N(p) ⊂ N(v)` / `N(x) \ N(v) = ∅` conditions are empty
  and that plain exit-to-prisoner adjacency fails on partially covered instances (even when
  Reductions 1 and 2 are inapplicable), together with the sharp repaired reduction requiring an
  uncovered exit-to-prisoner edge (automatic when `E' = E`).
- `splitGraph`, `splitUncovered`, and `ecc_reduction_gramm_4` (Appendix A, `red:gramm_4`,
  `main.tex:718-721`): splitting `v` across the connected components of `G[N'(v)]` preserves
  `partialECCNum`.
-/

public section

namespace Papers.arxiv_2306_17804

open SimpleGraph

/-! ### 1. ECC Reduction 1 (`red:gramm_1`, `main.tex:252-255`) -/

section GrammOne

variable {V : Type*}

/-- The uncovered edge set induced on `V \ {v}` after deleting a vertex `v` from `(G, E')`. -/
def deleteVertUncovered (E' : Set (Sym2 V)) (v : V) : Set (Sym2 ({v}ᶜ : Set V)) :=
  {e : Sym2 ({v}ᶜ : Set V) | Sym2.map Subtype.val e ∈ E'}

/-- Membership in `deleteVertUncovered`. -/
theorem mem_deleteVertUncovered {E' : Set (Sym2 V)} {v : V} {e : Sym2 ({v}ᶜ : Set V)} :
    e ∈ deleteVertUncovered E' v ↔ Sym2.map Subtype.val e ∈ E' :=
  Iff.rfl

/-- Restricting a partial ECC `𝒞` of `(G, E')` to `V \ {v}` by dropping `v` from every clique. -/
noncomputable def restrictCoverDeleteVert (v : V) (𝒞 : Finset (Finset V)) :
    Finset (Finset ({v}ᶜ : Set V)) := by
  classical
  exact 𝒞.image fun C ↦ (C.erase v).attach.map
    ⟨fun (x : {a : V // a ∈ C.erase v}) ↦ (⟨x.1, (Finset.mem_erase.mp x.2).1⟩ : ({v}ᶜ : Set V)),
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg (Subtype.val : ({v}ᶜ : Set V) → V) h)⟩

/-- Lifting a partial ECC `𝒞₁` of `G - v` directly into `G` via vertex inclusion. -/
noncomputable def liftCoverDeleteVert (v : V) (𝒞₁ : Finset (Finset ({v}ᶜ : Set V))) :
    Finset (Finset V) := by
  classical
  exact 𝒞₁.image fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Restricting any partial ECC of `(G, E')` to `G - v` yields a partial ECC of
`(G.induce {v}ᶜ, deleteVertUncovered E' v)` of size at most `|𝒞|`. -/
theorem isPartialECC_restrictCoverDeleteVert {G : SimpleGraph V} {E' : Set (Sym2 V)} (v : V)
    {𝒞 : Finset (Finset V)} (h𝒞 : IsPartialECC G E' 𝒞) :
    IsPartialECC (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v)
      (restrictCoverDeleteVert v 𝒞) ∧
      (restrictCoverDeleteVert v 𝒞).card ≤ 𝒞.card := by
  classical
  have h𝒞' := isPartialECC_iff.mp h𝒞
  have hcard : (restrictCoverDeleteVert v 𝒞).card ≤ 𝒞.card := Finset.card_image_le
  refine ⟨isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he ↦ ?_⟩, hcard⟩
  · simp only [restrictCoverDeleteVert, Finset.mem_image] at hD
    obtain ⟨C, hCmem, rfl⟩ := hD
    intro a ha b hb hne
    obtain ⟨⟨a', ha'⟩, _, haeq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨⟨b', hb'⟩, _, hbeq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    have haC : a.1 ∈ C := by
      have : a.1 = a' := congrArg (Subtype.val : ({v}ᶜ : Set V) → V) haeq.symm
      exact this ▸ (Finset.mem_erase.mp ha').2
    have hbC : b.1 ∈ C := by
      have : b.1 = b' := congrArg (Subtype.val : ({v}ᶜ : Set V) → V) hbeq.symm
      exact this ▸ (Finset.mem_erase.mp hb').2
    exact h𝒞'.1 C hCmem haC hbC (fun h ↦ hne (Subtype.ext h))
  · obtain ⟨C, hCmem, hcov⟩ := h𝒞'.2 (Sym2.map Subtype.val e) (mem_deleteVertUncovered.mp he)
    refine ⟨_, by
      simp only [restrictCoverDeleteVert, Finset.mem_image]
      exact ⟨C, hCmem, rfl⟩, coversEdge_iff.mpr fun x hx ↦ ?_⟩
    have hxC : x.1 ∈ C := (coversEdge_iff.mp hcov) x.1 (Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
    have hxne : x.1 ≠ v := x.2
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxne, hxC⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)

/-- **ECC Reduction 1 (`red:gramm_1`, `main.tex:252-255`)**: If every edge incident to `v` is
already covered (i.e., `∀ e ∈ E', v ∉ e`), then removing `v` and its incident edges preserves
`partialECCNum`, and lifting any (minimum) partial ECC of `G - v` gives a (minimum) partial ECC
of `(G, E')` of the exact same cardinality. -/
theorem ecc_reduction_gramm_1 {G : SimpleGraph V} {E' : Set (Sym2 V)} {v : V}
    (hv : ∀ e ∈ E', v ∉ e) :
    partialECCNum G E' = partialECCNum (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) ∧
      ∀ 𝒞₁ : Finset (Finset ({v}ᶜ : Set V)),
        IsMinPartialECC (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) 𝒞₁ →
        IsMinPartialECC G E' (liftCoverDeleteVert v 𝒞₁) ∧
          (liftCoverDeleteVert v 𝒞₁).card = 𝒞₁.card := by
  classical
  have hlift_inj : Function.Injective (fun C : Finset ({v}ᶜ : Set V) ↦
      C.map ⟨Subtype.val, Subtype.val_injective⟩) :=
    Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_ok : ∀ 𝒞₁ : Finset (Finset ({v}ᶜ : Set V)),
      IsPartialECC (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) 𝒞₁ →
      IsPartialECC G E' (liftCoverDeleteVert v 𝒞₁) ∧
        (liftCoverDeleteVert v 𝒞₁).card = 𝒞₁.card := by
    intro 𝒞₁ h𝒞₁
    have h𝒞₁' := isPartialECC_iff.mp h𝒞₁
    have hcard : (liftCoverDeleteVert v 𝒞₁).card = 𝒞₁.card :=
      Finset.card_image_of_injective 𝒞₁ hlift_inj
    refine ⟨isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he ↦ ?_⟩, hcard⟩
    · simp only [liftCoverDeleteVert, Finset.mem_image] at hD
      obtain ⟨C, hCmem, rfl⟩ := hD
      rintro _ ha _ hb hne
      obtain ⟨a, haC, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b, hbC, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact h𝒞₁'.1 C hCmem haC hbC fun h ↦ hne (congrArg Subtype.val h)
    · induction e with
      | h x y =>
        have hxv : x ≠ v := fun h ↦ hv s(x, y) he (h ▸ Sym2.mem_iff.mpr (Or.inl rfl))
        have hyv : y ≠ v := fun h ↦ hv s(x, y) he (h ▸ Sym2.mem_iff.mpr (Or.inr rfl))
        let e₁ : Sym2 ({v}ᶜ : Set V) := s(⟨x, hxv⟩, ⟨y, hyv⟩)
        have he₁ : e₁ ∈ deleteVertUncovered E' v := by
          simpa [deleteVertUncovered, e₁] using he
        obtain ⟨C, hCmem, hcov⟩ := h𝒞₁'.2 e₁ he₁
        refine ⟨C.map ⟨Subtype.val, Subtype.val_injective⟩, by
          simp only [liftCoverDeleteVert, Finset.mem_image]
          exact ⟨C, hCmem, rfl⟩, coversEdge_mk.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨⟨x, hxv⟩, (coversEdge_mk.mp hcov).1, rfl⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨⟨y, hyv⟩, (coversEdge_mk.mp hcov).2, rfl⟩)
  have hnum : partialECCNum G E' =
      partialECCNum (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) := by
    refine le_antisymm ?_ ?_
    · refine le_partialECCNum_iff.mpr fun 𝒞₁ h𝒞₁ ↦ ?_
      obtain ⟨hL, hcard⟩ := hlift_ok 𝒞₁ h𝒞₁
      exact hcard ▸ hL.partialECCNum_le
    · refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
      obtain ⟨hR, hcard⟩ := isPartialECC_restrictCoverDeleteVert v h𝒞
      exact hR.partialECCNum_le.trans (Nat.cast_le.mpr hcard)
  refine ⟨hnum, fun 𝒞₁ hmin ↦ ?_⟩
  obtain ⟨hL, hcard⟩ := hlift_ok 𝒞₁ hmin.isPartialECC
  refine ⟨isMinPartialECC_iff_card_eq_partialECCNum.mpr ⟨hL, ?_⟩, hcard⟩
  rw [hcard, hmin.card_eq_partialECCNum, hnum]

/-- **ECC Reduction 1 update equations (`red:gramm_1`, `main.tex:253`)**: After deleting `v`, for
every pair `w, x ∈ V \ {v}`:
1. `N^{G - v}_{w,x} = N^G_{w,x} \ {v}`;
2. If `{w, x} ⊆ N_G(v)`, then `|N^{G-v}_{w,x}| + 1 = |N^G_{w,x}|` and
   `c^{G-v}_{w,x} + |N^G_{w,x} ∩ N_G(v)| = c^G_{w,x}`;
3. Otherwise (`¬ (G.Adj v w ∧ G.Adj v x)`), both `N_{w,x}` and `c_{w,x}` are unchanged. -/
theorem ecc_reduction_gramm_1_updates [Finite V] {G : SimpleGraph V} (v : V)
    (w x : ({v}ᶜ : Set V)) :
    let G₁ := G.induce ({v}ᶜ : Set V)
    Subtype.val '' G₁.commonNeighbors w x = G.commonNeighbors w.1 x.1 \ {v} ∧
      (G.Adj v w.1 ∧ G.Adj v x.1 →
        (G₁.commonNeighbors w x).ncard + 1 = (G.commonNeighbors w.1 x.1).ncard ∧
        commonNeighborEdgeCount G₁ w x + (G.commonNeighbors w.1 x.1 ∩ G.neighborSet v).ncard =
          commonNeighborEdgeCount G w.1 x.1) ∧
      (¬ (G.Adj v w.1 ∧ G.Adj v x.1) →
        Subtype.val '' G₁.commonNeighbors w x = G.commonNeighbors w.1 x.1 ∧
        commonNeighborEdgeCount G₁ w x = commonNeighborEdgeCount G w.1 x.1) := by
  classical
  have := Fintype.ofFinite V
  let G₁ := G.induce ({v}ᶜ : Set V)
  have hN : Subtype.val '' G₁.commonNeighbors w x = G.commonNeighbors w.1 x.1 \ {v} := by
    ext u
    simp only [Set.mem_image, mem_commonNeighbors, G₁, induce_adj, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, hav⟩, ⟨haw, hax⟩, rfl⟩
      exact ⟨⟨haw, hax⟩, hav⟩
    · rintro ⟨⟨huw, hux⟩, huv⟩
      exact ⟨⟨u, huv⟩, ⟨huw, hux⟩, rfl⟩
  refine ⟨hN, ?_, ?_⟩
  · rintro ⟨hvw, hvx⟩
    have hvN : v ∈ G.commonNeighbors w.1 x.1 := ⟨hvw.symm, hvx.symm⟩
    have hncard_N : (G₁.commonNeighbors w x).ncard + 1 = (G.commonNeighbors w.1 x.1).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hN,
        Set.ncard_sdiff_singleton_add_one hvN (Set.toFinite _)]
    let H := G.induce (G.commonNeighbors w.1 x.1)
    let H₁ := G₁.induce (G₁.commonNeighbors w x)
    let v₀ : G.commonNeighbors w.1 x.1 := ⟨v, hvN⟩
    let emb : H₁ ↪g H :=
      { toFun := fun u ↦ ⟨u.1.1, by
          have : u.1.1 ∈ G.commonNeighbors w.1 x.1 \ {v} := hN ▸ ⟨u.1, u.2, rfl⟩
          exact this.1⟩
        inj' := fun a b h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : G.commonNeighbors w.1 x.1 → V) h))
        map_rel_iff' := Iff.rfl }
    let E_avoid : Set (Sym2 (G.commonNeighbors w.1 x.1)) := {e ∈ H.edgeSet | v₀ ∉ e}
    let E_inc : Set (Sym2 (G.commonNeighbors w.1 x.1)) := {e ∈ H.edgeSet | v₀ ∈ e}
    have hpart : H.edgeSet = E_avoid ∪ E_inc := by
      ext e; simp only [E_avoid, E_inc, Set.mem_union, Set.mem_ofPred_eq]; tauto
    have hdisj : Disjoint E_avoid E_inc :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hE_avoid_eq : Sym2.map emb '' H₁.edgeSet = E_avoid := by
      ext e
      simp only [Set.mem_image, E_avoid, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e₁, he₁, rfl⟩
        induction e₁ with
        | h a b =>
          refine ⟨emb.map_adj_iff.mpr he₁, fun hmem ↦ ?_⟩
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · exact a.1.2 (congrArg Subtype.val h1).symm
          · exact b.1.2 (congrArg Subtype.val h2).symm
      · rintro ⟨he, hvnot⟩
        induction e with
        | h a b =>
          have hav : a.1 ≠ v := fun h ↦ hvnot (Sym2.mem_iff.mpr (Or.inl (Subtype.ext h.symm)))
          have hbv : b.1 ≠ v := fun h ↦ hvnot (Sym2.mem_iff.mpr (Or.inr (Subtype.ext h.symm)))
          have ha1 : (⟨a.1, hav⟩ : ({v}ᶜ : Set V)) ∈ G₁.commonNeighbors w x := a.2
          have hb1 : (⟨b.1, hbv⟩ : ({v}ᶜ : Set V)) ∈ G₁.commonNeighbors w x := b.2
          exact ⟨s(⟨⟨a.1, hav⟩, ha1⟩, ⟨⟨b.1, hbv⟩, hb1⟩), he, rfl⟩
    have hcard_avoid : H₁.edgeSet.ncard = E_avoid.ncard := by
      rw [← hE_avoid_eq, Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective)]
    have hE_inc_eq : (fun u : G.commonNeighbors w.1 x.1 ↦ s(v₀, u)) ''
        {u : G.commonNeighbors w.1 x.1 | G.Adj v u.1} = E_inc := by
      ext e
      simp only [Set.mem_image, Set.mem_ofPred_eq, E_inc]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, Sym2.mem_iff.mpr (Or.inl rfl)⟩
      · rintro ⟨he, hvmem⟩
        obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hvmem
        rw [hu] at he
        exact ⟨u, he, hu.symm⟩
    have hinj_inc : Function.Injective (fun u : G.commonNeighbors w.1 x.1 ↦ s(v₀, u)) :=
      fun _ _ h ↦ (Sym2.congr_right).mp h
    have hnb_img : Subtype.val '' {u : G.commonNeighbors w.1 x.1 | G.Adj v u.1} =
        G.commonNeighbors w.1 x.1 ∩ G.neighborSet v := by
      ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet]
      exact ⟨fun ⟨⟨a, ha⟩, hadj, heq⟩ ↦ heq ▸ ⟨ha, hadj⟩,
        fun ⟨hu, hadj⟩ ↦ ⟨⟨u, hu⟩, hadj, rfl⟩⟩
    have hcard_inc : (G.commonNeighbors w.1 x.1 ∩ G.neighborSet v).ncard = E_inc.ncard := by
      rw [← hnb_img, Set.ncard_image_of_injective _ Subtype.val_injective, ← hE_inc_eq,
        Set.ncard_image_of_injective _ hinj_inc]
    have hsum : E_avoid.ncard + E_inc.ncard = H.edgeSet.ncard := by
      rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    refine ⟨hncard_N, ?_⟩
    rw [commonNeighborEdgeCount_eq, commonNeighborEdgeCount_eq]
    change H₁.edgeSet.ncard + (G.commonNeighbors w.1 x.1 ∩ G.neighborSet v).ncard = H.edgeSet.ncard
    rw [hcard_avoid, hcard_inc, hsum]
  · intro hnot
    have hvnotN : v ∉ G.commonNeighbors w.1 x.1 := fun ⟨hvw, hvx⟩ ↦ hnot ⟨hvw.symm, hvx.symm⟩
    have hN_eq : Subtype.val '' G₁.commonNeighbors w x = G.commonNeighbors w.1 x.1 := by
      rw [hN, Set.sdiff_singleton_eq_self hvnotN]
    let H := G.induce (G.commonNeighbors w.1 x.1)
    let H₁ := G₁.induce (G₁.commonNeighbors w x)
    let iso : H₁ ≃g H :=
      { toFun := fun u ↦ ⟨u.1.1, by rw [← hN_eq]; exact ⟨u.1, u.2, rfl⟩⟩
        invFun := fun u ↦
          have huv : u.1 ≠ v := fun h ↦ hvnotN (Set.mem_of_eq_of_mem h.symm u.2)
          ⟨⟨u.1, huv⟩, u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hEeq : Sym2.map iso '' H₁.edgeSet = H.edgeSet := by
      ext e
      simp only [Set.mem_image]
      constructor
      · rintro ⟨e₁, he₁, rfl⟩
        induction e₁ with
        | h a b => exact iso.map_adj_iff.mpr he₁
      · intro he
        induction e with
        | h a b =>
          refine ⟨s(iso.symm a, iso.symm b), ?_, by simp⟩
          exact iso.symm.map_adj_iff.mpr he
    refine ⟨hN_eq, ?_⟩
    rw [commonNeighborEdgeCount_eq, commonNeighborEdgeCount_eq]
    change H₁.edgeSet.ncard = H.edgeSet.ncard
    rw [← hEeq, Set.ncard_image_of_injective _ (Sym2.map.injective iso.injective)]

end GrammOne

/-! ### 2. ECC Reduction 2 (`red:gramm_2`, `main.tex:259-262`) -/

section GrammTwo

variable {V : Type*}

/-- **ECC Reduction 2 (`red:gramm_2`, `main.tex:259-262`)**: Let `{u, v} ∈ E'` be an uncovered
edge with `c_{u,v} = (|N_{u,v}| choose 2)`. Then `C = N_{u,v} ∪ {u, v}` is the unique maximal
clique of `G` containing `{u, v}`, belongs to some minimum partial ECC of `(G, E')`, satisfies
`partialECCNum G E' = 1 + partialECCNum G (E' \ coveredEdgesByClique C)`, and extending any
minimum partial ECC of `(G, E' \ coveredEdgesByClique C)` by `C` yields a minimum partial ECC of
`(G, E')`. -/
theorem ecc_reduction_gramm_2 [Finite V] [DecidableEq V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {u v : V} (he : s(u, v) ∈ E')
    (hc : commonNeighborEdgeCount G u v = (G.commonNeighbors u v).ncard.choose 2) :
    let C : Finset V :=
      insert u (insert v (Set.toFinite (G.commonNeighbors u v)).toFinset)
    Maximal G.IsClique (C : Set V) ∧
      (∀ K : Set V, G.IsClique K → CoversEdge K s(u, v) → K ⊆ (C : Set V)) ∧
      (∃ 𝒞 : Finset (Finset V), IsMinPartialECC G E' 𝒞 ∧ C ∈ 𝒞) ∧
      partialECCNum G E' = 1 + partialECCNum G (E' \ coveredEdgesByClique (C : Set V)) ∧
      ∀ 𝒞' : Finset (Finset V),
        IsMinPartialECC G (E' \ coveredEdgesByClique (C : Set V)) 𝒞' →
        IsMinPartialECC G E' (insert C 𝒞') := by
  have huv : G.Adj u v := hE' he
  have hNcl : G.IsClique (G.commonNeighbors u v) :=
    commonNeighborEdgeCount_eq_choose_two_iff_isClique.mp hc
  let C : Finset V := insert u (insert v (Set.toFinite (G.commonNeighbors u v)).toFinset)
  have hCmem : ∀ w : V, w ∈ (C : Set V) ↔ w = u ∨ w = v ∨ w ∈ G.commonNeighbors u v := by
    intro w; simp [C]
  have hCcl : G.IsClique (C : Set V) := by
    intro a ha b hb hne
    rw [hCmem] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact (hne rfl).elim
    · exact huv
    · exact hb.1
    · exact huv.symm
    · exact (hne rfl).elim
    · exact hb.2
    · exact ha.1.symm
    · exact ha.2.symm
    · exact hNcl ha hb hne
  have hCuniq : ∀ K : Set V, G.IsClique K → CoversEdge K s(u, v) → K ⊆ (C : Set V) := by
    intro K hKcl hKcov x hxK
    rw [hCmem]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · obtain ⟨huK, hvK⟩ := coversEdge_mk.mp hKcov
        exact Or.inr (Or.inr ⟨hKcl huK hxK (Ne.symm hxu), hKcl hvK hxK (Ne.symm hxv)⟩)
  have hCmax : Maximal G.IsClique (C : Set V) := by
    rw [SimpleGraph.isMaximalClique_iff]
    refine ⟨hCcl, fun K hKcl hCK ↦ hCuniq K hKcl ?_⟩
    exact coversEdge_mk.mpr ⟨hCK ((hCmem u).mpr (Or.inl rfl)),
      hCK ((hCmem v).mpr (Or.inr (Or.inl rfl)))⟩
  obtain ⟨𝒞₀, h𝒞₀⟩ := exists_isMinPartialECC hE'
  have h𝒞₀' := isPartialECC_iff.mp h𝒞₀.isPartialECC
  obtain ⟨K, hKmem, hKcov⟩ := h𝒞₀'.2 s(u, v) he
  have hKC : (K : Set V) ⊆ (C : Set V) := hCuniq (K : Set V) (h𝒞₀'.1 K hKmem) hKcov
  let 𝒞₁ : Finset (Finset V) := insert C (𝒞₀.erase K)
  have h𝒞₁_ecc : IsPartialECC G E' 𝒞₁ := by
    refine isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he' ↦ ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD'
      · exact hCcl
      · exact h𝒞₀'.1 D (Finset.mem_of_mem_erase hD')
    · obtain ⟨D, hDmem, hDcov⟩ := h𝒞₀'.2 e he'
      by_cases hDK : D = K
      · subst hDK
        exact ⟨C, Finset.mem_insert_self C _, hDcov.mono hKC⟩
      · exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDK, hDmem⟩), hDcov⟩
  have h𝒞₁_card : 𝒞₁.card ≤ 𝒞₀.card := by
    calc 𝒞₁.card ≤ (𝒞₀.erase K).card + 1 := Finset.card_insert_le C (𝒞₀.erase K)
      _ = 𝒞₀.card := by
            rw [Finset.card_erase_of_mem hKmem]
            have hpos : 0 < 𝒞₀.card := Finset.card_pos.mpr ⟨K, hKmem⟩
            omega
  have h𝒞₁_min : IsMinPartialECC G E' 𝒞₁ :=
    isMinPartialECC_iff.mpr ⟨h𝒞₁_ecc, fun 𝒞' h𝒞' ↦ h𝒞₁_card.trans (h𝒞₀.card_le h𝒞')⟩
  let E'' := E' \ coveredEdgesByClique (C : Set V)
  have hE'' : E'' ⊆ G.edgeSet := Set.sdiff_subset.trans hE'
  have hins_ecc : ∀ 𝒞' : Finset (Finset V), IsPartialECC G E'' 𝒞' →
      IsPartialECC G E' (insert C 𝒞') := by
    intro 𝒞' h𝒞'
    have h𝒞'_p := isPartialECC_iff.mp h𝒞'
    refine isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he' ↦ ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD'
      · exact hCcl
      · exact h𝒞'_p.1 D hD'
    · by_cases heC : CoversEdge (C : Set V) e
      · exact ⟨C, Finset.mem_insert_self C 𝒞', heC⟩
      · obtain ⟨D, hDmem, hDcov⟩ :=
          h𝒞'_p.2 e ⟨he', fun h ↦ heC (mem_coveredEdgesByClique.mp h)⟩
        exact ⟨D, Finset.mem_insert_of_mem hDmem, hDcov⟩
  have hnum : partialECCNum G E' = 1 + partialECCNum G E'' := by
    refine le_antisymm ?_ ?_
    · obtain ⟨𝒞'', h𝒞''⟩ := exists_isMinPartialECC hE''
      calc partialECCNum G E'
          ≤ (insert C 𝒞'').card := (hins_ecc 𝒞'' h𝒞''.isPartialECC).partialECCNum_le
        _ ≤ ((1 + 𝒞''.card : ℕ) : ℕ∞) :=
              Nat.cast_le.mpr (by have := Finset.card_insert_le C 𝒞''; omega)
        _ = 1 + (𝒞''.card : ℕ∞) := by simp
        _ = 1 + partialECCNum G E'' := by rw [h𝒞''.card_eq_partialECCNum]
    · have hC_in_1 : C ∈ 𝒞₁ := Finset.mem_insert_self C _
      have hrem_ecc : IsPartialECC G E'' (𝒞₁.erase C) := by
        refine isPartialECC_iff.mpr ⟨fun D hD ↦ (isPartialECC_iff.mp h𝒞₁_ecc).1 D
          (Finset.mem_of_mem_erase hD), fun e ⟨he', henotC⟩ ↦ ?_⟩
        obtain ⟨D, hDmem, hDcov⟩ := (isPartialECC_iff.mp h𝒞₁_ecc).2 e he'
        have hDneC : D ≠ C := fun h ↦ henotC (mem_coveredEdgesByClique.mpr (h ▸ hDcov))
        exact ⟨D, Finset.mem_erase.mpr ⟨hDneC, hDmem⟩, hDcov⟩
      have hpos1 : 0 < 𝒞₁.card := Finset.card_pos.mpr ⟨C, hC_in_1⟩
      calc 1 + partialECCNum G E''
          ≤ 1 + ((𝒞₁.erase C).card : ℕ∞) := add_le_add_right hrem_ecc.partialECCNum_le 1
        _ = ((1 + (𝒞₁.erase C).card : ℕ) : ℕ∞) := by simp
        _ = (𝒞₁.card : ℕ∞) := by
              rw [Finset.card_erase_of_mem hC_in_1]
              exact congrArg Nat.cast (by omega)
        _ = partialECCNum G E' := h𝒞₁_min.card_eq_partialECCNum
  refine ⟨hCmax, hCuniq, ⟨𝒞₁, h𝒞₁_min, Finset.mem_insert_self C _⟩, hnum, fun 𝒞' h𝒞' ↦ ?_⟩
  have hcov := hins_ecc 𝒞' h𝒞'.isPartialECC
  refine isMinPartialECC_iff_card_eq_partialECCNum.mpr ⟨hcov, le_antisymm ?_ hcov.partialECCNum_le⟩
  calc ((insert C 𝒞').card : ℕ∞)
      ≤ ((1 + 𝒞'.card : ℕ) : ℕ∞) := Nat.cast_le.mpr (by have := Finset.card_insert_le C 𝒞'; omega)
    _ = 1 + (𝒞'.card : ℕ∞) := by simp
    _ = 1 + partialECCNum G E'' := by rw [h𝒞'.card_eq_partialECCNum]
    _ = partialECCNum G E' := hnum.symm

end GrammTwo

/-! ### 3. Appendix A: ECC Reduction 3 (`red:gramm_3`, `main.tex:707,711-714`) -/

section GrammThree

variable {V : Type*}

/-- **Formalization note (`main.tex:707`)**: In any simple graph `G`, no neighbor `p` of `v`
satisfies `N(p) ⊂ N(v)` (because `v ∈ N(p)` while `v ∉ N(v)` by looplessness). -/
theorem not_isLiteralPrisoner (G : SimpleGraph V) (v p : V) : ¬ IsLiteralPrisoner G v p := by
  intro h
  obtain ⟨hvp, hsub, _⟩ := isLiteralPrisoner_iff.mp h
  have hv_in_Np : v ∈ G.neighborSet p := hvp.symm
  have hv_in_Nv : v ∈ G.neighborSet v := hsub hv_in_Np
  exact G.loopless.irrefl v hv_in_Nv

/-- **Formalization note (`main.tex:707`)**: In any simple graph `G`, no neighbor `x` of `v`
satisfies `N(x) \ N(v) = ∅` (because `v ∈ N(x) \ N(v)`). -/
theorem not_isLiteralExit (G : SimpleGraph V) (v x : V) : ¬ IsLiteralExit G v x := by
  intro h
  obtain ⟨hvx, hemp⟩ := isLiteralExit_iff.mp h
  have hv_in : v ∈ G.neighborSet x \ G.neighborSet v :=
    ⟨hvx.symm, fun hself ↦ G.loopless.irrefl v hself⟩
  rw [hemp] at hv_in
  exact hv_in

/-- Reconstruction map for ECC Reduction 3 (`red:gramm_3`, `main.tex:713`): lift every clique
`C` of `G - v` into `G`, adding `v` whenever `C` contains a prisoner of `v`. -/
noncomputable def reconstructGramm3 (G : SimpleGraph V) (v : V)
    (𝒞₁ : Finset (Finset ({v}ᶜ : Set V))) : Finset (Finset V) := by
  classical
  exact 𝒞₁.image fun C ↦
    let C' := C.map ⟨Subtype.val, Subtype.val_injective⟩
    if ∃ p ∈ C, IsPrisoner G v p.1 then insert v C' else C'

/-- **Repaired ECC Reduction 3 (`red:gramm_3`, `main.tex:711-714`, sharp repair)**: Let `v : V`
satisfy:
1. Every prisoner `p` of `v` (`G.Adj v p ∧ N(p) ⊆ N[v]`) has an uncovered edge `s(p, y) ∈ E'`
   to some vertex `y ≠ v`;
2. Every exit `x` of `v` (`G.Adj v x ∧ (N(x) \ N[v]).Nonempty`) whose edge `s(v, x)` is
   uncovered (`s(v, x) ∈ E'`) has an **uncovered** edge `s(p, x) ∈ E'` to some prisoner `p` of
   `v`.
Then deleting `v` preserves `partialECCNum G E'`, and `reconstructGramm3 G v` lifts every
(minimum) partial ECC of `G - v` to a (minimum) partial ECC of `(G, E')`. -/
theorem ecc_reduction_gramm_3_repaired {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {v : V}
    (hpris : ∀ p : V, IsPrisoner G v p → ∃ y : V, y ≠ v ∧ s(p, y) ∈ E')
    (hexit : ∀ x : V, IsExit G v x → s(v, x) ∈ E' → ∃ p : V, IsPrisoner G v p ∧ s(p, x) ∈ E') :
    partialECCNum G E' = partialECCNum (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) ∧
      ∀ 𝒞₁ : Finset (Finset ({v}ᶜ : Set V)),
        IsMinPartialECC (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) 𝒞₁ →
        IsMinPartialECC G E' (reconstructGramm3 G v 𝒞₁) := by
  classical
  have hrecon_ok : ∀ 𝒞₁ : Finset (Finset ({v}ᶜ : Set V)),
      IsPartialECC (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) 𝒞₁ →
      IsPartialECC G E' (reconstructGramm3 G v 𝒞₁) ∧
        (reconstructGramm3 G v 𝒞₁).card ≤ 𝒞₁.card := by
    intro 𝒞₁ h𝒞₁
    have h𝒞₁' := isPartialECC_iff.mp h𝒞₁
    have hcard : (reconstructGramm3 G v 𝒞₁).card ≤ 𝒞₁.card := Finset.card_image_le
    -- Helper: cover any uncovered edge `s(v, w) ∈ E'` using `𝒞₁`.
    have hcov_inc : ∀ w : V, s(v, w) ∈ E' →
        ∃ D ∈ reconstructGramm3 G v 𝒞₁, CoversEdge (D : Set V) s(v, w) := by
      intro w hvw_mem
      have hvw : G.Adj v w := hE' hvw_mem
      have hwv : w ≠ v := hvw.ne.symm
      rcases isPrisoner_or_isExit_of_adj hvw with hw_pris | hw_exit
      · obtain ⟨y, hyv, hwy⟩ := hpris w hw_pris
        let e₁ : Sym2 ({v}ᶜ : Set V) := s(⟨w, hwv⟩, ⟨y, hyv⟩)
        have he₁ : e₁ ∈ deleteVertUncovered E' v := by
          simpa [deleteVertUncovered, e₁] using hwy
        obtain ⟨C, hCmem, hCcov⟩ := h𝒞₁'.2 e₁ he₁
        have hwC : (⟨w, hwv⟩ : ({v}ᶜ : Set V)) ∈ C := (coversEdge_mk.mp hCcov).1
        have hexp : ∃ p ∈ C, IsPrisoner G v p.1 := ⟨⟨w, hwv⟩, hwC, hw_pris⟩
        refine ⟨_, by
          simp only [reconstructGramm3, Finset.mem_image]
          exact ⟨C, hCmem, rfl⟩, ?_⟩
        simp only [hexp, ↓reduceIte]
        exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self v _),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨⟨w, hwv⟩, hwC, rfl⟩))⟩
      · obtain ⟨p, hp_pris, hpw⟩ := hexit w hw_exit hvw_mem
        have hpv : p ≠ v := (isPrisoner_iff.mp hp_pris).1.ne.symm
        let e₁ : Sym2 ({v}ᶜ : Set V) := s(⟨p, hpv⟩, ⟨w, hwv⟩)
        have he₁ : e₁ ∈ deleteVertUncovered E' v := by
          simpa [deleteVertUncovered, e₁] using hpw
        obtain ⟨C, hCmem, hCcov⟩ := h𝒞₁'.2 e₁ he₁
        have hpC : (⟨p, hpv⟩ : ({v}ᶜ : Set V)) ∈ C := (coversEdge_mk.mp hCcov).1
        have hwC : (⟨w, hwv⟩ : ({v}ᶜ : Set V)) ∈ C := (coversEdge_mk.mp hCcov).2
        have hexp : ∃ q ∈ C, IsPrisoner G v q.1 := ⟨⟨p, hpv⟩, hpC, hp_pris⟩
        refine ⟨_, by
          simp only [reconstructGramm3, Finset.mem_image]
          exact ⟨C, hCmem, rfl⟩, ?_⟩
        simp only [hexp, ↓reduceIte]
        exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self v _),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨⟨w, hwv⟩, hwC, rfl⟩))⟩
    refine ⟨isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he ↦ ?_⟩, hcard⟩
    · simp only [reconstructGramm3, Finset.mem_image] at hD
      obtain ⟨C, hCmem, rfl⟩ := hD
      have hCmap : G.IsClique
          ((C.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
        rintro _ ha _ hb hne
        obtain ⟨a, haC, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
        obtain ⟨b, hbC, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
        exact h𝒞₁'.1 C hCmem haC hbC fun h ↦ hne (congrArg Subtype.val h)
      split_ifs with hp
      · obtain ⟨p, hpC, hpris_p⟩ := hp
        obtain ⟨hvp, hNp⟩ := isPrisoner_iff.mp hpris_p
        intro a ha b hb hne
        simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hne rfl).elim
        · obtain ⟨b', hb'C, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
          by_cases hbp : b' = p
          · exact hbp ▸ hvp
          · have hpb' : G.Adj p.1 b'.1 := h𝒞₁'.1 C hCmem hpC hb'C (Ne.symm hbp)
            rcases mem_closedNeighborSet.mp (hNp hpb') with hbv | hvb'
            · exact (b'.2 hbv).elim
            · exact hvb'
        · obtain ⟨a', ha'C, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
          by_cases hap : a' = p
          · exact (hap ▸ hvp).symm
          · have hpa' : G.Adj p.1 a'.1 := h𝒞₁'.1 C hCmem hpC ha'C (Ne.symm hap)
            rcases mem_closedNeighborSet.mp (hNp hpa') with hav | hva'
            · exact (a'.2 hav).elim
            · exact hva'.symm
        · exact hCmap ha hb hne
      · exact hCmap
    · induction e with
      | h a b =>
        by_cases hav : a = v
        · subst hav; exact hcov_inc b he
        · by_cases hbv : b = v
          · subst hbv
            obtain ⟨D, hDm, hDc⟩ := hcov_inc a (by simpa [Sym2.eq_swap] using he)
            exact ⟨D, hDm, by simpa [Sym2.eq_swap] using hDc⟩
          · let e₁ : Sym2 ({v}ᶜ : Set V) := s(⟨a, hav⟩, ⟨b, hbv⟩)
            have he₁ : e₁ ∈ deleteVertUncovered E' v := by
              simpa [deleteVertUncovered, e₁] using he
            obtain ⟨C, hCmem, hCcov⟩ := h𝒞₁'.2 e₁ he₁
            refine ⟨_, by
              simp only [reconstructGramm3, Finset.mem_image]
              exact ⟨C, hCmem, rfl⟩, ?_⟩
            have haM : a ∈ C.map ⟨Subtype.val, Subtype.val_injective⟩ :=
              Finset.mem_map.mpr ⟨⟨a, hav⟩, (coversEdge_mk.mp hCcov).1, rfl⟩
            have hbM : b ∈ C.map ⟨Subtype.val, Subtype.val_injective⟩ :=
              Finset.mem_map.mpr ⟨⟨b, hbv⟩, (coversEdge_mk.mp hCcov).2, rfl⟩
            split_ifs
            · exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem haM),
                Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbM)⟩
            · exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr haM, Finset.mem_coe.mpr hbM⟩
  have hnum : partialECCNum G E' =
      partialECCNum (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) := by
    refine le_antisymm ?_ ?_
    · refine le_partialECCNum_iff.mpr fun 𝒞₁ h𝒞₁ ↦ ?_
      obtain ⟨hL, hcard⟩ := hrecon_ok 𝒞₁ h𝒞₁
      exact hL.partialECCNum_le.trans (Nat.cast_le.mpr hcard)
    · refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
      obtain ⟨hR, hcard⟩ := isPartialECC_restrictCoverDeleteVert v h𝒞
      exact hR.partialECCNum_le.trans (Nat.cast_le.mpr hcard)
  refine ⟨hnum, fun 𝒞₁ hmin ↦ ?_⟩
  obtain ⟨hL, hcard⟩ := hrecon_ok 𝒞₁ hmin.isPartialECC
  refine isMinPartialECC_iff_card_eq_partialECCNum.mpr ⟨hL, le_antisymm ?_ hL.partialECCNum_le⟩
  calc ((reconstructGramm3 G v 𝒞₁).card : ℕ∞)
      ≤ (𝒞₁.card : ℕ∞) := Nat.cast_le.mpr hcard
    _ = partialECCNum (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered E' v) :=
          hmin.card_eq_partialECCNum
    _ = partialECCNum G E' := hnum.symm

/-- Corollary for uncovered graphs (`E' = G.edgeSet`): when no edges are pre-covered, plain
exit-to-prisoner adjacency suffices for ECC Reduction 3 (`red:gramm_3`). -/
theorem ecc_reduction_gramm_3_uncovered {G : SimpleGraph V} {v : V}
    (hpris : ∀ p : V, IsPrisoner G v p → ∃ y : V, y ≠ v ∧ G.Adj p y)
    (hexit : ∀ x : V, IsExit G v x → ∃ p : V, IsPrisoner G v p ∧ G.Adj p x) :
    eccNum G = partialECCNum (G.induce ({v}ᶜ : Set V)) (deleteVertUncovered G.edgeSet v) := by
  rw [eccNum_eq_partialECCNum]
  exact (ecc_reduction_gramm_3_repaired Set.Subset.rfl hpris (fun x hx _ ↦ hexit x hx)).1

/-- **Formalization note counterexample (`red:gramm_3`, `main.tex:711-714`)**: On a 5-vertex
partially-covered graph `(G, E')`, vertex `v = 0` has prisoners `{1, 2}` (each with an uncovered
edge `{1, 2} ∈ E'` not incident to `v`) and exit `3` (adjacent to prisoner `1`), yet `{1, 3}` is
already covered while `{0, 3} ∈ E'`, giving `θ_E(G - v, E'_del) = 2 < 3 = θ_E(G, E')`. -/
theorem ecc_reduction_gramm_3_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (E' : Set (Sym2 (Fin 5))) (_ : E' ⊆ G.edgeSet) (v : Fin 5),
      (∃ p : Fin 5, IsPrisoner G v p) ∧
      (∀ p : Fin 5, IsPrisoner G v p → ∃ y : Fin 5, y ≠ v ∧ s(p, y) ∈ E') ∧
      (∀ x : Fin 5, IsExit G v x → ∃ p : Fin 5, IsPrisoner G v p ∧ G.Adj x p) ∧
      partialECCNum (G.induce ({v}ᶜ : Set (Fin 5))) (deleteVertUncovered E' v) <
        partialECCNum G E' := by
  classical
  let edges : Finset (Sym2 (Fin 5)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(3, 4)}
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet (edges : Set (Sym2 (Fin 5)))
  let E' : Set (Sym2 (Fin 5)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(3, 4)}
  have hE' : E' ⊆ G.edgeSet := by
    intro e he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [edges], by decide⟩
  have hadj_iff : ∀ a b : Fin 5, G.Adj a b ↔ s(a, b) ∈ edges ∧ a ≠ b := fun a b ↦ by
    simp [G, fromEdgeSet_adj]
  have hpris1 : IsPrisoner G 0 1 := by
    refine isPrisoner_iff.mpr ⟨(hadj_iff 0 1).mpr ⟨by simp [edges], by decide⟩, fun u hu ↦ ?_⟩
    have h1u := (hadj_iff 1 u).mp hu
    fin_cases u
    · exact mem_closedNeighborSet.mpr (Or.inl rfl)
    · exact (h1u.2 rfl).elim
    · exact mem_closedNeighborSet.mpr (Or.inr ((hadj_iff 0 2).mpr ⟨by simp [edges], by decide⟩))
    · exact mem_closedNeighborSet.mpr (Or.inr ((hadj_iff 0 3).mpr ⟨by simp [edges], by decide⟩))
    · exfalso; exact absurd h1u.1 (by decide)
  have hpris_all : ∀ p : Fin 5, IsPrisoner G 0 p → ∃ y : Fin 5, y ≠ 0 ∧ s(p, y) ∈ E' := by
    intro p hp
    have h0p := (hadj_iff 0 p).mp (isPrisoner_iff.mp hp).1
    fin_cases p
    · exact (h0p.2 rfl).elim
    · exact ⟨2, by decide, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨1, by decide, Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))⟩
    · exfalso
      have h4 : (4 : Fin 5) ∈ G.neighborSet 3 :=
        (hadj_iff 3 4).mpr ⟨by simp [edges], by decide⟩
      rcases mem_closedNeighborSet.mp ((isPrisoner_iff.mp hp).2 h4) with h40 | h04
      · exact absurd h40 (by decide)
      · exact absurd ((hadj_iff 0 4).mp h04).1 (by decide)
    · exfalso; exact absurd h0p.1 (by decide)
  have hexit_all : ∀ x : Fin 5, IsExit G 0 x → ∃ p : Fin 5, IsPrisoner G 0 p ∧ G.Adj x p := by
    intro x hx
    have h0x := (hadj_iff 0 x).mp (isExit_iff.mp hx).1
    fin_cases x
    · exact (h0x.2 rfl).elim
    · exfalso
      obtain ⟨w, hw, hwnot⟩ := (isExit_iff.mp hx).2
      exact hwnot ((isPrisoner_iff.mp hpris1).2 hw)
    · exfalso
      obtain ⟨w, hw, hwnot⟩ := (isExit_iff.mp hx).2
      have h2w := (hadj_iff 2 w).mp hw
      fin_cases w
      · exact hwnot (mem_closedNeighborSet.mpr (Or.inl rfl))
      · exact hwnot (mem_closedNeighborSet.mpr
          (Or.inr ((hadj_iff 0 1).mpr ⟨by simp [edges], by decide⟩)))
      · exact h2w.2 rfl
      · exact absurd h2w.1 (by decide)
      · exact absurd h2w.1 (by decide)
    · exact ⟨1, hpris1, (hadj_iff 3 1).mpr ⟨by simp [edges, Sym2.eq_swap], by decide⟩⟩
    · exfalso; exact absurd h0x.1 (by decide)
  let v1 : ({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨1, by decide⟩
  let v2 : ({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨2, by decide⟩
  let v3 : ({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨3, by decide⟩
  let v4 : ({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨4, by decide⟩
  let 𝒞₁ : Finset (Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5))) := {{v1, v2}, {v3, v4}}
  have h𝒞₁ :
      IsPartialECC (G.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))) (deleteVertUncovered E' 0) 𝒞₁ := by
    refine isPartialECC_iff.mpr ⟨fun C hC ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC2
      · intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact (hadj_iff 1 2).mpr ⟨by simp [edges], by decide⟩
        · exact (hadj_iff 2 1).mpr ⟨by simp [edges, Sym2.eq_swap], by decide⟩
        · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp hC2]
        intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact (hadj_iff 3 4).mpr ⟨by simp [edges], by decide⟩
        · exact (hadj_iff 4 3).mpr ⟨by simp [edges, Sym2.eq_swap], by decide⟩
        · exact (hne rfl).elim
    · induction e with
      | h a b =>
        have hmem : s(a.1, b.1) ∈ E' := mem_deleteVertUncovered.mp he
        rcases hmem with h01 | h02 | h03 | h12 | h34
        · exfalso; rcases Sym2.eq_iff.mp h01 with ⟨ha0, _⟩ | ⟨_, hb0⟩
          · exact a.2 ha0
          · exact b.2 hb0
        · exfalso; rcases Sym2.eq_iff.mp h02 with ⟨ha0, _⟩ | ⟨_, hb0⟩
          · exact a.2 ha0
          · exact b.2 hb0
        · exfalso; rcases Sym2.eq_iff.mp h03 with ⟨ha0, _⟩ | ⟨_, hb0⟩
          · exact a.2 ha0
          · exact b.2 hb0
        · refine ⟨{v1, v2}, Finset.mem_insert_self _ _, coversEdge_mk.mpr ?_⟩
          rcases Sym2.eq_iff.mp h12 with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
          · have ha' : a = v1 := Subtype.ext ha1
            have hb' : b = v2 := Subtype.ext hb2
            exact ⟨by simp [ha'], by simp [hb']⟩
          · have ha' : a = v2 := Subtype.ext ha2
            have hb' : b = v1 := Subtype.ext hb1
            exact ⟨by simp [ha'], by simp [hb']⟩
        · refine ⟨{v3, v4}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            coversEdge_mk.mpr ?_⟩
          rcases Sym2.eq_iff.mp h34 with ⟨ha3, hb4⟩ | ⟨ha4, hb3⟩
          · have ha' : a = v3 := Subtype.ext ha3
            have hb' : b = v4 := Subtype.ext hb4
            exact ⟨by simp [ha'], by simp [hb']⟩
          · have ha' : a = v4 := Subtype.ext ha4
            have hb' : b = v3 := Subtype.ext hb3
            exact ⟨by simp [ha'], by simp [hb']⟩
  have hle2 : partialECCNum (G.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5)))
      (deleteVertUncovered E' 0) ≤ 2 := by
    have hcard_le : 𝒞₁.card ≤ 2 := by
      have h1 := Finset.card_insert_le ({v1, v2} : Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5)))
        ({{v3, v4}} : Finset (Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5))))
      simpa [𝒞₁] using h1
    exact h𝒞₁.partialECCNum_le.trans (Nat.cast_le.mpr hcard_le)
  have hge3 : (3 : ℕ∞) ≤ partialECCNum G E' := by
    refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
    have h𝒞' := isPartialECC_iff.mp h𝒞
    obtain ⟨C12, hC12m, hC12c⟩ := h𝒞'.2 s(1, 2) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨C03, hC03m, hC03c⟩ := h𝒞'.2 s(0, 3) (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨C34, hC34m, hC34c⟩ := h𝒞'.2 s(3, 4) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hne1 : C12 ≠ C03 := fun h ↦ by
      have h2 : (2 : Fin 5) ∈ (C03 : Set (Fin 5)) := h ▸ (coversEdge_mk.mp hC12c).2
      have h3 : (3 : Fin 5) ∈ (C03 : Set (Fin 5)) := (coversEdge_mk.mp hC03c).2
      exact absurd ((hadj_iff 2 3).mp (h𝒞'.1 C03 hC03m h2 h3 (by decide))).1 (by decide)
    have hne2 : C12 ≠ C34 := fun h ↦ by
      have h2 : (2 : Fin 5) ∈ (C34 : Set (Fin 5)) := h ▸ (coversEdge_mk.mp hC12c).2
      have h4 : (4 : Fin 5) ∈ (C34 : Set (Fin 5)) := (coversEdge_mk.mp hC34c).2
      exact absurd ((hadj_iff 2 4).mp (h𝒞'.1 C34 hC34m h2 h4 (by decide))).1 (by decide)
    have hne3 : C03 ≠ C34 := fun h ↦ by
      have h0 : (0 : Fin 5) ∈ (C34 : Set (Fin 5)) := h ▸ (coversEdge_mk.mp hC03c).1
      have h4 : (4 : Fin 5) ∈ (C34 : Set (Fin 5)) := (coversEdge_mk.mp hC34c).2
      exact absurd ((hadj_iff 0 4).mp (h𝒞'.1 C34 hC34m h0 h4 (by decide))).1 (by decide)
    have hsub : ({C12, C03, C34} : Finset (Finset (Fin 5))) ⊆ 𝒞 := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> assumption
    have hcard3 : ({C12, C03, C34} : Finset (Finset (Fin 5))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    exact Nat.cast_le.mpr (hcard3.symm.le.trans (Finset.card_le_card hsub))
  refine ⟨G, E', hE', 0, ⟨1, hpris1⟩, hpris_all, hexit_all, ?_⟩
  exact lt_of_le_of_lt hle2 (lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hge3)

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (h : ¬ (a ∈ S ∧ b ∈ S)) : (S ∩ {a, b}).card ≤ 1 := by
  by_cases ha : a ∈ S
  · have hb : b ∉ S := fun hb' ↦ h ⟨ha, hb'⟩
    have hsub : S ∩ {a, b} ⊆ {a} := fun x hx ↦ by
      obtain ⟨hxS, hxab⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab ⊢
      rcases hxab with rfl | rfl
      · rfl
      · exact (hb hxS).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : S ∩ {a, b} ⊆ {b} := fun x hx ↦ by
      obtain ⟨hxS, hxab⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab ⊢
      rcases hxab with rfl | rfl
      · exact (ha hxS).elim
      · rfl
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_le_three_of_three_pairs {α : Type*} [DecidableEq α] {S : Finset α}
    {a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hsub : S ⊆ {a₁, b₁} ∪ ({a₂, b₂} ∪ {a₃, b₃}))
    (h1 : ¬ (a₁ ∈ S ∧ b₁ ∈ S)) (h2 : ¬ (a₂ ∈ S ∧ b₂ ∈ S)) (h3 : ¬ (a₃ ∈ S ∧ b₃ ∈ S)) :
    S.card ≤ 3 := by
  have hunion : S = (S ∩ {a₁, b₁}) ∪ ((S ∩ {a₂, b₂}) ∪ (S ∩ {a₃, b₃})) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have := hsub hx
      simp only [Finset.mem_union] at this
      tauto
    · tauto
  rw [hunion]
  have hc1 := card_inter_pair_le_one h1
  have hc2 := card_inter_pair_le_one h2
  have hc3 := card_inter_pair_le_one h3
  have hu1 := Finset.card_union_le (S ∩ {a₁, b₁}) ((S ∩ {a₂, b₂}) ∪ (S ∩ {a₃, b₃}))
  have hu2 := Finset.card_union_le (S ∩ {a₂, b₂}) (S ∩ {a₃, b₃})
  omega

private def octaAdjBool (a b : Fin 13) : Bool :=
  let i := a.val
  let j := b.val
  if i == j then false
  else if i == 0 then j ≤ 7
  else if j == 0 then i ≤ 7
  else if (1 ≤ i && i ≤ 6) && (1 ≤ j && j ≤ 6) then
    !((i == 1 && j == 2) || (i == 2 && j == 1) || (i == 3 && j == 4) ||
      (i == 4 && j == 3) || (i == 5 && j == 6) || (i == 6 && j == 5))
  else if (7 ≤ i && i ≤ 12) && (7 ≤ j && j ≤ 12) then
    !((i == 7 && j == 8) || (i == 8 && j == 7) || (i == 9 && j == 10) ||
      (i == 10 && j == 9) || (i == 11 && j == 12) || (i == 12 && j == 11))
  else (i == 7 && (j == 1 || j == 2)) || (j == 7 && (i == 1 || i == 2))

private def octaNonAdjPair (u w : Fin 13) : Fin 13 × Fin 13 :=
  let i := u.val
  let j := w.val
  if i == 0 || j == 0 then
    let k := if i == 0 then j else i
    if k == 1 || k == 2 then (3, 4) else (1, 2)
  else if 1 ≤ i && i ≤ 6 then
    if (i == 1 || i == 2 || j == 1 || j == 2) then
      if (i == 3 || i == 4 || j == 3 || j == 4) then (5, 6) else (3, 4)
    else (1, 2)
  else
    if (i == 7 || i == 8 || j == 7 || j == 8) then
      if (i == 9 || i == 10 || j == 9 || j == 10) then (11, 12) else (9, 10)
    else (7, 8)

/-- **Stronger formalization note counterexample (`red:gramm_3`, `main.tex:711-716`)**: Even when
ECC Reductions 1 and 2 have been exhaustively applied (every vertex has an uncovered incident
edge, and no uncovered edge has a clique common neighborhood), plain exit-to-prisoner adjacency
still fails on a 13-vertex graph formed by joining vertex `v = 0` to an octahedron `K` of
prisoners (`1..6`) and an exit `7` in a second octahedron `K'` (`7..12`) with covered edges
`{1, 7}, {2, 7}`, yielding `θ_E(G - v, E'_del) ≤ 8 < 9 ≤ θ_E(G, E')`. -/
theorem ecc_reduction_gramm_3_counterexample_exhaustive_gramm12 :
    ∃ (G : SimpleGraph (Fin 13)) (E' : Set (Sym2 (Fin 13))) (_ : E' ⊆ G.edgeSet) (v : Fin 13),
      (∀ w : Fin 13, ∃ e ∈ E', w ∈ e) ∧
      (∀ u w : Fin 13, s(u, w) ∈ E' → ¬ G.IsClique (G.commonNeighbors u w)) ∧
      (∃ p : Fin 13, IsPrisoner G v p) ∧
      (∀ p : Fin 13, IsPrisoner G v p → ∃ y : Fin 13, y ≠ v ∧ s(p, y) ∈ E') ∧
      (∀ x : Fin 13, IsExit G v x → ∃ p : Fin 13, IsPrisoner G v p ∧ G.Adj x p) ∧
      partialECCNum (G.induce ({v}ᶜ : Set (Fin 13))) (deleteVertUncovered E' v) <
        partialECCNum G E' := by
  classical
  have hsymm : ∀ a b : Fin 13, octaAdjBool a b = true → octaAdjBool b a = true := by decide
  have hirr : ∀ a : Fin 13, octaAdjBool a a ≠ true := by decide
  let G : SimpleGraph (Fin 13) :=
    { Adj := fun a b ↦ octaAdjBool a b = true
      symm := ⟨hsymm⟩
      loopless := ⟨hirr⟩ }
  let E' : Set (Sym2 (Fin 13)) := G.edgeSet \ {s(1, 7), s(2, 7)}
  have hE' : E' ⊆ G.edgeSet := Set.sdiff_subset
  have hmemE' : ∀ a b : Fin 13, s(a, b) ∈ E' ↔
      octaAdjBool a b = true ∧ s(a, b) ≠ s(1, 7) ∧ s(a, b) ≠ s(2, 7) := fun a b ↦ by
    simp only [E', Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, G]
  -- Reduction 1 inapplicable: every vertex has an uncovered incident edge.
  have hno_red1 : ∀ w : Fin 13, ∃ e ∈ E', w ∈ e := by
    have hdec : ∀ w : Fin 13, ∃ u : Fin 13,
        octaAdjBool w u = true ∧ s(w, u) ≠ s(1, 7) ∧ s(w, u) ≠ s(2, 7) := by decide
    intro w
    obtain ⟨u, hu⟩ := hdec w
    exact ⟨s(w, u), (hmemE' w u).mpr hu, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  -- Reduction 2 inapplicable: explicit non-adjacent common-neighbor witness `octaNonAdjPair`.
  have hno_red2 : ∀ u w : Fin 13, s(u, w) ∈ E' → ¬ G.IsClique (G.commonNeighbors u w) := by
    have hdec : ∀ u w : Fin 13,
        (octaAdjBool u w = true ∧ s(u, w) ≠ s(1, 7) ∧ s(u, w) ≠ s(2, 7)) →
        let p := octaNonAdjPair u w
        p.1 ≠ p.2 ∧ octaAdjBool u p.1 = true ∧ octaAdjBool w p.1 = true ∧
          octaAdjBool u p.2 = true ∧ octaAdjBool w p.2 = true ∧ octaAdjBool p.1 p.2 = false := by
      decide
    intro u w huw hcl
    obtain ⟨hab, hua, hwa, hub, hwb, hnab⟩ := hdec u w ((hmemE' u w).mp huw)
    have hadj : G.Adj (octaNonAdjPair u w).1 (octaNonAdjPair u w).2 :=
      hcl ⟨hua, hwa⟩ ⟨hub, hwb⟩ hab
    change octaAdjBool _ _ = true at hadj
    rw [hnab] at hadj
    exact Bool.false_ne_true hadj
  -- Prisoners are `1..6`; unique exit is `7`.
  have hpris_iff : ∀ p : Fin 13, IsPrisoner G 0 p ↔ 1 ≤ p.val ∧ p.val ≤ 6 := by
    have h1 : ∀ p : Fin 13, (1 ≤ p.val ∧ p.val ≤ 6) →
        octaAdjBool 0 p = true ∧
        ∀ u : Fin 13, octaAdjBool p u = true → u = 0 ∨ octaAdjBool 0 u = true := by decide
    have h2 : ∀ p : Fin 13, ¬ (1 ≤ p.val ∧ p.val ≤ 6) →
        octaAdjBool 0 p = false ∨
        ∃ u : Fin 13, octaAdjBool p u = true ∧ u ≠ 0 ∧ octaAdjBool 0 u = false := by decide
    intro p
    constructor
    · intro hp
      by_contra hnot
      obtain ⟨h0p, hNp⟩ := isPrisoner_iff.mp hp
      rcases h2 p hnot with hfalse | ⟨u, hpu, hu0, h0u⟩
      · change octaAdjBool 0 p = true at h0p; rw [hfalse] at h0p; exact Bool.false_ne_true h0p
      · rcases mem_closedNeighborSet.mp (hNp hpu) with rfl | hadj0u
        · exact hu0 rfl
        · change octaAdjBool 0 u = true at hadj0u
          rw [h0u] at hadj0u
          exact Bool.false_ne_true hadj0u
    · intro hp
      obtain ⟨h0p, hall⟩ := h1 p hp
      exact isPrisoner_iff.mpr ⟨h0p, fun u hu ↦ mem_closedNeighborSet.mpr (hall u hu)⟩
  have hpris1 : IsPrisoner G 0 1 := (hpris_iff 1).mpr (by decide)
  have hpris_uncov : ∀ p : Fin 13, IsPrisoner G 0 p → ∃ y : Fin 13, y ≠ 0 ∧ s(p, y) ∈ E' := by
    have hdec : ∀ p : Fin 13, (1 ≤ p.val ∧ p.val ≤ 6) →
        ∃ y : Fin 13, y ≠ 0 ∧ octaAdjBool p y = true ∧ s(p, y) ≠ s(1, 7) ∧ s(p, y) ≠ s(2, 7) := by
      decide
    intro p hp
    obtain ⟨y, hy0, hpy⟩ := hdec p ((hpris_iff p).mp hp)
    exact ⟨y, hy0, (hmemE' p y).mpr hpy⟩
  have hexit_adj : ∀ x : Fin 13, IsExit G 0 x → ∃ p : Fin 13, IsPrisoner G 0 p ∧ G.Adj x p := by
    have hdec : ∀ x : Fin 13, x ≠ 7 → octaAdjBool 0 x = true →
        ∀ w : Fin 13, octaAdjBool x w = true → w = 0 ∨ octaAdjBool 0 w = true := by decide
    intro x hx
    obtain ⟨h0x, ⟨u, hxu, hunot⟩⟩ := isExit_iff.mp hx
    have hx7 : x = 7 := by
      by_contra hne7
      exact hunot (mem_closedNeighborSet.mpr (hdec x hne7 h0x u hxu))
    subst hx7
    exact ⟨1, hpris1, show octaAdjBool 7 1 = true by decide⟩
  -- Upper bound: `partialECCNum (G - 0) E'_del ≤ 8` via 4 triangles in K and 4 triangles in K'.
  let lift : Fin 13 → ({(0 : Fin 13)}ᶜ : Set (Fin 13)) :=
    fun i ↦ if h : i ≠ 0 then ⟨i, h⟩ else ⟨1, by decide⟩
  have hlift : ∀ (i : Fin 13) (hi : i ≠ 0), (lift i).1 = i := fun i hi ↦ by
    dsimp only [lift]
    split_ifs
    rfl
  let tri : Fin 13 → Fin 13 → Fin 13 → Finset ({(0 : Fin 13)}ᶜ : Set (Fin 13)) :=
    fun a b c ↦ {lift a, lift b, lift c}
  let 𝒞₁ : Finset (Finset ({(0 : Fin 13)}ᶜ : Set (Fin 13))) :=
    {tri 1 3 5, tri 1 4 6, tri 2 3 6, tri 2 4 5,
     tri 7 9 11, tri 7 10 12, tri 8 9 12, tri 8 10 11}
  have h𝒞₁_card : 𝒞₁.card ≤ 8 := by
    repeat' refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simp
  have htri : ∀ a b c : Fin 13, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      octaAdjBool a b = true → octaAdjBool a c = true → octaAdjBool b c = true →
      (G.induce ({(0 : Fin 13)}ᶜ : Set (Fin 13))).IsClique ((tri a b c : Finset _) : Set _) := by
    intro a b c ha hb hc hab hac hbc x hx y hy hne
    simp only [tri, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact (hne rfl).elim
      | (change octaAdjBool (lift _).1 (lift _).1 = true
         rw [hlift _ ‹_›, hlift _ ‹_›]
         first | assumption | exact hsymm _ _ ‹_›)
  have h𝒞₁_cl : ∀ C ∈ 𝒞₁, (G.induce ({(0 : Fin 13)}ᶜ : Set (Fin 13))).IsClique (C : Set _) := by
    intro C hC
    simp only [𝒞₁, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact htri _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h𝒞₁_cov : ∀ e ∈ deleteVertUncovered E' 0,
      ∃ C ∈ 𝒞₁, CoversEdge (C : Set ({(0 : Fin 13)}ᶜ : Set (Fin 13))) e := by
    let rawTris : List (Fin 13 × Fin 13 × Fin 13) :=
      [(1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5),
       (7, 9, 11), (7, 10, 12), (8, 9, 12), (8, 10, 11)]
    have hdec : ∀ a b : Fin 13, a ≠ 0 → b ≠ 0 →
        octaAdjBool a b = true →
        ¬ ((a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1)) →
        ¬ ((a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2)) →
        ∃ t ∈ rawTris, (a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) ∧
          (b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) := by decide
    have hraw_mem : ∀ t ∈ rawTris, tri t.1 t.2.1 t.2.2 ∈ 𝒞₁ := by
      intro t ht
      simp only [rawTris, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [𝒞₁]
    intro e he
    induction e with
    | h a b =>
      obtain ⟨hab, hne17, hne27⟩ := (hmemE' a.1 b.1).mp (mem_deleteVertUncovered.mp he)
      have h17 : ¬ ((a.1 = 1 ∧ b.1 = 7) ∨ (a.1 = 7 ∧ b.1 = 1)) :=
        fun h ↦ hne17 (Sym2.eq_iff.mpr h)
      have h27 : ¬ ((a.1 = 2 ∧ b.1 = 7) ∨ (a.1 = 7 ∧ b.1 = 2)) :=
        fun h ↦ hne27 (Sym2.eq_iff.mpr h)
      obtain ⟨t, ht, ha_t, hb_t⟩ := hdec a.1 b.1 a.2 b.2 hab h17 h27
      have ha_eq : lift a.1 = a := Subtype.ext (hlift a.1 a.2)
      have hb_eq : lift b.1 = b := Subtype.ext (hlift b.1 b.2)
      refine ⟨tri t.1 t.2.1 t.2.2, hraw_mem t ht, coversEdge_mk.mpr ⟨?_, ?_⟩⟩
      · rcases ha_t with h | h | h <;> rw [← ha_eq, h] <;> simp [tri]
      · rcases hb_t with h | h | h <;> rw [← hb_eq, h] <;> simp [tri]
  have hle8 : partialECCNum (G.induce ({(0 : Fin 13)}ᶜ : Set (Fin 13)))
      (deleteVertUncovered E' 0) ≤ 8 :=
    (isPartialECC_iff.mpr ⟨h𝒞₁_cl, h𝒞₁_cov⟩).partialECCNum_le.trans (Nat.cast_le.mpr h𝒞₁_card)
  -- Lower bound: `9 ≤ partialECCNum G E'` via explicit 12-edge sets `EK`, `EK'` and `{0, 7}`.
  let EK : Finset (Sym2 (Fin 13)) :=
    {s(1, 3), s(1, 4), s(1, 5), s(1, 6), s(2, 3), s(2, 4),
     s(2, 5), s(2, 6), s(3, 5), s(3, 6), s(4, 5), s(4, 6)}
  let EK' : Finset (Sym2 (Fin 13)) :=
    {s(7, 9), s(7, 10), s(7, 11), s(7, 12), s(8, 9), s(8, 10),
     s(8, 11), s(8, 12), s(9, 11), s(9, 12), s(10, 11), s(10, 12)}
  have hEK_card : EK.card = 12 := by decide
  have hEK'_card : EK'.card = 12 := by decide
  have hmk_K : ∀ a b : Fin 13, octaAdjBool a b = true →
      1 ≤ a.val → a.val ≤ 6 → 1 ≤ b.val → b.val ≤ 6 →
      s(a, b) ∈ E' ∧ ¬ (s(a, b) : Sym2 (Fin 13)).IsDiag ∧
        ∀ v ∈ s(a, b), 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro a b hab ha1 ha6 hb1 hb6
    refine ⟨(hmemE' a b).mpr ⟨hab, ?_, ?_⟩, ?_, fun v hv ↦ ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
    · rw [Sym2.mk_isDiag_iff]; rintro rfl; exact hirr a hab
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hmk_K' : ∀ a b : Fin 13, octaAdjBool a b = true →
      7 ≤ a.val → a.val ≤ 12 → 7 ≤ b.val → b.val ≤ 12 →
      s(a, b) ∈ E' ∧ ¬ (s(a, b) : Sym2 (Fin 13)).IsDiag ∧
        ∀ v ∈ s(a, b), 7 ≤ v.val ∧ v.val ≤ 12 := by
    intro a b hab ha7 ha12 hb7 hb12
    refine ⟨(hmemE' a b).mpr ⟨hab, ?_, ?_⟩, ?_, fun v hv ↦ ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
    · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
    · rw [Sym2.mk_isDiag_iff]; rintro rfl; exact hirr a hab
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hEK_props : ∀ e ∈ EK, e ∈ E' ∧ ¬ e.IsDiag ∧ ∀ v ∈ e, 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro e he
    simp only [EK, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hmk_K _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEK'_props : ∀ e ∈ EK', e ∈ E' ∧ ¬ e.IsDiag ∧ ∀ v ∈ e, 7 ≤ v.val ∧ v.val ≤ 12 := by
    intro e he
    simp only [EK', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hmk_K' _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hblkK : ∀ v : Fin 13, 1 ≤ v.val ∧ v.val ≤ 6 →
      v ∈ ({1, 2} : Finset (Fin 13)) ∪ ({3, 4} ∪ {5, 6}) := by decide
  have hblkK' : ∀ v : Fin 13, 7 ≤ v.val ∧ v.val ≤ 12 →
      v ∈ ({7, 8} : Finset (Fin 13)) ∪ ({9, 10} ∪ {11, 12}) := by decide
  have h07_in : s((0 : Fin 13), 7) ∈ E' := (hmemE' 0 7).mpr (by decide)
  -- Cross-block adjacency facts (at most 169 pairs each, instant for `decide`).
  have hcross_eq7 : ∀ a c : Fin 13,
      1 ≤ a.val → a.val ≤ 6 → 7 ≤ c.val → c.val ≤ 12 →
      octaAdjBool a c = true → (a = 1 ∨ a = 2) ∧ c = 7 := by decide
  have hzero_K' : ∀ c : Fin 13, 7 ≤ c.val → c.val ≤ 12 → octaAdjBool 0 c = true → c = 7 := by
    decide
  have hcov_card_le : ∀ (S : Finset (Fin 13)) (E0 : Finset (Sym2 (Fin 13))),
      (∀ e ∈ E0, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S) → S.card ≤ 3 → E0.card ≤ 3 := by
    intro S E0 hE0 hScard
    have hmaps : Set.MapsTo Sym2.toFinset (E0 : Set (Sym2 (Fin 13)))
        (S.powersetCard 2 : Set (Finset (Fin 13))) := fun e he ↦ by
      obtain ⟨hnd, hsubS⟩ := hE0 e he
      exact Finset.mem_powersetCard.mpr
        ⟨fun v hv ↦ hsubS v (Sym2.mem_toFinset.mp hv), Sym2.card_toFinset_of_not_isDiag e hnd⟩
    have hinj : Set.InjOn Sym2.toFinset (E0 : Set (Sym2 (Fin 13))) := fun e₁ _ e₂ _ heq ↦ by
      induction e₁ with
      | h x y =>
        induction e₂ with
        | h w z =>
          simp only [Sym2.toFinset_mk_eq] at heq
          have hx : x ∈ ({w, z} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_self x {y}
          have hy : y ∈ ({w, z} : Finset (Fin 13)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          have hw : w ∈ ({x, y} : Finset (Fin 13)) := heq.symm ▸ Finset.mem_insert_self w {z}
          have hz : z ∈ ({x, y} : Finset (Fin 13)) :=
            heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hw hz
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rcases hz with rfl | rfl <;> rfl
          · rfl
          · exact Sym2.eq_swap
          · rcases hw with rfl | rfl <;> rfl
    calc E0.card
        ≤ (S.powersetCard 2).card := Finset.card_le_card_of_injOn Sym2.toFinset hmaps hinj
      _ = S.card.choose 2 := Finset.card_powersetCard 2 S
      _ ≤ (3 : ℕ).choose 2 := Nat.choose_le_choose 2 hScard
      _ = 3 := by decide
  have hcl_bound : ∀ C : Finset (Fin 13), G.IsClique (C : Set (Fin 13)) →
      let covK := EK.filter fun e ↦ ∀ v ∈ e, v ∈ C
      let covK' := EK'.filter fun e ↦ ∀ v ∈ e, v ∈ C
      covK.card ≤ 3 ∧ covK'.card ≤ 3 ∧
      (covK.Nonempty → covK' = ∅ ∧ ¬ ((0 : Fin 13) ∈ C ∧ (7 : Fin 13) ∈ C)) ∧
      (covK'.Nonempty → covK = ∅ ∧ ¬ ((0 : Fin 13) ∈ C ∧ (7 : Fin 13) ∈ C)) := by
    intro C hC
    let CK := C.filter fun v : Fin 13 ↦ 1 ≤ v.val ∧ v.val ≤ 6
    let CK' := C.filter fun v : Fin 13 ↦ 7 ≤ v.val ∧ v.val ≤ 12
    have hK_le : CK.card ≤ 3 := card_le_three_of_three_pairs
      (fun v hv ↦ hblkK v (Finset.mem_filter.mp hv).2)
      (fun ⟨h1, h2⟩ ↦ Bool.false_ne_true (show octaAdjBool 1 2 = true from
        hC (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (by decide)))
      (fun ⟨h1, h2⟩ ↦ Bool.false_ne_true (show octaAdjBool 3 4 = true from
        hC (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (by decide)))
      (fun ⟨h1, h2⟩ ↦ Bool.false_ne_true (show octaAdjBool 5 6 = true from
        hC (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (by decide)))
    have hK'_le : CK'.card ≤ 3 := card_le_three_of_three_pairs
      (fun v hv ↦ hblkK' v (Finset.mem_filter.mp hv).2)
      (fun ⟨h1, h2⟩ ↦ Bool.false_ne_true (show octaAdjBool 7 8 = true from
        hC (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (by decide)))
      (fun ⟨h1, h2⟩ ↦ Bool.false_ne_true (show octaAdjBool 9 10 = true from
        hC (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (by decide)))
      (fun ⟨h1, h2⟩ ↦ Bool.false_ne_true (show octaAdjBool 11 12 = true from
        hC (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 (by decide)))
    have hcovK_le : (EK.filter fun e ↦ ∀ v ∈ e, v ∈ C).card ≤ 3 :=
      hcov_card_le CK _ (fun e he ↦ by
        obtain ⟨heK, hsubC⟩ := Finset.mem_filter.mp he
        obtain ⟨_, hnd, hblk⟩ := hEK_props e heK
        exact ⟨hnd, fun v hv ↦ Finset.mem_filter.mpr ⟨hsubC v hv, hblk v hv⟩⟩) hK_le
    have hcovK'_le : (EK'.filter fun e ↦ ∀ v ∈ e, v ∈ C).card ≤ 3 :=
      hcov_card_le CK' _ (fun e he ↦ by
        obtain ⟨heK', hsubC⟩ := Finset.mem_filter.mp he
        obtain ⟨_, hnd, hblk⟩ := hEK'_props e heK'
        exact ⟨hnd, fun v hv ↦ Finset.mem_filter.mpr ⟨hsubC v hv, hblk v hv⟩⟩) hK'_le
    have hno_cross : ∀ e1 ∈ EK.filter (fun e ↦ ∀ v ∈ e, v ∈ C),
        ∀ c ∈ C, 7 ≤ c.val → c.val ≤ 12 → False := by
      intro e1 h1 c hcC hc7 hc12
      obtain ⟨he1K, hsub1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hnd, hblk⟩ := hEK_props e1 he1K
      induction e1 with
      | h a b =>
        have hab_ne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have haC : a ∈ C := hsub1 a (Sym2.mem_iff.mpr (Or.inl rfl))
        have hbC : b ∈ C := hsub1 b (Sym2.mem_iff.mpr (Or.inr rfl))
        have haB := hblk a (Sym2.mem_iff.mpr (Or.inl rfl))
        have hbB := hblk b (Sym2.mem_iff.mpr (Or.inr rfl))
        have ha12 := (hcross_eq7 a c haB.1 haB.2 hc7 hc12 (hC haC hcC (by omega))).1
        have hb12 := (hcross_eq7 b c hbB.1 hbB.2 hc7 hc12 (hC hbC hcC (by omega))).1
        have hadj_ab : octaAdjBool a b = true := hC haC hbC hab_ne
        rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
        · exact hab_ne rfl
        · exact Bool.false_ne_true hadj_ab
        · exact Bool.false_ne_true hadj_ab
        · exact hab_ne rfl
    have hno0_K' : ∀ e2 ∈ EK'.filter (fun e ↦ ∀ v ∈ e, v ∈ C), (0 : Fin 13) ∉ C := by
      intro e2 h2 h0C
      obtain ⟨he2K', hsub2⟩ := Finset.mem_filter.mp h2
      obtain ⟨_, hnd, hblk⟩ := hEK'_props e2 he2K'
      induction e2 with
      | h c d =>
        have hcd_ne : c ≠ d := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hcC : c ∈ C := hsub2 c (Sym2.mem_iff.mpr (Or.inl rfl))
        have hdC : d ∈ C := hsub2 d (Sym2.mem_iff.mpr (Or.inr rfl))
        have hcB := hblk c (Sym2.mem_iff.mpr (Or.inl rfl))
        have hdB := hblk d (Sym2.mem_iff.mpr (Or.inr rfl))
        have hc7 := hzero_K' c hcB.1 hcB.2 (hC h0C hcC (by omega))
        have hd7 := hzero_K' d hdB.1 hdB.2 (hC h0C hdC (by omega))
        exact hcd_ne (hc7.trans hd7.symm)
    refine ⟨hcovK_le, hcovK'_le, ?_, ?_⟩
    · rintro ⟨e1, h1⟩
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun e2 h2 ↦ ?_,
        fun ⟨_, h7C⟩ ↦ hno_cross e1 h1 7 h7C (by decide) (by decide)⟩
      obtain ⟨he2K', hsub2⟩ := Finset.mem_filter.mp h2
      obtain ⟨_, _, hblk⟩ := hEK'_props e2 he2K'
      induction e2 with
      | h c _ =>
        have hcB := hblk c (Sym2.mem_iff.mpr (Or.inl rfl))
        exact hno_cross e1 h1 c (hsub2 c (Sym2.mem_iff.mpr (Or.inl rfl))) hcB.1 hcB.2
    · rintro ⟨e2, h2⟩
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun e1 h1 ↦ ?_,
        fun ⟨h0C, _⟩ ↦ hno0_K' e2 h2 h0C⟩
      obtain ⟨he2K', hsub2⟩ := Finset.mem_filter.mp h2
      obtain ⟨_, _, hblk⟩ := hEK'_props e2 he2K'
      induction e2 with
      | h c _ =>
        have hcB := hblk c (Sym2.mem_iff.mpr (Or.inl rfl))
        exact hno_cross e1 h1 c (hsub2 c (Sym2.mem_iff.mpr (Or.inl rfl))) hcB.1 hcB.2
  have hge9 : (9 : ℕ∞) ≤ partialECCNum G E' := by
    refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
    have h𝒞' := isPartialECC_iff.mp h𝒞
    let 𝒞K := 𝒞.filter fun C ↦ (EK.filter fun e ↦ ∀ v ∈ e, v ∈ C).Nonempty
    let 𝒞K' := 𝒞.filter fun C ↦ (EK'.filter fun e ↦ ∀ v ∈ e, v ∈ C).Nonempty
    let 𝒞07 := 𝒞.filter fun C ↦ (0 : Fin 13) ∈ C ∧ (7 : Fin 13) ∈ C
    have hEK_cov : EK ⊆ 𝒞K.biUnion fun C ↦ EK.filter fun e ↦ ∀ v ∈ e, v ∈ C := by
      intro e he
      obtain ⟨C, hCm, hCc⟩ := h𝒞'.2 e (hEK_props e he).1
      have heF : e ∈ EK.filter fun e' ↦ ∀ v ∈ e', v ∈ C :=
        Finset.mem_filter.mpr ⟨he, fun v hv ↦ Finset.mem_coe.mp ((coversEdge_iff.mp hCc) v hv)⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCm, ⟨e, heF⟩⟩, heF⟩
    have hEK'_cov : EK' ⊆ 𝒞K'.biUnion fun C ↦ EK'.filter fun e ↦ ∀ v ∈ e, v ∈ C := by
      intro e he
      obtain ⟨C, hCm, hCc⟩ := h𝒞'.2 e (hEK'_props e he).1
      have heF : e ∈ EK'.filter fun e' ↦ ∀ v ∈ e', v ∈ C :=
        Finset.mem_filter.mpr ⟨he, fun v hv ↦ Finset.mem_coe.mp ((coversEdge_iff.mp hCc) v hv)⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCm, ⟨e, heF⟩⟩, heF⟩
    have hK_ge4 : 4 ≤ 𝒞K.card := by
      have h12 : 12 ≤ 3 * 𝒞K.card := by
        calc 12 = EK.card := hEK_card.symm
          _ ≤ (𝒞K.biUnion fun C ↦ EK.filter fun e ↦ ∀ v ∈ e, v ∈ C).card :=
                Finset.card_le_card hEK_cov
          _ ≤ ∑ C ∈ 𝒞K, (EK.filter fun e ↦ ∀ v ∈ e, v ∈ C).card := Finset.card_biUnion_le
          _ ≤ ∑ _C ∈ 𝒞K, 3 := Finset.sum_le_sum fun C hC ↦
                (hcl_bound C (h𝒞'.1 C (Finset.mem_filter.mp hC).1)).1
          _ = 3 * 𝒞K.card := by simp [mul_comm]
      omega
    have hK'_ge4 : 4 ≤ 𝒞K'.card := by
      have h12 : 12 ≤ 3 * 𝒞K'.card := by
        calc 12 = EK'.card := hEK'_card.symm
          _ ≤ (𝒞K'.biUnion fun C ↦ EK'.filter fun e ↦ ∀ v ∈ e, v ∈ C).card :=
                Finset.card_le_card hEK'_cov
          _ ≤ ∑ C ∈ 𝒞K', (EK'.filter fun e ↦ ∀ v ∈ e, v ∈ C).card := Finset.card_biUnion_le
          _ ≤ ∑ _C ∈ 𝒞K', 3 := Finset.sum_le_sum fun C hC ↦
                (hcl_bound C (h𝒞'.1 C (Finset.mem_filter.mp hC).1)).2.1
          _ = 3 * 𝒞K'.card := by simp [mul_comm]
      omega
    have h07_ge1 : 1 ≤ 𝒞07.card := by
      obtain ⟨C, hCm, hCc⟩ := h𝒞'.2 s(0, 7) h07_in
      exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hCm, coversEdge_mk.mp hCc⟩⟩
    have hd1 : Disjoint 𝒞K 𝒞K' := Finset.disjoint_left.mpr fun C h1 h2 ↦ by
      have hemp := (hcl_bound C (h𝒞'.1 C (Finset.mem_filter.mp h1).1)).2.2.1
        (Finset.mem_filter.mp h1).2
      exact Finset.not_nonempty_empty (hemp.1 ▸ (Finset.mem_filter.mp h2).2)
    have hd2 : Disjoint 𝒞K 𝒞07 := Finset.disjoint_left.mpr fun C h1 h2 ↦
      ((hcl_bound C (h𝒞'.1 C (Finset.mem_filter.mp h1).1)).2.2.1
        (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
    have hd3 : Disjoint 𝒞K' 𝒞07 := Finset.disjoint_left.mpr fun C h1 h2 ↦
      ((hcl_bound C (h𝒞'.1 C (Finset.mem_filter.mp h1).1)).2.2.2
        (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
    have hsub : 𝒞K ∪ (𝒞K' ∪ 𝒞07) ⊆ 𝒞 := by
      intro C hC
      simp only [Finset.mem_union] at hC
      rcases hC with h | h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
      Finset.card_union_of_disjoint hd3] at hu
    exact Nat.cast_le (m := 9).mpr (by omega)
  refine ⟨G, E', hE', 0, hno_red1, hno_red2, ⟨1, hpris1⟩, hpris_uncov, hexit_adj, ?_⟩
  exact lt_of_le_of_lt hle8 (lt_of_lt_of_le (by decide : (8 : ℕ∞) < 9) hge9)

end GrammThree

/-! ### 4. Appendix A: ECC Reduction 4 (`red:gramm_4`, `main.tex:718-721`) -/

section GrammFour

variable {V : Type*}

/-- Vertex type of the graph obtained by splitting `v` into one copy `v_c` per connected
component `c` of `G[N'(v)]` (ECC Reduction 4, `red:gramm_4`, `main.tex:718-721`). -/
abbrev SplitVert (G : SimpleGraph V) (E' : Set (Sym2 V)) (v : V) :=
  {x : V // x ≠ v} ⊕ (G.induce (uncoveredNeighbors G E' v)).ConnectedComponent

/-- The graph obtained from `G` by applying ECC Reduction 4 (`red:gramm_4`, `main.tex:718-721`)
at vertex `v`: each copy `v_c` is adjacent to every vertex of component `c` of `G[N'(v)]` and to
every neighbor `u` of `v` via a covered edge `{u, v} ∈ E \ E'`. -/
@[expose]
def splitGraph (G : SimpleGraph V) (E' : Set (Sym2 V)) (v : V) :
    SimpleGraph (SplitVert G E' v) where
  Adj a b :=
    match a, b with
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inr _, .inr _ => False
    | .inr c, .inl x =>
        (∃ hx : x.1 ∈ uncoveredNeighbors G E' v,
          (G.induce (uncoveredNeighbors G E' v)).connectedComponentMk ⟨x.1, hx⟩ = c) ∨
        (G.Adj v x.1 ∧ s(v, x.1) ∉ E')
    | .inl x, .inr c =>
        (∃ hx : x.1 ∈ uncoveredNeighbors G E' v,
          (G.induce (uncoveredNeighbors G E' v)).connectedComponentMk ⟨x.1, hx⟩ = c) ∨
        (G.Adj v x.1 ∧ s(v, x.1) ∉ E')
  symm := ⟨by
    rintro (x | c) (y | c') h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | c) h
    · exact G.loopless.irrefl x.1 h
    · exact h⟩

/-- The uncovered edge set of `splitGraph G E' v` after ECC Reduction 4 (`red:gramm_4`,
`main.tex:720`): uncovered edges avoiding `v` stay uncovered, and each copy `v_c` has uncovered
edges precisely to the vertices in component `c` of `G[N'(v)]`. -/
def splitUncovered (G : SimpleGraph V) (E' : Set (Sym2 V)) (v : V) :
    Set (Sym2 (SplitVert G E' v)) :=
  {e : Sym2 (SplitVert G E' v) |
    (∃ x y : {u : V // u ≠ v}, e = s(.inl x, .inl y) ∧ s(x.1, y.1) ∈ E') ∨
    (∃ (c : (G.induce (uncoveredNeighbors G E' v)).ConnectedComponent)
      (x : {u : V // u ≠ v}) (hx : x.1 ∈ uncoveredNeighbors G E' v),
      e = s(.inr c, .inl x) ∧
      (G.induce (uncoveredNeighbors G E' v)).connectedComponentMk ⟨x.1, hx⟩ = c)}

/-- Projection mapping every copy `v_c` back to `v` and every `x ∈ V \ {v}` to itself. -/
def splitProj (G : SimpleGraph V) (E' : Set (Sym2 V)) (v : V) : SplitVert G E' v → V
  | .inl x => x.1
  | .inr _ => v

/-- **ECC Reduction 4 (`red:gramm_4`, `main.tex:718-721`)**: Replacing `v` by one copy `v_c`
per connected component `c` of `G[N'(v)]` (connecting `v_c` via uncovered edges to `c` and via
covered edges to all covered neighbors of `v`) yields a valid partially-covered ECC instance with
the exact same minimum cover number `partialECCNum`. -/
theorem ecc_reduction_gramm_4 {G : SimpleGraph V} {E' : Set (Sym2 V)} (hE' : E' ⊆ G.edgeSet)
    (v : V) :
    splitUncovered G E' v ⊆ (splitGraph G E' v).edgeSet ∧
      partialECCNum G E' = partialECCNum (splitGraph G E' v) (splitUncovered G E' v) := by
  classical
  let U := uncoveredNeighbors G E' v
  let Hv := G.induce U
  have hsub : splitUncovered G E' v ⊆ (splitGraph G E' v).edgeSet := by
    intro e he
    rcases he with ⟨x, y, rfl, hxy⟩ | ⟨c, x, hx, rfl, hc⟩
    · exact hE' hxy
    · exact Or.inl ⟨hx, hc⟩
  refine ⟨hsub, le_antisymm ?_ ?_⟩
  · -- Direction 1: lift any partial ECC `𝒞s` of the split instance via `splitProj`.
    refine le_partialECCNum_iff.mpr fun 𝒞s h𝒞s ↦ ?_
    have h𝒞s' := isPartialECC_iff.mp h𝒞s
    let 𝒞 : Finset (Finset V) := 𝒞s.image fun K ↦ K.image (splitProj G E' v)
    have h𝒞_ecc : IsPartialECC G E' 𝒞 := by
      refine isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he ↦ ?_⟩
      · obtain ⟨K, hKmem, rfl⟩ := Finset.mem_image.mp hD
        rintro _ ha _ hb hne
        obtain ⟨a, haK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨b, hbK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hab_ne : a ≠ b := fun h ↦ hne (congrArg (splitProj G E' v) h)
        have hadj := h𝒞s'.1 K hKmem haK hbK hab_ne
        cases a with
        | inl x =>
          cases b with
          | inl y => exact hadj
          | inr c =>
            rcases hadj with ⟨hx, _⟩ | ⟨hvx, _⟩
            · exact (mem_uncoveredNeighbors.mp hx).1.symm
            · exact hvx.symm
        | inr c =>
          cases b with
          | inl y =>
            rcases hadj with ⟨hy, _⟩ | ⟨hvy, _⟩
            · exact (mem_uncoveredNeighbors.mp hy).1
            · exact hvy
          | inr c' => exact hadj.elim
      · induction e with
        | h x y =>
          have hxy : G.Adj x y := hE' he
          by_cases hxv : x = v
          · subst hxv
            have hyv : y ≠ x := hxy.ne.symm
            have hyU : y ∈ U := mem_uncoveredNeighbors.mpr ⟨hxy, he⟩
            let c := Hv.connectedComponentMk ⟨y, hyU⟩
            have he_split : s(Sum.inr c, Sum.inl ⟨y, hyv⟩) ∈ splitUncovered G E' x :=
              Or.inr ⟨c, ⟨y, hyv⟩, hyU, rfl, rfl⟩
            obtain ⟨K, hKmem, hKcov⟩ := h𝒞s'.2 _ he_split
            refine ⟨K.image (splitProj G E' x), Finset.mem_image.mpr ⟨K, hKmem, rfl⟩,
              coversEdge_mk.mpr ⟨?_, ?_⟩⟩
            · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨.inr c, (coversEdge_mk.mp hKcov).1, rfl⟩)
            · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨.inl ⟨y, hyv⟩, (coversEdge_mk.mp hKcov).2, rfl⟩)
          · by_cases hyv : y = v
            · subst hyv
              have hyx : G.Adj y x := hxy.symm
              have hxe : s(y, x) ∈ E' := by simpa [Sym2.eq_swap] using he
              have hxU : x ∈ U := mem_uncoveredNeighbors.mpr ⟨hyx, hxe⟩
              let c := Hv.connectedComponentMk ⟨x, hxU⟩
              have he_split : s(Sum.inr c, Sum.inl ⟨x, hxv⟩) ∈ splitUncovered G E' y :=
                Or.inr ⟨c, ⟨x, hxv⟩, hxU, rfl, rfl⟩
              obtain ⟨K, hKmem, hKcov⟩ := h𝒞s'.2 _ he_split
              refine ⟨K.image (splitProj G E' y), Finset.mem_image.mpr ⟨K, hKmem, rfl⟩,
                coversEdge_mk.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨.inl ⟨x, hxv⟩, (coversEdge_mk.mp hKcov).2, rfl⟩)
              · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨.inr c, (coversEdge_mk.mp hKcov).1, rfl⟩)
            · have he_split : s(Sum.inl ⟨x, hxv⟩, Sum.inl ⟨y, hyv⟩) ∈ splitUncovered G E' v :=
                Or.inl ⟨⟨x, hxv⟩, ⟨y, hyv⟩, rfl, he⟩
              obtain ⟨K, hKmem, hKcov⟩ := h𝒞s'.2 _ he_split
              refine ⟨K.image (splitProj G E' v), Finset.mem_image.mpr ⟨K, hKmem, rfl⟩,
                coversEdge_mk.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨.inl ⟨x, hxv⟩, (coversEdge_mk.mp hKcov).1, rfl⟩)
              · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨.inl ⟨y, hyv⟩, (coversEdge_mk.mp hKcov).2, rfl⟩)
    exact h𝒞_ecc.partialECCNum_le.trans (Nat.cast_le.mpr Finset.card_image_le)
  · -- Direction 2: project any partial ECC `𝒞` of `(G, E')` to the split instance.
    refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
    have h𝒞' := isPartialECC_iff.mp h𝒞
    let baseOf : Finset V → Finset (SplitVert G E' v) := fun K ↦
      (K.erase v).attach.map
        ⟨fun x ↦ .inl ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
            injection h with h'
            exact Subtype.ext (congrArg (Subtype.val : {u : V // u ≠ v} → V) h')⟩
    let mapClique : Finset V → Finset (SplitVert G E' v) := fun K ↦
      if h : v ∈ K ∧ ∃ u ∈ K, u ∈ U then
        insert (.inr (Hv.connectedComponentMk ⟨h.2.choose, h.2.choose_spec.2⟩)) (baseOf K)
      else baseOf K
    let 𝒞s : Finset (Finset (SplitVert G E' v)) := 𝒞.image mapClique
    have hmem_base : ∀ {K : Finset V} {x : {u : V // u ≠ v}},
        Sum.inl x ∈ baseOf K ↔ x.1 ∈ K := fun {K} {x} ↦ by
      constructor
      · intro h
        obtain ⟨⟨a, ha⟩, _, haeq⟩ := Finset.mem_map.mp h
        change Sum.inl (⟨a, (Finset.mem_erase.mp ha).1⟩ : {u : V // u ≠ v}) = Sum.inl x at haeq
        injection haeq with h'
        have : a = x.1 := congrArg (Subtype.val : {u : V // u ≠ v} → V) h'
        exact this ▸ (Finset.mem_erase.mp ha).2
      · intro hxK
        exact Finset.mem_map.mpr
          ⟨⟨x.1, Finset.mem_erase.mpr ⟨x.2, hxK⟩⟩, Finset.mem_attach _ _,
            congrArg Sum.inl (Subtype.ext rfl)⟩
    have hno_inr_base : ∀ {K : Finset V} {c : Hv.ConnectedComponent}, Sum.inr c ∉ baseOf K := by
      intro K c hmem
      obtain ⟨⟨a, ha⟩, _, heq⟩ := Finset.mem_map.mp hmem
      change Sum.inl (⟨a, (Finset.mem_erase.mp ha).1⟩ : {u : V // u ≠ v}) = Sum.inr c at heq
      cases heq
    have h𝒞s_ecc : IsPartialECC (splitGraph G E' v) (splitUncovered G E' v) 𝒞s := by
      refine isPartialECC_iff.mpr ⟨fun D hD ↦ ?_, fun e he ↦ ?_⟩
      · obtain ⟨K, hKmem, rfl⟩ := Finset.mem_image.mp hD
        have hKcl := h𝒞'.1 K hKmem
        have hbase_cl : (splitGraph G E' v).IsClique (baseOf K : Set (SplitVert G E' v)) := by
          intro a ha b hb hne
          obtain ⟨⟨a', ha'⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
          obtain ⟨⟨b', hb'⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
          exact hKcl (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb').2
            (fun h ↦ hne (by simp [h]))
        simp only [mapClique]
        split_ifs with h
        · let u₀ := h.2.choose
          have hu₀K : u₀ ∈ K := h.2.choose_spec.1
          have hu₀U : u₀ ∈ U := h.2.choose_spec.2
          intro a ha b hb hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hne rfl).elim
          · cases b with
            | inr c' => exact (hno_inr_base (Finset.mem_coe.mp hb)).elim
            | inl y =>
              have hyK : y.1 ∈ K := hmem_base.mp (Finset.mem_coe.mp hb)
              have hvy : G.Adj v y.1 := hKcl h.1 hyK y.2.symm
              by_cases hyE' : s(v, y.1) ∈ E'
              · have hyU : y.1 ∈ U := mem_uncoveredNeighbors.mpr ⟨hvy, hyE'⟩
                refine Or.inl ⟨hyU, ?_⟩
                by_cases hyu : y.1 = u₀
                · congr 1; exact Subtype.ext hyu
                · exact ConnectedComponent.connectedComponentMk_eq_of_adj
                    (show Hv.Adj ⟨y.1, hyU⟩ ⟨u₀, hu₀U⟩ from hKcl hyK hu₀K hyu)
              · exact Or.inr ⟨hvy, hyE'⟩
          · cases a with
            | inr c' => exact (hno_inr_base (Finset.mem_coe.mp ha)).elim
            | inl x =>
              have hxK : x.1 ∈ K := hmem_base.mp (Finset.mem_coe.mp ha)
              have hvx : G.Adj v x.1 := hKcl h.1 hxK x.2.symm
              by_cases hxE' : s(v, x.1) ∈ E'
              · have hxU : x.1 ∈ U := mem_uncoveredNeighbors.mpr ⟨hvx, hxE'⟩
                refine Or.inl ⟨hxU, ?_⟩
                by_cases hxu : x.1 = u₀
                · congr 1; exact Subtype.ext hxu
                · exact ConnectedComponent.connectedComponentMk_eq_of_adj
                    (show Hv.Adj ⟨x.1, hxU⟩ ⟨u₀, hu₀U⟩ from hKcl hxK hu₀K hxu)
              · exact Or.inr ⟨hvx, hxE'⟩
          · exact hbase_cl ha hb hne
        · exact hbase_cl
      · rcases he with ⟨x, y, rfl, hxy⟩ | ⟨c, x, hx, rfl, hc⟩
        · obtain ⟨K, hKmem, hKcov⟩ := h𝒞'.2 s(x.1, y.1) hxy
          refine ⟨mapClique K, Finset.mem_image.mpr ⟨K, hKmem, rfl⟩, ?_⟩
          have hxB : Sum.inl x ∈ baseOf K := hmem_base.mpr (coversEdge_mk.mp hKcov).1
          have hyB : Sum.inl y ∈ baseOf K := hmem_base.mpr (coversEdge_mk.mp hKcov).2
          simp only [mapClique]
          split_ifs
          · exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxB),
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem hyB)⟩
          · exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr hxB, Finset.mem_coe.mpr hyB⟩
        · have hvxE' : s(v, x.1) ∈ E' := (mem_uncoveredNeighbors.mp hx).2
          obtain ⟨K, hKmem, hKcov⟩ := h𝒞'.2 s(v, x.1) hvxE'
          have hvK : v ∈ K := (coversEdge_mk.mp hKcov).1
          have hxK : x.1 ∈ K := (coversEdge_mk.mp hKcov).2
          have hcond : v ∈ K ∧ ∃ u ∈ K, u ∈ U := ⟨hvK, x.1, hxK, hx⟩
          have hc_eq : Hv.connectedComponentMk ⟨hcond.2.choose, hcond.2.choose_spec.2⟩ = c := by
            rw [← hc]
            by_cases hxu : hcond.2.choose = x.1
            · congr 1; exact Subtype.ext hxu
            · exact ConnectedComponent.connectedComponentMk_eq_of_adj
                (show Hv.Adj ⟨hcond.2.choose, hcond.2.choose_spec.2⟩ ⟨x.1, hx⟩ from
                  h𝒞'.1 K hKmem hcond.2.choose_spec.1 hxK hxu)
          refine ⟨mapClique K, Finset.mem_image.mpr ⟨K, hKmem, rfl⟩, ?_⟩
          have hmc : mapClique K = insert (Sum.inr c) (baseOf K) := by
            dsimp only [mapClique]
            split_ifs
            rw [hc_eq]
          rw [hmc]
          exact coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self (Sum.inr c) _),
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hmem_base.mpr hxK))⟩
    exact h𝒞s_ecc.partialECCNum_le.trans (Nat.cast_le.mpr Finset.card_image_le)

end GrammFour

end Papers.arxiv_2306_17804
