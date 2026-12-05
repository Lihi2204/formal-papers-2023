module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2310_00557.Defs

import PaperLib.Topology.Path.Arc
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2310_00557.OuterplanarEquiv
import TauCeti.Topology.ConnectedComponents

/-!
# Innerfaces, Outerface Edges, and Outerplanar Euler Formula

This module defines the innerfaces (`InnerFace`, `innerFaceSet`, `innerFaceEdges`, `faceSize`)
and outerface edges (`IsOuterFaceEdge`) of a planar drawing `(ν, γ)` in `ℂ`, and proves the
inner-face Euler formula and outerplanar edge bound (`|E| + 3 ≤ 2|V|`).

## Main declarations

- `Papers.arxiv_2310_00557.InnerFace`, `Papers.arxiv_2310_00557.innerFaceSet`
- `Papers.arxiv_2310_00557.innerFaceEdges`, `Papers.arxiv_2310_00557.faceSize`
- `Papers.arxiv_2310_00557.IsOuterFaceEdge`
- `Papers.arxiv_2310_00557.finite_innerFace`, `Papers.arxiv_2310_00557.euler_innerFace_formula`
- `Papers.arxiv_2310_00557.IsOuterplanar.ncard_edgeSet_add_three_le`

## Source correspondence

- `outerplanarck.tex`, lines 66–76.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Innerfaces, outerface edges, Euler formula, and outerplanar edge bound -/

section InnerFacesAndEuler

variable {V : Type*}

/-- The index type of **innerfaces** of a planar graph drawing `(ν, γ)` in `ℂ`: connected
components `f` of the complement `(planarDrawingSet G ν γ)ᶜ` whose planar region
`faceSet (planarDrawingSet G ν γ) f` is distinct from the unbounded outerface `outerFace G ν γ`. -/
@[expose]
def InnerFace (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Type :=
  {f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ //
    faceSet (planarDrawingSet G ν γ) f ≠ outerFace G ν γ}

/-- The open connected planar region `U ⊆ ℂ` of an innerface `f : InnerFace G ν γ`. -/
@[expose]
noncomputable def innerFaceSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (f : InnerFace G ν γ) : Set ℂ :=
  faceSet (planarDrawingSet G ν γ) f.1

/-- Explicit unfolding of `innerFaceSet`. -/
theorem innerFaceSet_def {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (f : InnerFace G ν γ) :
    innerFaceSet f = faceSet (planarDrawingSet G ν γ) f.1 := by rfl

/-- Distinct innerfaces have distinct planar regions. -/
theorem innerFaceSet_injective {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    Injective (innerFaceSet (G := G) (ν := ν) (γ := γ)) :=
  fun _ _ hEq ↦ Subtype.ext (faceSet_injective hEq)

/-- Every innerface region of a finite planar drawing is open in `ℂ`. -/
theorem isOpen_innerFaceSet [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (f : InnerFace G ν γ) :
    IsOpen (innerFaceSet f) :=
  isOpen_faceSet isCompact_planarDrawingSet.isClosed f.1

/-- Every innerface region is nonempty. -/
theorem nonempty_innerFaceSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (f : InnerFace G ν γ) :
    (innerFaceSet f).Nonempty :=
  nonempty_faceSet f.1

/-- Every innerface region is disjoint from `planarDrawingSet G ν γ`. -/
theorem disjoint_innerFaceSet_planarDrawingSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (f : InnerFace G ν γ) :
    Disjoint (innerFaceSet f) (planarDrawingSet G ν γ) :=
  Set.disjoint_left.mpr fun _ hz hzD ↦ faceSet_subset_compl f.1 hz hzD

/-- Distinct innerfaces have disjoint planar regions. -/
theorem disjoint_innerFaceSet_of_ne {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {f₁ f₂ : InnerFace G ν γ} (hne : f₁ ≠ f₂) :
    Disjoint (innerFaceSet f₁) (innerFaceSet f₂) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (Subtype.ext ?_)
  obtain ⟨x₁, hx₁, hf1, h1⟩ := exists_faceSet_eq_connectedComponentIn f₁.1
  obtain ⟨x₂, hx₂, hf2, h2⟩ := exists_faceSet_eq_connectedComponentIn f₂.1
  rw [innerFaceSet_def, h1] at hz₁
  rw [innerFaceSet_def, h2] at hz₂
  apply faceSet_injective
  rw [h1, h2]
  exact (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm

/-- The unique connected component index corresponding to the unbounded outerface of a finite
planar drawing. -/
noncomputable def outerFaceComponent [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ :=
  ConnectedComponents.mk
    ⟨(TauCeti.nonempty_compl_filledHull
      (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded).some,
      fun hzD ↦ (TauCeti.nonempty_compl_filledHull
        (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded).some_mem
        (TauCeti.subset_filledHull hzD)⟩

/-- `faceSet` of `outerFaceComponent` equals `outerFace G ν γ`. -/
@[simp]
theorem faceSet_outerFaceComponent [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    faceSet (planarDrawingSet G ν γ) (outerFaceComponent G ν γ) = outerFace G ν γ := by
  let z₀ := (TauCeti.nonempty_compl_filledHull
    (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded).some
  have hz₀ : z₀ ∉ TauCeti.filledHull (planarDrawingSet G ν γ) :=
    (TauCeti.nonempty_compl_filledHull
      (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded).some_mem
  have hz₀D : z₀ ∈ (planarDrawingSet G ν γ)ᶜ :=
    fun hzD ↦ hz₀ (TauCeti.subset_filledHull hzD)
  have hcomp : faceSet (planarDrawingSet G ν γ) (outerFaceComponent G ν γ) =
      connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀ :=
    faceSet_mk hz₀D
  rw [hcomp, outerFace_def]
  exact (TauCeti.compl_filledHull_eq_connectedComponentIn
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    isCompact_planarDrawingSet.isBounded hz₀).symm

/-- Every innerface region of a finite planar drawing lies inside
`TauCeti.filledHull (planarDrawingSet G ν γ) \ planarDrawingSet G ν γ`. -/
theorem innerFaceSet_subset_filledHull_sdiff [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (f : InnerFace G ν γ) :
    innerFaceSet f ⊆ TauCeti.filledHull (planarDrawingSet G ν γ) \ planarDrawingSet G ν γ := by
  intro z hz
  refine ⟨?_, faceSet_subset_compl f.1 hz⟩
  by_contra hnot
  obtain ⟨x, hx, -, hEq⟩ := exists_faceSet_eq_connectedComponentIn f.1
  rw [innerFaceSet_def, hEq] at hz
  have hx_not : x ∉ TauCeti.filledHull (planarDrawingSet G ν γ) :=
    fun hxH ↦ hnot ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hz).mpr hxH)
  have hcomp := TauCeti.compl_filledHull_eq_connectedComponentIn
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    isCompact_planarDrawingSet.isBounded hx_not
  exact f.2 (hEq.trans (hcomp.symm.trans (outerFace_def G ν γ).symm))

/-- Every point of `TauCeti.filledHull (planarDrawingSet G ν γ) \ planarDrawingSet G ν γ` belongs
to a unique innerface. -/
theorem exists_innerFace_of_mem_filledHull_sdiff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {z : ℂ}
    (hz : z ∈ TauCeti.filledHull (planarDrawingSet G ν γ) \ planarDrawingSet G ν γ) :
    ∃ f : InnerFace G ν γ, z ∈ innerFaceSet f := by
  let f₀ : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ := ConnectedComponents.mk ⟨z, hz.2⟩
  have hmem : z ∈ faceSet (planarDrawingSet G ν γ) f₀ := by
    rw [faceSet_mk hz.2]; exact mem_connectedComponentIn hz.2
  have hne : faceSet (planarDrawingSet G ν γ) f₀ ≠ outerFace G ν γ :=
    fun hEq ↦ (hEq ▸ hmem) hz.1
  exact ⟨⟨f₀, hne⟩, hmem⟩

/-- A finite planar drawing has finitely many innerfaces. -/
theorem finite_innerFace [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) :
    Finite (InnerFace G ν γ) := by
  have : Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
    hD.finite_connectedComponents_compl
  exact Subtype.finite

/-- `InnerFace G ν γ` is canonically equivalent to the subtype of complementary components distinct
from `outerFaceComponent G ν γ`. -/
noncomputable def innerFaceEquivSubtypeNe [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    InnerFace G ν γ ≃
      {f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ // f ≠ outerFaceComponent G ν γ} :=
  { toFun := fun f ↦ ⟨f.1, fun hEq ↦ f.2 (hEq ▸ faceSet_outerFaceComponent G ν γ)⟩
    invFun := fun f ↦ ⟨f.1, fun hEq ↦ f.2
      (faceSet_injective (hEq.trans (faceSet_outerFaceComponent G ν γ).symm))⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- **Inner-face Euler formula**: for any finite planar drawing `(ν, γ)` of `G`,
`Nat.card V + Nat.card (InnerFace G ν γ) = G.edgeSet.ncard + Nat.card G.ConnectedComponent`. -/
theorem euler_innerFace_formula [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    Nat.card V + Nat.card (InnerFace G ν γ) =
      G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  classical
  have hF_fin : Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
    hD.finite_connectedComponents_compl
  have hF_eq : Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) =
      Nat.card (InnerFace G ν γ) + 1 := by
    rw [Nat.card_congr (innerFaceEquivSubtypeNe G ν γ), ← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe (outerFaceComponent G ν γ)).symm
  have hEuler := hD.euler_formula
  omega

/-- The set of edges of `G` incident to an innerface `f : InnerFace G ν γ`. -/
@[expose]
def innerFaceEdges {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (f : InnerFace G ν γ) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ (edgeInterior γ e ∩ frontier (innerFaceSet f)).Nonempty}

/-- Explicit unfolding of `innerFaceEdges`. -/
theorem innerFaceEdges_def {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (f : InnerFace G ν γ) :
    innerFaceEdges f =
      {e | e ∈ G.edgeSet ∧ (edgeInterior γ e ∩ frontier (innerFaceSet f)).Nonempty} := by rfl

/-- Membership characterization for `innerFaceEdges`. -/
@[simp, grind =]
theorem mem_innerFaceEdges_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {f : InnerFace G ν γ} {e : Sym2 V} :
    e ∈ innerFaceEdges f ↔
      e ∈ G.edgeSet ∧ (edgeInterior γ e ∩ frontier (innerFaceSet f)).Nonempty := by rfl

/-- Every edge in `innerFaceEdges f` belongs to `G.edgeSet`. -/
theorem innerFaceEdges_subset_edgeSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (f : InnerFace G ν γ) :
    innerFaceEdges f ⊆ G.edgeSet :=
  fun _ he ↦ he.1

/-- The **size** (number of incident edges) of an innerface `f : InnerFace G ν γ`. -/
@[expose]
noncomputable def faceSize {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (f : InnerFace G ν γ) : ℕ :=
  (innerFaceEdges f).ncard

/-- Explicit unfolding of `faceSize`. -/
theorem faceSize_def {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (f : InnerFace G ν γ) :
    faceSize f = (innerFaceEdges f).ncard := by rfl

/-- An unoriented edge `e : Sym2 V` lies on the **outerface** (`IsOuterFaceEdge`) of `(ν, γ)` when
`e ∈ G.edgeSet` and its open arc interior meets `frontier (outerFace G ν γ)`. -/
@[expose]
def IsOuterFaceEdge (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ (edgeInterior γ e ∩ frontier (outerFace G ν γ)).Nonempty

/-- Explicit unfolding of `IsOuterFaceEdge`. -/
theorem isOuterFaceEdge_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    IsOuterFaceEdge G ν γ e ↔
      e ∈ G.edgeSet ∧ (edgeInterior γ e ∩ frontier (outerFace G ν γ)).Nonempty := by rfl

/-- Characterization of `IsOuterFaceEdge`. -/
@[simp, grind =]
theorem isOuterFaceEdge_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {e : Sym2 V} :
    IsOuterFaceEdge G ν γ e ↔
      e ∈ G.edgeSet ∧ (edgeInterior γ e ∩ frontier (outerFace G ν γ)).Nonempty := by rfl

private lemma ncard_edgeSet_add_three_le_of_noncrossing_aux :
    ∀ (m : ℕ), 2 ≤ m → ∀ (H : SimpleGraph (Fin m)), H.HasNoncrossingEdges →
      H.edgeSet.ncard + 3 ≤ 2 * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm H hH
    classical
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    by_cases hm2 : m = 2
    · subst hm2
      have hcard_le : H.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
      have htop : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
        rw [← (⊤ : SimpleGraph (Fin 2)).coe_edgeFinset, Set.ncard_coe_finset]
        decide
      omega
    · have hm3 : 3 ≤ m := by omega
      let H' : SimpleGraph (Fin m) := H ⊔ cycleGraph m
      have hle : H ≤ H' := le_sup_left
      have hH'_nc : H'.HasNoncrossingEdges := by
        rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
        have hij_v : i.val < j.val := hij
        have hjk_v : j.val < k.val := hjk
        have hkl_v : k.val < l.val := hkl
        have hl_lt := l.isLt
        have hcyc_ik : ¬ (cycleGraph m).Adj i k := by
          rw [cycleGraph_adj']
          have hsub1 : (i - k).val = m + i.val - k.val := by
            change (m - k.val + i.val) % m = m + i.val - k.val
            have : m - k.val + i.val = m + i.val - k.val := by omega
            rw [this]
            exact Nat.mod_eq_of_lt (by omega)
          have hsub2 : (k - i).val = k.val - i.val := by
            change (m - i.val + k.val) % m = k.val - i.val
            have : m - i.val + k.val = m + (k.val - i.val) := by omega
            rw [this, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub1, hsub2]; omega
        have hcyc_jl : ¬ (cycleGraph m).Adj j l := by
          rw [cycleGraph_adj']
          have hsub1 : (j - l).val = m + j.val - l.val := by
            change (m - l.val + j.val) % m = m + j.val - l.val
            have : m - l.val + j.val = m + j.val - l.val := by omega
            rw [this]
            exact Nat.mod_eq_of_lt (by omega)
          have hsub2 : (l - j).val = l.val - j.val := by
            change (m - j.val + l.val) % m = l.val - j.val
            have : m - j.val + l.val = m + (l.val - j.val) := by omega
            rw [this, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub1, hsub2]; omega
        have hik' : H.Adj i k ∨ (cycleGraph m).Adj i k := hik
        have hjl' : H.Adj j l ∨ (cycleGraph m).Adj j l := hjl
        exact hH ⟨i, j, k, l, hij, hjk, hkl,
          hik'.resolve_right hcyc_ik, hjl'.resolve_right hcyc_jl⟩
      have hH'_int : H'.IsNoncrossingInterval := by
        refine ⟨by omega, hH'_nc, fun i hi ↦ Or.inr ?_⟩
        rw [cycleGraph_adj']
        right
        change (m - i.val + (i.val + 1)) % m = 1
        have : m - i.val + (i.val + 1) = m + 1 := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hH_le_H' : H.edgeSet.ncard ≤ H'.edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hle) (Set.toFinite _)
      by_cases hch : H'.IsChordlessInterval
      · have hroot : H'.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
          refine Or.inr ?_
          rw [cycleGraph_adj']
          left
          change (m - (m - 1) + 0) % m = 1
          have : m - (m - 1) + 0 = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hEq : H' = cycleGraph m :=
          hH'_int.eq_cycleGraph_of_isChordlessInterval hm3 hch hroot
        have hcyc_card : (cycleGraph m).edgeSet.ncard = m := by
          let f : Fin m → Sym2 (Fin m) := fun i ↦ s(i, ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
          have hrange : Set.range f = (cycleGraph m).edgeSet := by
            ext e
            induction e using Sym2.ind with | _ a b =>
            simp only [Set.mem_range, mem_edgeSet, cycleGraph_adj', f, Sym2.eq_iff]
            constructor
            · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · right
                by_cases hi1 : i.val + 1 < m
                · change (m - i.val + (i.val + 1) % m) % m = 1
                  rw [Nat.mod_eq_of_lt hi1]
                  have : m - i.val + (i.val + 1) = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                · have him : i.val + 1 = m := by have := i.isLt; omega
                  change (m - i.val + (i.val + 1) % m) % m = 1
                  rw [him, Nat.mod_self, add_zero]
                  have : m - i.val = 1 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
              · left
                by_cases hi1 : i.val + 1 < m
                · change (m - i.val + (i.val + 1) % m) % m = 1
                  rw [Nat.mod_eq_of_lt hi1]
                  have : m - i.val + (i.val + 1) = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                · have him : i.val + 1 = m := by have := i.isLt; omega
                  change (m - i.val + (i.val + 1) % m) % m = 1
                  rw [him, Nat.mod_self, add_zero]
                  have : m - i.val = 1 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
            · rintro (hab | hba)
              · refine ⟨b, Or.inr ⟨rfl, ?_⟩⟩
                apply Fin.ext; dsimp
                change (m - b.val + a.val) % m = 1 at hab
                have ha := a.isLt; have hb := b.isLt
                by_cases hle' : b.val ≤ a.val
                · have : m - b.val + a.val = m + (a.val - b.val) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hab
                  have : b.val + 1 = a.val := by omega
                  rw [this, Nat.mod_eq_of_lt ha]
                · have : (m - b.val + a.val) < m := by omega
                  rw [Nat.mod_eq_of_lt this] at hab
                  have ha0 : a.val = 0 := by omega
                  have hbm : b.val + 1 = m := by omega
                  rw [hbm, Nat.mod_self, ha0]
              · refine ⟨a, Or.inl ⟨rfl, ?_⟩⟩
                apply Fin.ext; dsimp
                change (m - a.val + b.val) % m = 1 at hba
                have ha := a.isLt; have hb := b.isLt
                by_cases hle' : a.val ≤ b.val
                · have : m - a.val + b.val = m + (b.val - a.val) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hba
                  have : a.val + 1 = b.val := by omega
                  rw [this, Nat.mod_eq_of_lt hb]
                · have : (m - a.val + b.val) < m := by omega
                  rw [Nat.mod_eq_of_lt this] at hba
                  have hb0 : b.val = 0 := by omega
                  have ham : a.val + 1 = m := by omega
                  rw [ham, Nat.mod_self, hb0]
          have hf_inj : Injective f := by
            intro i j hij
            have hi := i.isLt; have hj := j.isLt
            rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact h1
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              dsimp at hv1 hv2
              by_cases hi1 : i.val + 1 < m <;> by_cases hj1 : j.val + 1 < m
              · rw [Nat.mod_eq_of_lt hi1] at hv2; rw [Nat.mod_eq_of_lt hj1] at hv1; omega
              · rw [Nat.mod_eq_of_lt hi1] at hv2
                have : j.val + 1 = m := by omega
                rw [this, Nat.mod_self] at hv1; omega
              · rw [Nat.mod_eq_of_lt hj1] at hv1
                have : i.val + 1 = m := by omega
                rw [this, Nat.mod_self] at hv2; omega
              · omega
          rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        rw [hEq, hcyc_card] at hH_le_H'
        omega
      · rw [isChordlessInterval_iff] at hch
        push Not at hch
        obtain ⟨p, q, hpq_le, hpq_not, hpq_adj⟩ := hch
        have hp_lt := p.isLt; have hq_lt := q.isLt
        let S₁ : Set (Fin m) := {x : Fin m | p.val ≤ x.val ∧ x.val ≤ q.val}
        let S₂ : Set (Fin m) := {x : Fin m | x.val ≤ p.val ∨ q.val ≤ x.val}
        have hm₁_val : S₁.ncard = q.val - p.val + 1 := by
          let g₁ : Fin (q.val - p.val + 1) → S₁ :=
            fun t ↦ ⟨⟨p.val + t.val, by omega⟩, by dsimp [S₁]; omega⟩
          have hg₁_bij : Bijective g₁ := by
            refine ⟨fun a b h ↦ Fin.ext ?_, fun ⟨x, hx⟩ ↦ ⟨⟨x.val - p.val,
              by dsimp [S₁] at hx; omega⟩, Subtype.ext (Fin.ext ?_)⟩⟩
            · have := congrArg (Fin.val ∘ Subtype.val) h
              dsimp [g₁] at this
              omega
            · dsimp [g₁]
              dsimp [S₁] at hx
              omega
          rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective g₁ hg₁_bij),
            Nat.card_eq_fintype_card, Fintype.card_fin]
        have hm₂_val : S₂.ncard = m - (q.val - p.val) + 1 := by
          have hcov : S₁ ∪ S₂ = Set.univ := by
            ext x; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; omega
          have hint : S₁ ∩ S₂ = {p, q} := by
            ext x
            simp only [S₁, S₂, mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · rcases h.2 with hxp | hqx
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Fin.ext (by omega))
            · rcases h with rfl | rfl <;> omega
          have hsum := Set.ncard_union_add_ncard_inter S₁ S₂ (Set.toFinite S₁) (Set.toFinite S₂)
          have hpq_ne : p ≠ q := fun h ↦ by have := congrArg Fin.val h; omega
          rw [hcov, hint, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
            Set.ncard_pair hpq_ne, hm₁_val] at hsum
          omega
        let m₁ := q.val - p.val + 1
        let m₂ := m - (q.val - p.val) + 1
        have hm₁_lt : m₁ < m := by dsimp [m₁]; omega
        have hm₂_lt : m₂ < m := by dsimp [m₂]; omega
        have hm₁_ge3 : 3 ≤ m₁ := by dsimp [m₁]; omega
        have hm₂_ge3 : 3 ≤ m₂ := by dsimp [m₂]; omega
        let emb₁ : Fin m₁ ↪o Fin m := finSubintervalOrderEmb (a := p.val) (k := m₁) (by omega)
        let G₁ : SimpleGraph (Fin m₁) := H'.comap emb₁.toEmbedding
        have hG₁_nc : G₁.HasNoncrossingEdges := hH'_nc.comap_orderEmb emb₁
        let f₂Fun : Fin m₂ → Fin m := fun t ↦
          if ht : t.val ≤ p.val then ⟨t.val, by omega⟩
          else ⟨q.val + (t.val - p.val - 1), by have := t.isLt; dsimp [m₂] at this; omega⟩
        have hf₂Fun_mono : StrictMono f₂Fun := fun a b hab ↦ by
          have ha := a.isLt; have hb := b.isLt; have hab_v : a.val < b.val := hab
          dsimp [m₂] at ha hb
          rw [Fin.lt_def]
          dsimp [f₂Fun]
          split_ifs with ha' hb' hb'
          · exact hab_v
          · dsimp; omega
          · dsimp; omega
          · dsimp; omega
        let f₂ : Fin m₂ ↪o Fin m := OrderEmbedding.ofStrictMono f₂Fun hf₂Fun_mono
        let G₂ : SimpleGraph (Fin m₂) := H'.comap f₂.toEmbedding
        have hG₂_nc : G₂.HasNoncrossingEdges := hH'_nc.comap_orderEmb f₂
        have hb₁ := ih m₁ hm₁_lt (by omega) G₁ hG₁_nc
        have hb₂ := ih m₂ hm₂_lt (by omega) G₂ hG₂_nc
        let φ₁ : G₁.edgeSet → H'.edgeSet := fun e ↦
          ⟨Sym2.map emb₁ e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ a b => exact he⟩
        let φ₂ : G₂.edgeSet → H'.edgeSet := fun e ↦
          ⟨Sym2.map f₂ e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ a b => exact he⟩
        have hφ₁_inj : Injective φ₁ := fun e₁ e₂ hEq ↦
          Subtype.ext ((Sym2.map.injective emb₁.injective) (congrArg Subtype.val hEq))
        have hφ₂_inj : Injective φ₂ := fun e₁ e₂ hEq ↦
          Subtype.ext ((Sym2.map.injective f₂.injective) (congrArg Subtype.val hEq))
        let E₁ := Set.range (Subtype.val ∘ φ₁)
        let E₂ := Set.range (Subtype.val ∘ φ₂)
        have hE₁_card : E₁.ncard = G₁.edgeSet.ncard := by
          dsimp [E₁]
          rw [Set.ncard_range_of_injective (Subtype.val_injective.comp hφ₁_inj),
            Nat.card_coe_set_eq]
        have hE₂_card : E₂.ncard = G₂.edgeSet.ncard := by
          dsimp [E₂]
          rw [Set.ncard_range_of_injective (Subtype.val_injective.comp hφ₂_inj),
            Nat.card_coe_set_eq]
        have hrange_emb₁ : Set.range emb₁ = S₁ := by
          ext x
          simp only [Set.mem_range, S₁, mem_ofPred_eq]
          refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val - p.val, by dsimp [m₁]; omega⟩, ?_⟩⟩
          · rw [← ht, finSubintervalOrderEmb_val]; have := t.isLt; dsimp [m₁] at this; omega
          · apply Fin.ext; rw [finSubintervalOrderEmb_val]; dsimp; omega
        have hrange_f₂ : Set.range f₂ = S₂ := by
          ext x
          simp only [Set.mem_range, S₂, mem_ofPred_eq]
          constructor
          · rintro ⟨t, rfl⟩
            change (f₂Fun t).val ≤ p.val ∨ q.val ≤ (f₂Fun t).val
            dsimp [f₂Fun]
            split_ifs with h
            · exact Or.inl h
            · exact Or.inr (Nat.le_add_right _ _)
          · rintro (hxp | hqx)
            · refine ⟨⟨x.val, by dsimp [m₂]; omega⟩, Fin.ext ?_⟩
              change (f₂Fun ⟨x.val, _⟩).val = x.val
              dsimp [f₂Fun]
              rw [dite_eq_left hxp]
            · refine ⟨⟨p.val + 1 + (x.val - q.val), by have := x.isLt; dsimp [m₂]; omega⟩,
                Fin.ext ?_⟩
              have hnot : ¬ p.val + 1 + (x.val - q.val) ≤ p.val := by omega
              change (f₂Fun ⟨p.val + 1 + (x.val - q.val), _⟩).val = x.val
              dsimp [f₂Fun]
              rw [dite_eq_right hnot]
              change q.val + (p.val + 1 + (x.val - q.val) - p.val - 1) = x.val
              omega
        have hE₁_iff : ∀ a b : Fin m, s(a, b) ∈ E₁ ↔ H'.Adj a b ∧ a ∈ S₁ ∧ b ∈ S₁ := by
          intro a b
          constructor
          · rintro ⟨⟨e, he⟩, hEq⟩
            dsimp [φ₁] at hEq
            induction e using Sym2.ind with | _ u v =>
            change Sym2.map emb₁ s(u, v) = s(a, b) at hEq
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he, hrange_emb₁ ▸ mem_range_self u, hrange_emb₁ ▸ mem_range_self v⟩
            · exact ⟨he.symm, hrange_emb₁ ▸ mem_range_self v, hrange_emb₁ ▸ mem_range_self u⟩
          · rintro ⟨hab, ha, hb⟩
            obtain ⟨u, rfl⟩ := hrange_emb₁ ▸ ha
            obtain ⟨v, rfl⟩ := hrange_emb₁ ▸ hb
            exact ⟨⟨s(u, v), hab⟩, rfl⟩
        have hE₂_iff : ∀ a b : Fin m, s(a, b) ∈ E₂ ↔ H'.Adj a b ∧ a ∈ S₂ ∧ b ∈ S₂ := by
          intro a b
          constructor
          · rintro ⟨⟨e, he⟩, hEq⟩
            dsimp [φ₂] at hEq
            induction e using Sym2.ind with | _ u v =>
            change Sym2.map f₂ s(u, v) = s(a, b) at hEq
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he, hrange_f₂ ▸ mem_range_self u, hrange_f₂ ▸ mem_range_self v⟩
            · exact ⟨he.symm, hrange_f₂ ▸ mem_range_self v, hrange_f₂ ▸ mem_range_self u⟩
          · rintro ⟨hab, ha, hb⟩
            obtain ⟨u, rfl⟩ := hrange_f₂ ▸ ha
            obtain ⟨v, rfl⟩ := hrange_f₂ ▸ hb
            exact ⟨⟨s(u, v), hab⟩, rfl⟩
        have hE_union : E₁ ∪ E₂ = H'.edgeSet := by
          ext e
          induction e using Sym2.ind with | _ a b =>
          rw [mem_union, hE₁_iff, hE₂_iff, mem_edgeSet]
          refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hab ↦ ?_⟩
          by_cases ha : p.val < a.val ∧ a.val < q.val
          · left
            refine ⟨hab, ⟨by omega, by omega⟩, ?_⟩
            by_contra hb_not
            have hb_out : b < p ∨ q < b := by
              simp only [S₁, mem_ofPred_eq, not_and_or, not_le] at hb_not
              exact hb_not.imp (fun h ↦ h) (fun h ↦ h)
            exact hH'_nc.not_adj_of_chord hpq_adj hb_out ⟨ha.1, ha.2⟩ hab.symm
          · by_cases hb : p.val < b.val ∧ b.val < q.val
            · left
              refine ⟨hab, ?_, ⟨by omega, by omega⟩⟩
              by_contra ha_not
              have ha_out : a < p ∨ q < a := by
                simp only [S₁, mem_ofPred_eq, not_and_or, not_le] at ha_not
                exact ha_not.imp (fun h ↦ h) (fun h ↦ h)
              exact hH'_nc.not_adj_of_chord hpq_adj ha_out ⟨hb.1, hb.2⟩ hab
            · right
              exact ⟨hab, by dsimp [S₂]; omega, by dsimp [S₂]; omega⟩
        have hpq_in_inter : s(p, q) ∈ E₁ ∩ E₂ := by
          rw [mem_inter_iff, hE₁_iff, hE₂_iff]
          exact ⟨⟨hpq_adj, ⟨le_rfl, by omega⟩, ⟨by omega, le_rfl⟩⟩,
            ⟨hpq_adj, Or.inl le_rfl, Or.inr le_rfl⟩⟩
        have hinter_pos : 1 ≤ (E₁ ∩ E₂).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(p, q), hpq_in_inter⟩
        have hE_sum := Set.ncard_union_add_ncard_inter E₁ E₂ (Set.toFinite E₁) (Set.toFinite E₂)
        rw [hE_union, hE₁_card, hE₂_card] at hE_sum
        have hm_sum : m₁ + m₂ = m + 2 := by dsimp [m₁, m₂]; omega
        omega

/-- **Outerplanar edge bound**: every finite outerplanar simple graph `G` with `2 ≤ Nat.card V`
satisfies `G.edgeSet.ncard + 3 ≤ 2 * Nat.card V` (equivalently `|E| ≤ 2|V| - 3`). -/
theorem IsOuterplanar.ncard_edgeSet_add_three_le [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (hcard : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 3 ≤ 2 * Nat.card V := by
  obtain ⟨e, hnc⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hO
  have hb := ncard_edgeSet_add_three_le_of_noncrossing_aux (Nat.card V) hcard
    (G.comap e.toEmbedding) hnc
  let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hedge_eq : (G.comap e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨Sym2.map e x.1, ?_⟩
        invFun := fun y ↦ ⟨Sym2.map e.symm y.1, ?_⟩
        left_inv := fun x ↦ Subtype.ext (by simp [Sym2.map_map])
        right_inv := fun y ↦ Subtype.ext (by simp [Sym2.map_map]) }
    · rcases x with ⟨x, hx⟩; induction x using Sym2.ind with | _ a b => exact hx
    · rcases y with ⟨y, hy⟩
      induction y using Sym2.ind with | _ a b =>
      change G.Adj (e (e.symm a)) (e (e.symm b))
      simpa using hy
  rwa [hedge_eq] at hb

end InnerFacesAndEuler

end Papers.arxiv_2310_00557
