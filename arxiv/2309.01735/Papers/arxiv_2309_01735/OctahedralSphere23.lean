module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "The
   Dijkgraaf-Witten invariant is a partial case of the photography method", arXiv:2309.01735,
   https://arxiv.org/abs/2309.01735. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2309_01735.Pachner23Invariance

/-!
# Octahedral 3-Sphere Witness for the Pachner 2-3 Move

This module constructs an explicit pair of closed, orientable, strong 3-pseudomanifolds on
`Fin 6`—the octahedral suspension $S^0 * \partial\Delta^3$ (`octahedralSphere3`, with 8
tetrahedra) and its Pachner 2-3 partner (`octahedralSphere3After23`, with 9 tetrahedra)—providing
a joint non-vacuity check for `IsPachner23Move` and
`dijkgraafWittenStateSum_eq_of_isPachner23Move` from Section 3 of Vassily Olegovich Manturov,
*"The Dijkgraaf-Witten invariant is a
partial case of the photography method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.octahedralSphere3`,
  `Papers.arxiv_2309_01735.octahedralSphere3After23`:
  triangulated 3-spheres on `Fin 6` related by a Pachner 2-3 move on `{0, 1, 2, 3, 4}`.
- `Papers.arxiv_2309_01735.octahedralChain1`,
  `Papers.arxiv_2309_01735.octahedralChain2`:
  integral fundamental 3-chains obtained as the boundaries of `{0,1,3,4,5}` and `{1,2,3,4,5}`
  (and minus `{0,1,2,3,4}` after the 2-3 move).
- `Papers.arxiv_2309_01735.isPseudomanifold_octahedralSphere3`,
  `Papers.arxiv_2309_01735.isOrientablePseudomanifold_octahedralSphere3`,
  `Papers.arxiv_2309_01735.isPseudomanifold_octahedralSphere3After23`,
  `Papers.arxiv_2309_01735.isOrientablePseudomanifold_octahedralSphere3After23`,
  `Papers.arxiv_2309_01735.isPachner23Move_octahedralSphere3`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_octahedralSphere3`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_octahedralSphere3After23`:
  joint verification of closed orientable strong 3-pseudomanifold status, Pachner 2-3 move
  axioms, and exact state-sum evaluation `(Fintype.card G : R)⁻¹`.

## Source correspondence

- Section 3, Figure 1 (`DW-photography-3.tex`, lines 569--616):
  explicit 3-manifold Pachner 2-3 instantiation of `IsPachner23Move` and `dijkgraafWittenStateSum`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section OctahedralSphere23

/-- The 8 tetrahedral facets of the octahedral suspension $S^0 * \partial\Delta^3$ on `Fin 6`
(suspension poles `0` and `2`, equator `{1, 3, 4, 5}`). -/
def octahedralSphere3Facets : Finset (Finset (Fin 6)) :=
  {{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 3, 5}, {0, 1, 3, 4},
   {2, 3, 4, 5}, {1, 2, 4, 5}, {1, 2, 3, 5}, {1, 2, 3, 4}}

/-- The 9 tetrahedral facets obtained from `octahedralSphere3Facets` by the Pachner 2-3 move
replacing `{0, 1, 3, 4}` and `{1, 2, 3, 4}` with `{0, 1, 2, 3}`, `{0, 1, 2, 4}`, and
`{0, 2, 3, 4}`. -/
def octahedralSphere3After23Facets : Finset (Finset (Fin 6)) :=
  {{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 3, 5},
   {2, 3, 4, 5}, {1, 2, 4, 5}, {1, 2, 3, 5},
   {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 2, 3, 4}}

private def fin6FacetComplex (F : Finset (Finset (Fin 6)))
    (hvert : ∀ i : Fin 6, ∃ φ ∈ F, i ∈ φ) : AbstractSimplicialComplex (Fin 6) where
  faces := {σ : Finset (Fin 6) | σ.Nonempty ∧ ∃ φ ∈ F, σ ⊆ φ}
  isRelLowerSet_faces := fun {_} ⟨hσ, φ, hφ, hσφ⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, φ, hφ, hτσ.trans hσφ⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, by
    simpa only [Finset.singleton_subset_iff] using hvert i⟩

/-- The triangulated octahedral 3-sphere $S^0 * \partial\Delta^3$ on `Fin 6`. -/
def octahedralSphere3 : AbstractSimplicialComplex (Fin 6) :=
  fin6FacetComplex octahedralSphere3Facets (by decide)

/-- The triangulated 3-sphere on `Fin 6` obtained from `octahedralSphere3` by a Pachner 2-3 move
on vertices `{0, 1, 2, 3, 4}`. -/
def octahedralSphere3After23 : AbstractSimplicialComplex (Fin 6) :=
  fin6FacetComplex octahedralSphere3After23Facets (by decide)

/-- Membership characterization for `octahedralSphere3`. -/
@[simp]
theorem octahedralSphere3_mem_iff {σ : Finset (Fin 6)} :
    σ ∈ octahedralSphere3 ↔ σ.Nonempty ∧ ∃ φ ∈ octahedralSphere3Facets, σ ⊆ φ := by rfl

/-- Membership characterization for `octahedralSphere3After23`. -/
@[simp]
theorem octahedralSphere3After23_mem_iff {σ : Finset (Fin 6)} :
    σ ∈ octahedralSphere3After23 ↔
      σ.Nonempty ∧ ∃ φ ∈ octahedralSphere3After23Facets, σ ⊆ φ := by rfl

private lemma fin6FacetComplex_mem_iff {F : Finset (Finset (Fin 6))}
    {hvert : ∀ i : Fin 6, ∃ φ ∈ F, i ∈ φ} {σ : Finset (Fin 6)} :
    σ ∈ fin6FacetComplex F hvert ↔ σ.Nonempty ∧ ∃ φ ∈ F, σ ⊆ φ := by rfl

private lemma fin6FacetComplex_isPure {F : Finset (Finset (Fin 6))}
    (hvert : ∀ i : Fin 6, ∃ φ ∈ F, i ∈ φ) (hcard : ∀ φ ∈ F, φ.card = 4) :
    (fin6FacetComplex F hvert).toPreAbstractSimplicialComplex.IsPure 3 := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [mem_toPreAbstractSimplicialComplex, fin6FacetComplex_mem_iff] at hσ
  obtain ⟨-, φ, hφ, hσφ⟩ := hσ
  have hne : φ.Nonempty := Finset.card_pos.mp (by rw [hcard φ hφ]; omega)
  exact ⟨φ, mem_toPreAbstractSimplicialComplex.mpr ⟨hne, φ, hφ, Finset.Subset.rfl⟩, hσφ,
    hcard φ hφ⟩

private lemma fin6FacetComplex_incidentFacets_encard {F : Finset (Finset (Fin 6))}
    (hvert : ∀ i : Fin 6, ∃ φ ∈ F, i ∈ φ) (hcard : ∀ φ ∈ F, φ.card = 4)
    (hlink : ∀ φ ∈ F, ∀ x ∈ φ, (F.filter fun ψ ↦ φ.erase x ⊆ ψ).card = 2)
    {ρ : Finset (Fin 6)}
    (hρ : (fin6FacetComplex F hvert).toPreAbstractSimplicialComplex.IsRidge 3 ρ) :
    ((fin6FacetComplex F hvert).toPreAbstractSimplicialComplex.incidentFacets 3 ρ).encard = 2 := by
  rw [PreAbstractSimplicialComplex.isRidge_iff, mem_toPreAbstractSimplicialComplex,
    fin6FacetComplex_mem_iff] at hρ
  obtain ⟨⟨-, φ, hφ, hρφ⟩, hρcard⟩ := hρ
  have hsdiff : (φ \ ρ).card = 1 := by
    rw [Finset.card_sdiff_of_subset hρφ, hcard φ hφ, hρcard]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff
  have hxφ : x ∈ φ := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hρeq : ρ = φ.erase x := by
    ext y
    by_cases hyx : y = x
    · subst hyx
      have hxρ : y ∉ ρ := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self y)).2
      simp [hxρ]
    · simp only [Finset.mem_erase, hyx, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun hyρ ↦ hρφ hyρ, fun hyφ ↦ ?_⟩
      by_contra hyρ
      exact hyx (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hyφ, hyρ⟩))
  have hinc :
      (fin6FacetComplex F hvert).toPreAbstractSimplicialComplex.incidentFacets 3 ρ =
        ↑(F.filter fun ψ ↦ φ.erase x ⊆ ψ) := by
    ext σ
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex,
      fin6FacetComplex_mem_iff, Finset.mem_coe, Finset.mem_filter, ← hρeq]
    constructor
    · rintro ⟨⟨-, ψ, hψ, hσψ⟩, hρσ, hσcard⟩
      have hσeq : σ = ψ :=
        Finset.eq_of_subset_of_card_le hσψ (by rw [hσcard, hcard ψ hψ])
      exact ⟨hσeq ▸ hψ, hσeq ▸ hρσ⟩
    · rintro ⟨hσF, hρσ⟩
      have hne : σ.Nonempty := Finset.card_pos.mp (by rw [hcard σ hσF]; omega)
      exact ⟨⟨hne, σ, hσF, Finset.Subset.rfl⟩, hρσ, hcard σ hσF⟩
  rw [hinc, Set.encard_coe_eq_coe_finsetCard, hlink φ hφ x hxφ]
  rfl

private lemma fin6FacetComplex_isClosedWeakPseudomanifold {F : Finset (Finset (Fin 6))}
    (hvert : ∀ i : Fin 6, ∃ φ ∈ F, i ∈ φ) (hcard : ∀ φ ∈ F, φ.card = 4)
    (hlink : ∀ φ ∈ F, ∀ x ∈ φ, (F.filter fun ψ ↦ φ.erase x ⊆ ψ).card = 2) :
    (fin6FacetComplex F hvert).IsClosedWeakPseudomanifold 3 := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff,
    AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff,
    AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff]
  constructor
  · refine ⟨fin6FacetComplex_isPure hvert hcard, fun ρ hρ ↦ ?_⟩
    rw [fin6FacetComplex_incidentFacets_encard hvert hcard hlink hρ]
  · intro ρ hbdry
    rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff] at hbdry
    have h2 := fin6FacetComplex_incidentFacets_encard hvert hcard hlink hbdry.1
    exact absurd (hbdry.2.symm.trans h2) (by decide)

private lemma fin6FacetComplex_isPseudomanifold {F : Finset (Finset (Fin 6))}
    (hvert : ∀ i : Fin 6, ∃ φ ∈ F, i ∈ φ) (hcard : ∀ φ ∈ F, φ.card = 4)
    (hlink : ∀ φ ∈ F, ∀ x ∈ φ, (F.filter fun ψ ↦ φ.erase x ⊆ ψ).card = 2)
    (φ₀ : Finset (Fin 6)) (hφ₀ : φ₀ ∈ F)
    (hconn : ∀ σ ∈ F, σ = φ₀ ∨ (σ ≠ φ₀ ∧ (σ ∩ φ₀).card = 3) ∨
      ∃ τ ∈ F, σ ≠ τ ∧ (σ ∩ τ).card = 3 ∧ τ ≠ φ₀ ∧ (τ ∩ φ₀).card = 3) :
    (fin6FacetComplex F hvert).IsPseudomanifold 3 := by
  rw [AbstractSimplicialComplex.isPseudomanifold_iff,
    PreAbstractSimplicialComplex.isPseudomanifold_iff]
  have hweak : (fin6FacetComplex F hvert).IsWeakPseudomanifold 3 :=
    (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
      (fin6FacetComplex_isClosedWeakPseudomanifold hvert hcard hlink)).1
  refine ⟨AbstractSimplicialComplex.isWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mpr
    hweak, ?_⟩
  let Fac := {σ : Finset (Fin 6) // σ ∈ (fin6FacetComplex F hvert).toPreAbstractSimplicialComplex ∧
    σ.card = 4}
  let adj := fun a b : Fac ↦ PreAbstractSimplicialComplex.RidgeAdjacent 3 a.1 b.1
  have hmemF : ∀ σ : Fac, σ.1 ∈ F := fun σ ↦ by
    obtain ⟨⟨-, ψ, hψ, hσψ⟩, hσc⟩ := σ.2
    exact (Finset.eq_of_subset_of_card_le hσψ (by rw [hσc, hcard ψ hψ])) ▸ hψ
  let f₀ : Fac := ⟨φ₀, mem_toPreAbstractSimplicialComplex.mpr
    ⟨Finset.card_pos.mp (by rw [hcard φ₀ hφ₀]; omega), φ₀, hφ₀, Finset.Subset.rfl⟩,
    hcard φ₀ hφ₀⟩
  have hreach : ∀ σ : Fac, Relation.ReflTransGen adj σ f₀ := fun σ ↦ by
    rcases hconn σ.1 (hmemF σ) with heq | ⟨hne, hc⟩ | ⟨τ, hτF, hστ, hc1, hτ0, hc2⟩
    · have hsf : σ = f₀ := Subtype.ext heq
      rw [hsf]
    · exact Relation.ReflTransGen.single (r := adj)
        (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨hne, hc⟩)
    · let fτ : Fac := ⟨τ, mem_toPreAbstractSimplicialComplex.mpr
        ⟨Finset.card_pos.mp (by rw [hcard τ hτF]; omega), τ, hτF, Finset.Subset.rfl⟩,
        hcard τ hτF⟩
      have hstep1 : adj σ fτ :=
        PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨hστ, hc1⟩
      have hstep2 : adj fτ f₀ :=
        PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨hτ0, hc2⟩
      exact (Relation.ReflTransGen.single hstep1).trans (Relation.ReflTransGen.single hstep2)
  have hsymm : ∀ {a b : Fac}, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (r := adj) hstep.symm).trans ih
  intro σ₁ σ₂
  exact (hreach σ₁).trans (hsymm (hreach σ₂))

/-- `octahedralSphere3` is a closed weak 3-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_octahedralSphere3 :
    octahedralSphere3.IsClosedWeakPseudomanifold 3 :=
  fin6FacetComplex_isClosedWeakPseudomanifold (by decide) (by decide) (by decide)

/-- `octahedralSphere3` is a weak 3-pseudomanifold. -/
theorem isWeakPseudomanifold_octahedralSphere3 :
    octahedralSphere3.IsWeakPseudomanifold 3 :=
  (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    isClosedWeakPseudomanifold_octahedralSphere3).1

/-- `octahedralSphere3` is a strong 3-pseudomanifold. -/
theorem isPseudomanifold_octahedralSphere3 :
    octahedralSphere3.IsPseudomanifold 3 :=
  fin6FacetComplex_isPseudomanifold (by decide) (by decide) (by decide) {0, 1, 3, 4} (by decide)
    (by decide)

/-- `octahedralSphere3After23` is a closed weak 3-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_octahedralSphere3After23 :
    octahedralSphere3After23.IsClosedWeakPseudomanifold 3 :=
  fin6FacetComplex_isClosedWeakPseudomanifold (by decide) (by decide) (by decide)

/-- `octahedralSphere3After23` is a weak 3-pseudomanifold. -/
theorem isWeakPseudomanifold_octahedralSphere3After23 :
    octahedralSphere3After23.IsWeakPseudomanifold 3 :=
  (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    isClosedWeakPseudomanifold_octahedralSphere3After23).1

/-- `octahedralSphere3After23` is a strong 3-pseudomanifold. -/
theorem isPseudomanifold_octahedralSphere3After23 :
    octahedralSphere3After23.IsPseudomanifold 3 :=
  fin6FacetComplex_isPseudomanifold (by decide) (by decide) (by decide) {0, 1, 2, 3} (by decide)
    (by decide)

private def mkTopCell {d : ℕ} (s : Finset (Fin 6)) (hs : s.card = d + 1) :
    RealizationCell (⊤ : AbstractSimplicialComplex (Fin 6)) d :=
  ⟨⟨s, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by rw [hs]; omega))⟩, hs⟩

private def oct1Cell (s : Finset (Fin 6))
    (h : s.Nonempty ∧ ∃ φ ∈ octahedralSphere3Facets, s ⊆ φ) (hs : s.card = 4) :
    RealizationCell octahedralSphere3 3 :=
  ⟨⟨s, octahedralSphere3_mem_iff.mpr h⟩, hs⟩

private def oct2Cell (s : Finset (Fin 6))
    (h : s.Nonempty ∧ ∃ φ ∈ octahedralSphere3After23Facets, s ⊆ φ) (hs : s.card = 4) :
    RealizationCell octahedralSphere3After23 3 :=
  ⟨⟨s, octahedralSphere3After23_mem_iff.mpr h⟩, hs⟩

@[simp]
private lemma oct1Cell_val (s : Finset (Fin 6))
    (h : s.Nonempty ∧ ∃ φ ∈ octahedralSphere3Facets, s ⊆ φ) (hs : s.card = 4) :
    (oct1Cell s h hs).1.1 = s := by rfl

@[simp]
private lemma oct2Cell_val (s : Finset (Fin 6))
    (h : s.Nonempty ∧ ∃ φ ∈ octahedralSphere3After23Facets, s ⊆ φ) (hs : s.card = 4) :
    (oct2Cell s h hs).1.1 = s := by rfl

/-- Integral fundamental 3-chain on `octahedralSphere3` equal to `∂([01345] + [12345])`. -/
noncomputable def octahedralChain1 : TauCeti.OrderedSimplicialChain octahedralSphere3 ℤ 3 :=
  Finsupp.single (oct1Cell {0, 3, 4, 5} (by decide) (by decide)) (-1) +
  Finsupp.single (oct1Cell {0, 1, 4, 5} (by decide) (by decide)) 1 +
  Finsupp.single (oct1Cell {0, 1, 3, 5} (by decide) (by decide)) (-1) +
  Finsupp.single (oct1Cell {0, 1, 3, 4} (by decide) (by decide)) 1 +
  Finsupp.single (oct1Cell {2, 3, 4, 5} (by decide) (by decide)) 1 +
  Finsupp.single (oct1Cell {1, 2, 4, 5} (by decide) (by decide)) 1 +
  Finsupp.single (oct1Cell {1, 2, 3, 5} (by decide) (by decide)) (-1) +
  Finsupp.single (oct1Cell {1, 2, 3, 4} (by decide) (by decide)) 1

/-- Integral fundamental 3-chain on `octahedralSphere3After23` equal to
`∂([01345] + [12345] - [01234])`. -/
noncomputable def octahedralChain2 :
    TauCeti.OrderedSimplicialChain octahedralSphere3After23 ℤ 3 :=
  Finsupp.single (oct2Cell {0, 3, 4, 5} (by decide) (by decide)) (-1) +
  Finsupp.single (oct2Cell {0, 1, 4, 5} (by decide) (by decide)) 1 +
  Finsupp.single (oct2Cell {0, 1, 3, 5} (by decide) (by decide)) (-1) +
  Finsupp.single (oct2Cell {2, 3, 4, 5} (by decide) (by decide)) 1 +
  Finsupp.single (oct2Cell {1, 2, 4, 5} (by decide) (by decide)) 1 +
  Finsupp.single (oct2Cell {1, 2, 3, 5} (by decide) (by decide)) (-1) +
  Finsupp.single (oct2Cell {0, 2, 3, 4} (by decide) (by decide)) 1 +
  Finsupp.single (oct2Cell {0, 1, 2, 4} (by decide) (by decide)) 1 +
  Finsupp.single (oct2Cell {0, 1, 2, 3} (by decide) (by decide)) (-1)

private def inclFin6Cell {K : AbstractSimplicialComplex (Fin 6)} {d : ℕ}
    (σ : RealizationCell K d) : RealizationCell (⊤ : AbstractSimplicialComplex (Fin 6)) d :=
  ⟨⟨σ.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by rw [σ.2]; omega))⟩, σ.2⟩

private lemma inclFin6Cell_injective {K : AbstractSimplicialComplex (Fin 6)} {d : ℕ} :
    Function.Injective (inclFin6Cell (K := K) (d := d)) :=
  fun _ _ h ↦ RealizationCell.ext (congrArg (fun x ↦ x.1.1) h)

private lemma inclFin6Cell_face {K : AbstractSimplicialComplex (Fin 6)} {d : ℕ}
    (σ : RealizationCell K (d + 1)) (j : Fin (d + 2)) :
    (inclFin6Cell σ).face j = inclFin6Cell (σ.face j) := by
  apply RealizationCell.ext
  have hemb : ⇑(inclFin6Cell σ).vertexEmbedding = ⇑σ.vertexEmbedding :=
    vertexEmbedding_eq_of_set_eq (inclFin6Cell σ) σ rfl
  change ((inclFin6Cell σ).face j).1.1 = (σ.face j).1.1
  rw [RealizationCell.face_val, RealizationCell.face_val, congrFun hemb j]
  rfl

private noncomputable def pushFin6Chain (K : AbstractSimplicialComplex (Fin 6)) (d : ℕ) :
    TauCeti.OrderedSimplicialChain K ℤ d →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex (Fin 6)) ℤ d :=
  Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (inclFin6Cell σ) (1 : ℤ))

private lemma pushFin6Chain_single (K : AbstractSimplicialComplex (Fin 6)) (d : ℕ)
    (σ : RealizationCell K d) (a : ℤ) :
    pushFin6Chain K d (Finsupp.single σ a) = Finsupp.single (inclFin6Cell σ) a := by
  simp [pushFin6Chain, Finsupp.linearCombination_single]

private lemma pushFin6Chain_apply (K : AbstractSimplicialComplex (Fin 6)) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ d) (σ : RealizationCell K d) :
    pushFin6Chain K d c (inclFin6Cell σ) = c σ := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ τ : RealizationCell K d,
      pushFin6Chain K d (Finsupp.single τ (c τ)) (inclFin6Cell σ) =
        if τ = σ then c σ else 0 := fun τ ↦ by
    rw [pushFin6Chain_single]
    by_cases h : τ = σ
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (fun heq ↦ h (inclFin6Cell_injective heq.symm)),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  simp_rw [hterm]
  by_cases hsup : σ ∈ c.support
  · rw [Finset.sum_ite_eq' c.support σ (fun _ ↦ c σ), ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]
  · have hzero : (∑ x ∈ c.support, if x = σ then c σ else 0) = 0 := by
      rw [Finset.sum_ite_eq' c.support σ (fun _ ↦ c σ)]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hsup)
    rw [hzero]
    exact (Finsupp.notMem_support_iff.mp hsup).symm

private lemma pushFin6Chain_boundary (K : AbstractSimplicialComplex (Fin 6)) (d : ℕ)
    (c : TauCeti.OrderedSimplicialChain K ℤ (d + 1)) :
    pushFin6Chain K d (TauCeti.OrderedSimplicialChain.boundary ℤ d c) =
      TauCeti.OrderedSimplicialChain.boundary ℤ d (pushFin6Chain K (d + 1) c) := by
  refine LinearMap.congr_fun (show
      pushFin6Chain K d ∘ₗ TauCeti.OrderedSimplicialChain.boundary ℤ d =
        TauCeti.OrderedSimplicialChain.boundary ℤ d ∘ₗ pushFin6Chain K (d + 1) from ?_) c
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_zsmul, pushFin6Chain_single,
    inclFin6Cell_face]

@[simp]
private lemma realCell_eq_iff {ι : Type*} {K : AbstractSimplicialComplex ι}
    {d : ℕ} (a b : RealizationCell K d) : a = b ↔ a.1.1 = b.1.1 :=
  ⟨fun h ↦ h ▸ rfl, RealizationCell.ext⟩

private def emb01345 : Fin 5 ↪o Fin 6 :=
  OrderEmbedding.ofStrictMono ![0, 1, 3, 4, 5] (by decide)

private def emb12345 : Fin 5 ↪o Fin 6 :=
  OrderEmbedding.ofStrictMono ![1, 2, 3, 4, 5] (by decide)

private def emb01234 : Fin 5 ↪o Fin 6 :=
  Fin.castSuccOrderEmb (n := 5)

private def cell01345 : RealizationCell (⊤ : AbstractSimplicialComplex (Fin 6)) 4 :=
  mkTopCell {0, 1, 3, 4, 5} (by decide)

private def cell12345 : RealizationCell (⊤ : AbstractSimplicialComplex (Fin 6)) 4 :=
  mkTopCell {1, 2, 3, 4, 5} (by decide)

private def cell01234 : RealizationCell (⊤ : AbstractSimplicialComplex (Fin 6)) 4 :=
  mkTopCell {0, 1, 2, 3, 4} (by decide)

private lemma cell01345_face_val (k : Fin 5) :
    (cell01345.face k).1.1 =
      match k with
      | 0 => {1, 3, 4, 5}
      | 1 => {0, 3, 4, 5}
      | 2 => {0, 1, 4, 5}
      | 3 => {0, 1, 3, 5}
      | 4 => {0, 1, 3, 4} := by
  have hemb := vertexEmbedding_eq_comp_of_set_eq cell01345 emb01345 (by decide)
  rw [RealizationCell.face_val, congrFun hemb k]
  change ({0, 1, 3, 4, 5} : Finset (Fin 6)).erase (emb01345 k) = _
  fin_cases k <;> decide

private lemma cell12345_face_val (k : Fin 5) :
    (cell12345.face k).1.1 =
      match k with
      | 0 => {2, 3, 4, 5}
      | 1 => {1, 3, 4, 5}
      | 2 => {1, 2, 4, 5}
      | 3 => {1, 2, 3, 5}
      | 4 => {1, 2, 3, 4} := by
  have hemb := vertexEmbedding_eq_comp_of_set_eq cell12345 emb12345 (by decide)
  rw [RealizationCell.face_val, congrFun hemb k]
  change ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase (emb12345 k) = _
  fin_cases k <;> decide

private lemma cell01234_face_val (k : Fin 5) :
    (cell01234.face k).1.1 =
      match k with
      | 0 => {1, 2, 3, 4}
      | 1 => {0, 2, 3, 4}
      | 2 => {0, 1, 3, 4}
      | 3 => {0, 1, 2, 4}
      | 4 => {0, 1, 2, 3} := by
  have hemb := vertexEmbedding_eq_comp_of_set_eq cell01234 emb01234 (by decide)
  rw [RealizationCell.face_val, congrFun hemb k]
  change ({0, 1, 2, 3, 4} : Finset (Fin 6)).erase (emb01234 k) = _
  fin_cases k <;> decide

private lemma pushFin6Chain_octahedralChain1 :
    pushFin6Chain octahedralSphere3 3 octahedralChain1 =
      TauCeti.OrderedSimplicialChain.boundary ℤ 3
        (Finsupp.single cell01345 1 + Finsupp.single cell12345 1) := by
  rw [map_add, TauCeti.OrderedSimplicialChain.boundary_single,
    TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [octahedralChain1, map_add, pushFin6Chain_single]
  have h1345 : cell01345.face 0 = cell12345.face 1 :=
    RealizationCell.ext ((cell01345_face_val 0).trans (cell12345_face_val 1).symm)
  have h0345 : inclFin6Cell (oct1Cell {0, 3, 4, 5} (by decide) (by decide)) = cell01345.face 1 :=
    RealizationCell.ext (cell01345_face_val 1).symm
  have h0145 : inclFin6Cell (oct1Cell {0, 1, 4, 5} (by decide) (by decide)) = cell01345.face 2 :=
    RealizationCell.ext (cell01345_face_val 2).symm
  have h0135 : inclFin6Cell (oct1Cell {0, 1, 3, 5} (by decide) (by decide)) = cell01345.face 3 :=
    RealizationCell.ext (cell01345_face_val 3).symm
  have h0134 : inclFin6Cell (oct1Cell {0, 1, 3, 4} (by decide) (by decide)) = cell01345.face 4 :=
    RealizationCell.ext (cell01345_face_val 4).symm
  have h2345 : inclFin6Cell (oct1Cell {2, 3, 4, 5} (by decide) (by decide)) = cell12345.face 0 :=
    RealizationCell.ext (cell12345_face_val 0).symm
  have h1245 : inclFin6Cell (oct1Cell {1, 2, 4, 5} (by decide) (by decide)) = cell12345.face 2 :=
    RealizationCell.ext (cell12345_face_val 2).symm
  have h1235 : inclFin6Cell (oct1Cell {1, 2, 3, 5} (by decide) (by decide)) = cell12345.face 3 :=
    RealizationCell.ext (cell12345_face_val 3).symm
  have h1234 : inclFin6Cell (oct1Cell {1, 2, 3, 4} (by decide) (by decide)) = cell12345.face 4 :=
    RealizationCell.ext (cell12345_face_val 4).symm
  rw [h0345, h0145, h0135, h0134, h2345, h1245, h1235, h1234, h1345]
  norm_num [Finsupp.single_neg]
  abel

private lemma pushFin6Chain_octahedralChain2 :
    pushFin6Chain octahedralSphere3After23 3 octahedralChain2 =
      TauCeti.OrderedSimplicialChain.boundary ℤ 3
        (Finsupp.single cell01345 1 + Finsupp.single cell12345 1 - Finsupp.single cell01234 1) := by
  rw [map_sub, map_add, TauCeti.OrderedSimplicialChain.boundary_single,
    TauCeti.OrderedSimplicialChain.boundary_single,
    TauCeti.OrderedSimplicialChain.boundary_single,
    Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [octahedralChain2, map_add, pushFin6Chain_single]
  have h1345 : cell01345.face 0 = cell12345.face 1 :=
    RealizationCell.ext ((cell01345_face_val 0).trans (cell12345_face_val 1).symm)
  have h1234 : cell12345.face 4 = cell01234.face 0 :=
    RealizationCell.ext ((cell12345_face_val 4).trans (cell01234_face_val 0).symm)
  have h0134 : cell01345.face 4 = cell01234.face 2 :=
    RealizationCell.ext ((cell01345_face_val 4).trans (cell01234_face_val 2).symm)
  have h0345 : inclFin6Cell (oct2Cell {0, 3, 4, 5} (by decide) (by decide)) = cell01345.face 1 :=
    RealizationCell.ext (cell01345_face_val 1).symm
  have h0145 : inclFin6Cell (oct2Cell {0, 1, 4, 5} (by decide) (by decide)) = cell01345.face 2 :=
    RealizationCell.ext (cell01345_face_val 2).symm
  have h0135 : inclFin6Cell (oct2Cell {0, 1, 3, 5} (by decide) (by decide)) = cell01345.face 3 :=
    RealizationCell.ext (cell01345_face_val 3).symm
  have h2345 : inclFin6Cell (oct2Cell {2, 3, 4, 5} (by decide) (by decide)) = cell12345.face 0 :=
    RealizationCell.ext (cell12345_face_val 0).symm
  have h1245 : inclFin6Cell (oct2Cell {1, 2, 4, 5} (by decide) (by decide)) = cell12345.face 2 :=
    RealizationCell.ext (cell12345_face_val 2).symm
  have h1235 : inclFin6Cell (oct2Cell {1, 2, 3, 5} (by decide) (by decide)) = cell12345.face 3 :=
    RealizationCell.ext (cell12345_face_val 3).symm
  have h0234 : inclFin6Cell (oct2Cell {0, 2, 3, 4} (by decide) (by decide)) = cell01234.face 1 :=
    RealizationCell.ext (cell01234_face_val 1).symm
  have h0124 : inclFin6Cell (oct2Cell {0, 1, 2, 4} (by decide) (by decide)) = cell01234.face 3 :=
    RealizationCell.ext (cell01234_face_val 3).symm
  have h0123 : inclFin6Cell (oct2Cell {0, 1, 2, 3} (by decide) (by decide)) = cell01234.face 4 :=
    RealizationCell.ext (cell01234_face_val 4).symm
  rw [h0345, h0145, h0135, h2345, h1245, h1235, h0234, h0124, h0123, h1345, h1234, h0134]
  norm_num [Finsupp.single_neg]
  abel

private lemma octahedralChain1_pm_one (σ : RealizationCell octahedralSphere3 3) :
    octahedralChain1 σ = 1 ∨ octahedralChain1 σ = -1 := by
  have hmem : σ.1.1 ∈ octahedralSphere3Facets := by
    obtain ⟨-, ψ, hψ, hσψ⟩ := σ.1.2
    have hcard : ∀ φ ∈ octahedralSphere3Facets, φ.card = 4 := by decide
    exact (Finset.eq_of_subset_of_card_le hσψ (by rw [σ.2, hcard ψ hψ])) ▸ hψ
  simp only [octahedralChain1, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
    oct1Cell_val]
  simp only [octahedralSphere3Facets, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma octahedralChain2_pm_one (σ : RealizationCell octahedralSphere3After23 3) :
    octahedralChain2 σ = 1 ∨ octahedralChain2 σ = -1 := by
  have hmem : σ.1.1 ∈ octahedralSphere3After23Facets := by
    obtain ⟨-, ψ, hψ, hσψ⟩ := σ.1.2
    have hcard : ∀ φ ∈ octahedralSphere3After23Facets, φ.card = 4 := by decide
    exact (Finset.eq_of_subset_of_card_le hσψ (by rw [σ.2, hcard ψ hψ])) ▸ hψ
  simp only [octahedralChain2, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
    oct2Cell_val]
  simp only [octahedralSphere3After23Facets, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- `octahedralChain1` is an integral fundamental 3-chain on `octahedralSphere3`. -/
theorem isFundamentalChain_octahedralChain1 :
    octahedralSphere3.IsFundamentalChain 3 octahedralChain1 := by
  rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero (by omega)
    isClosedWeakPseudomanifold_octahedralSphere3]
  refine ⟨octahedralChain1_pm_one, ?_⟩
  ext ρ
  rw [Finsupp.zero_apply, AbstractSimplicialComplex.outBoundary_succ]
  let ρ' : RealizationCell octahedralSphere3 2 := ⟨ρ.1, ρ.2⟩
  change TauCeti.OrderedSimplicialChain.boundary ℤ 2 octahedralChain1 ρ' = 0
  rw [← pushFin6Chain_apply octahedralSphere3 2 _ ρ', pushFin6Chain_boundary,
    pushFin6Chain_octahedralChain1]
  have hbb := LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.boundary_boundary
      (K := (⊤ : AbstractSimplicialComplex (Fin 6))) ℤ 2)
    (Finsupp.single cell01345 1 + Finsupp.single cell12345 1)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
  rw [hbb, Finsupp.zero_apply]

/-- `octahedralSphere3` is an orientable 3-pseudomanifold. -/
theorem isOrientablePseudomanifold_octahedralSphere3 :
    octahedralSphere3.IsOrientablePseudomanifold 3 := by
  rw [AbstractSimplicialComplex.isOrientablePseudomanifold_iff]
  exact ⟨isWeakPseudomanifold_octahedralSphere3, Set.toFinite _, octahedralChain1,
    isFundamentalChain_octahedralChain1⟩

/-- `octahedralChain2` is an integral fundamental 3-chain on `octahedralSphere3After23`. -/
theorem isFundamentalChain_octahedralChain2 :
    octahedralSphere3After23.IsFundamentalChain 3 octahedralChain2 := by
  rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero (by omega)
    isClosedWeakPseudomanifold_octahedralSphere3After23]
  refine ⟨octahedralChain2_pm_one, ?_⟩
  ext ρ
  rw [Finsupp.zero_apply, AbstractSimplicialComplex.outBoundary_succ]
  let ρ' : RealizationCell octahedralSphere3After23 2 := ⟨ρ.1, ρ.2⟩
  change TauCeti.OrderedSimplicialChain.boundary ℤ 2 octahedralChain2 ρ' = 0
  rw [← pushFin6Chain_apply octahedralSphere3After23 2 _ ρ', pushFin6Chain_boundary,
    pushFin6Chain_octahedralChain2]
  have hbb := LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.boundary_boundary
      (K := (⊤ : AbstractSimplicialComplex (Fin 6))) ℤ 2)
    (Finsupp.single cell01345 1 + Finsupp.single cell12345 1 - Finsupp.single cell01234 1)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
  rw [hbb, Finsupp.zero_apply]

/-- `octahedralSphere3After23` is an orientable 3-pseudomanifold. -/
theorem isOrientablePseudomanifold_octahedralSphere3After23 :
    octahedralSphere3After23.IsOrientablePseudomanifold 3 := by
  rw [AbstractSimplicialComplex.isOrientablePseudomanifold_iff]
  exact ⟨isWeakPseudomanifold_octahedralSphere3After23, Set.toFinite _, octahedralChain2,
    isFundamentalChain_octahedralChain2⟩

private lemma mem_oct1_of_card_le_three {σ : Finset (Fin 6)} (hne : σ.Nonempty) (hcard : σ.card ≤ 3)
    (h02 : ¬ ({0, 2} : Finset (Fin 6)) ⊆ σ) : σ ∈ octahedralSphere3 := by
  have hmiss : (1 : Fin 6) ∉ σ ∨ (3 : Fin 6) ∉ σ ∨ (4 : Fin 6) ∉ σ ∨ (5 : Fin 6) ∉ σ := by
    by_contra h
    push Not at h
    have hsub : ({1, 3, 4, 5} : Finset (Fin 6)) ⊆ σ := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> tauto
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  have h0or2 : (0 : Fin 6) ∉ σ ∨ (2 : Fin 6) ∉ σ := by
    by_contra h
    push Not at h
    exact h02 fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
  refine octahedralSphere3_mem_iff.mpr ⟨hne, ?_⟩
  rcases h0or2 with h0 | h2 <;> rcases hmiss with h1 | h3 | h4 | h5
  · exact ⟨{2, 3, 4, 5}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{1, 2, 4, 5}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{1, 2, 3, 5}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{1, 2, 3, 4}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{0, 3, 4, 5}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{0, 1, 4, 5}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{0, 1, 3, 5}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨{0, 1, 3, 4}, by decide, fun y hy ↦ by fin_cases y <;> simp_all⟩

private lemma not_pair02_subset_of_mem_oct1 {σ : Finset (Fin 6)} (hσ : σ ∈ octahedralSphere3) :
    ¬ ({0, 2} : Finset (Fin 6)) ⊆ σ := by
  intro hsub
  obtain ⟨-, φ, hφ, hσφ⟩ := octahedralSphere3_mem_iff.mp hσ
  have hnot : ∀ ψ ∈ octahedralSphere3Facets, ¬ ({0, 2} : Finset (Fin 6)) ⊆ ψ := by decide
  exact hnot φ hφ (hsub.trans hσφ)

private lemma mem_oct2_of_subset_0134_or_1234 {σ : Finset (Fin 6)} (hne : σ.Nonempty)
    (hcard : σ.card ≤ 3) (hne134 : σ ≠ {1, 3, 4})
    (hsub : σ ⊆ {0, 1, 3, 4} ∨ σ ⊆ {1, 2, 3, 4}) :
    σ ∈ octahedralSphere3After23 := by
  refine octahedralSphere3After23_mem_iff.mpr ⟨hne, ?_⟩
  by_cases h1 : (1 : Fin 6) ∈ σ <;> by_cases h3 : (3 : Fin 6) ∈ σ <;>
    by_cases h4 : (4 : Fin 6) ∈ σ
  · exfalso; apply hne134
    exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) (by simpa using hcard)).symm
  · rcases hsub with h | h
    · exact ⟨{0, 1, 2, 3}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 1, 2, 3}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
  · rcases hsub with h | h
    · exact ⟨{0, 1, 2, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 1, 2, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
  · rcases hsub with h | h
    · exact ⟨{0, 1, 2, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 1, 2, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
  · rcases hsub with h | h
    · exact ⟨{0, 2, 3, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 2, 3, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
  · rcases hsub with h | h
    · exact ⟨{0, 2, 3, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 2, 3, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
  · rcases hsub with h | h
    · exact ⟨{0, 2, 3, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 2, 3, 4}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
  · rcases hsub with h | h
    · exact ⟨{0, 1, 2, 3}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩
    · exact ⟨{0, 1, 2, 3}, by decide, fun y hy ↦ by have := h hy; fin_cases y <;> simp_all⟩

private lemma mem_oct2_of_card_le_two {σ : Finset (Fin 6)} (hne : σ.Nonempty) (hcard : σ.card ≤ 2) :
    σ ∈ octahedralSphere3After23 := by
  by_cases h02 : ({0, 2} : Finset (Fin 6)) ⊆ σ
  · have heq : σ = {0, 2} :=
      (Finset.eq_of_subset_of_card_le h02 (by simpa using hcard)).symm
    exact octahedralSphere3After23_mem_iff.mpr ⟨hne, {0, 1, 2, 3}, by decide, heq ▸ by decide⟩
  · obtain ⟨-, φ, hφ, hσφ⟩ := octahedralSphere3_mem_iff.mp
      (mem_oct1_of_card_le_three hne (hcard.trans (by omega)) h02)
    have h6 : ∀ ψ ∈ octahedralSphere3Facets,
        ψ ∈ octahedralSphere3After23Facets ∨ ψ = {0, 1, 3, 4} ∨ ψ = {1, 2, 3, 4} := by decide
    rcases h6 φ hφ with hφ2 | rfl | rfl
    · exact octahedralSphere3After23_mem_iff.mpr ⟨hne, φ, hφ2, hσφ⟩
    · exact mem_oct2_of_subset_0134_or_1234 hne (hcard.trans (by omega))
        (fun h ↦ by have := h ▸ hcard; simp at this) (Or.inl hσφ)
    · exact mem_oct2_of_subset_0134_or_1234 hne (hcard.trans (by omega))
        (fun h ↦ by have := h ▸ hcard; simp at this) (Or.inr hσφ)

private lemma fiveVertexFaceSet_castSucc (k : Fin 5) :
    fiveVertexFaceSet (Fin.castSuccOrderEmb (n := 5)) k =
      match k with
      | 0 => {1, 2, 3, 4}
      | 1 => {0, 2, 3, 4}
      | 2 => {0, 1, 3, 4}
      | 3 => {0, 1, 2, 4}
      | 4 => {0, 1, 2, 3} := by
  rw [fiveVertexFaceSet_def]
  ext x
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Fin.coe_castSuccOrderEmb]
  fin_cases k <;> fin_cases x <;> decide

private lemma card_four_pair02 (x y : Fin 6) :
    x ≠ 0 → x ≠ 2 → y ≠ 0 → y ≠ 2 → x ≠ y → ({0, 2, x, y} : Finset (Fin 6)).card = 4 := by
  revert x y
  decide

private lemma subset_pair02_cases {s : Finset (Fin 6)} {x y : Fin 6}
    (hx0 : x ≠ 0) (hx2 : x ≠ 2) (hy0 : y ≠ 0) (hy2 : y ≠ 2) (hxy : x ≠ y)
    (h02 : ({0, 2} : Finset (Fin 6)) ⊆ s) (hsub : s ⊆ {0, 2, x, y}) (hcard : s.card ≤ 3) :
    s = {0, 2} ∨ s = {0, 2, x} ∨ s = {0, 2, y} := by
  have fin_sub : ∀ {t : Finset (Fin 6)}, (∀ w ∈ t, w ∈ s) → (∀ w ∈ s, w ∈ t) → s = t :=
    fun hts hst ↦ Finset.Subset.antisymm hst hts
  by_cases hx : x ∈ s
  · have hy : y ∉ s := fun hy ↦ by
      have h4 : ({0, 2, x, y} : Finset (Fin 6)) ⊆ s := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact h02 (by decide)
        · exact h02 (by decide)
        · exact hx
        · exact hy
      have hc := card_four_pair02 x y hx0 hx2 hy0 hy2 hxy
      have := Finset.card_le_card h4
      omega
    refine Or.inr (Or.inl (fin_sub (fun w hw ↦ ?_) (fun w hw ↦ ?_)))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> [exact h02 (by decide); exact h02 (by decide); exact hx]
    · have := hsub hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hw hy
  · by_cases hy : y ∈ s
    · refine Or.inr (Or.inr (fin_sub (fun w hw ↦ ?_) (fun w hw ↦ ?_)))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> [exact h02 (by decide); exact h02 (by decide); exact hy]
      · have := hsub hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hw hx
        · exact Or.inr (Or.inr rfl)
    · refine Or.inl (fin_sub (fun w hw ↦ h02 hw) (fun w hw ↦ ?_))
      have := hsub hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hw hx
      · exact absurd hw hy

/-- `(octahedralSphere3, octahedralChain1)` transitions to
`(octahedralSphere3After23, octahedralChain2)` via a genuine Pachner 2-3 move on
`Fin.castSuccOrderEmb : Fin 5 ↪o Fin 6` (`{0, 1, 2, 3, 4}`). -/
theorem isPachner23Move_octahedralSphere3 :
    IsPachner23Move octahedralSphere3 octahedralChain1
      octahedralSphere3After23 octahedralChain2 (Fin.castSuccOrderEmb (n := 5)) 0 2 1 where
  poles_ne := by decide
  eps_sq := by norm_num
  edge_notMem_left := by
    simp only [Fin.coe_castSuccOrderEmb, octahedralSphere3_mem_iff]
    decide
  left_mem k hk := by
    refine octahedralSphere3_mem_iff.mpr ?_
    fin_cases k <;> simp at hk <;> rw [fiveVertexFaceSet_castSucc] <;> decide
  right_mem k hk := by
    refine octahedralSphere3After23_mem_iff.mpr ?_
    fin_cases k <;> simp at hk <;> rw [fiveVertexFaceSet_castSucc] <;> decide
  cells_iff σ hcard := by
    have himg : (Finset.univ \ ({0, 2} : Finset (Fin 5))).image
        (fiveVertexFaceSet (Fin.castSuccOrderEmb (n := 5))) =
        {({0, 2, 3, 4} : Finset (Fin 6)), {0, 1, 2, 4}, {0, 1, 2, 3}} := by
      ext τ
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      constructor
      · rintro ⟨k, ⟨hk0, hk2⟩, rfl⟩
        rw [fiveVertexFaceSet_castSucc]
        fin_cases k <;> simp_all
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, ⟨by decide, by decide⟩, by rw [fiveVertexFaceSet_castSucc]⟩
        · exact ⟨3, ⟨by decide, by decide⟩, by rw [fiveVertexFaceSet_castSucc]⟩
        · exact ⟨4, ⟨by decide, by decide⟩, by rw [fiveVertexFaceSet_castSucc]⟩
    rw [fiveVertexFaceSet_castSucc 0, fiveVertexFaceSet_castSucc 2, himg]
    have hL : ∀ φ ∈ octahedralSphere3Facets,
        φ ∉ ({({1, 2, 3, 4} : Finset (Fin 6)), {0, 1, 3, 4}} : Finset (Finset (Fin 6))) →
        φ ∈ octahedralSphere3After23Facets ∧
          φ ∉ ({({0, 2, 3, 4} : Finset (Fin 6)), {0, 1, 2, 4}, {0, 1, 2, 3}} :
            Finset (Finset (Fin 6))) := by decide
    have hR : ∀ φ ∈ octahedralSphere3After23Facets,
        φ ∉ ({({0, 2, 3, 4} : Finset (Fin 6)), {0, 1, 2, 4}, {0, 1, 2, 3}} :
          Finset (Finset (Fin 6))) →
        φ ∈ octahedralSphere3Facets ∧
          φ ∉ ({({1, 2, 3, 4} : Finset (Fin 6)), {0, 1, 3, 4}} :
            Finset (Finset (Fin 6))) := by decide
    constructor
    · rintro ⟨hmem, hnot⟩
      obtain ⟨-, φ, hφ, hσφ⟩ := octahedralSphere3_mem_iff.mp hmem
      have hcard4 : ∀ ψ ∈ octahedralSphere3Facets, ψ.card = 4 := by decide
      have heq : σ = φ := Finset.eq_of_subset_of_card_le hσφ (by rw [hcard, hcard4 φ hφ])
      subst heq
      obtain ⟨hφ2, hnot2⟩ := hL σ hφ hnot
      exact ⟨octahedralSphere3After23_mem_iff.mpr
        ⟨Finset.card_pos.mp (by omega), σ, hφ2, Finset.Subset.rfl⟩, hnot2⟩
    · rintro ⟨hmem, hnot⟩
      obtain ⟨-, φ, hφ, hσφ⟩ := octahedralSphere3After23_mem_iff.mp hmem
      have hcard4 : ∀ ψ ∈ octahedralSphere3After23Facets, ψ.card = 4 := by decide
      have heq : σ = φ := Finset.eq_of_subset_of_card_le hσφ (by rw [hcard, hcard4 φ hφ])
      subst heq
      obtain ⟨hφ1, hnot1⟩ := hR σ hφ hnot
      exact ⟨octahedralSphere3_mem_iff.mpr
        ⟨Finset.card_pos.mp (by omega), σ, hφ1, Finset.Subset.rfl⟩, hnot1⟩
  chain_ext σ₁ σ₂ heq hnot := by
    have hmem : σ₂.1.1 ∈ octahedralSphere3Facets := by
      obtain ⟨-, ψ, hψ, hσψ⟩ := σ₁.1.2
      have hcard4 : ∀ φ ∈ octahedralSphere3Facets, φ.card = 4 := by decide
      exact heq ▸ ((Finset.eq_of_subset_of_card_le hσψ (by rw [σ₁.2, hcard4 ψ hψ])) ▸ hψ)
    rw [fiveVertexFaceSet_castSucc 0, fiveVertexFaceSet_castSucc 2, heq] at hnot
    simp only [octahedralChain1, octahedralChain2, Finsupp.add_apply, Finsupp.single_apply,
      realCell_eq_iff, oct1Cell_val, oct2Cell_val, heq]
    simp only [octahedralSphere3Facets, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    all_goals
      rw [h] at hnot ⊢
      first
      | exact absurd (by decide : _ ∈ ({({1, 2, 3, 4} : Finset (Fin 6)), {0, 1, 3, 4}} :
          Finset (Finset (Fin 6)))) hnot
      | decide
  chain_left σ k hk hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have h0 : σ.1.1 = {1, 2, 3, 4} := hσ.trans (fiveVertexFaceSet_castSucc 0)
      simp only [octahedralChain1, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
        oct1Cell_val, h0]
      decide
    · have h2 : σ.1.1 = {0, 1, 3, 4} := hσ.trans (fiveVertexFaceSet_castSucc 2)
      simp only [octahedralChain1, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
        oct1Cell_val, h2]
      decide
  chain_right σ k hk hσ := by
    fin_cases k
    · exact absurd (by decide) hk
    · have h1 : σ.1.1 = {0, 2, 3, 4} := hσ.trans (fiveVertexFaceSet_castSucc 1)
      simp only [octahedralChain2, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
        oct2Cell_val, h1]
      decide
    · exact absurd (by decide) hk
    · have h3 : σ.1.1 = {0, 1, 2, 4} := hσ.trans (fiveVertexFaceSet_castSucc 3)
      simp only [octahedralChain2, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
        oct2Cell_val, h3]
      decide
    · have h4 : σ.1.1 = {0, 1, 2, 3} := hσ.trans (fiveVertexFaceSet_castSucc 4)
      simp only [octahedralChain2, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
        oct2Cell_val, h4]
      decide
  edges_iff a b := by
    have h02v : ({(Fin.castSuccOrderEmb (n := 5)) 0,
        (Fin.castSuccOrderEmb (n := 5)) 2} : Finset (Fin 6)) = {0, 2} := by
      simp
    rw [h02v]
    constructor
    · intro _
      by_cases heq : ({a, b} : Finset (Fin 6)) = {0, 2}
      · exact Or.inr heq
      · refine Or.inl (mem_oct1_of_card_le_three (Finset.insert_nonempty _ _)
          (Finset.card_le_two.trans (by omega)) fun h02 ↦ heq ?_)
        exact (Finset.eq_of_subset_of_card_le h02 (by simpa using Finset.card_le_two)).symm
    · intro _
      exact mem_oct2_of_card_le_two (Finset.insert_nonempty _ _) Finset.card_le_two
  tri_left a b d hmem := by
    obtain ⟨hne, φ, hφ, hsub⟩ := octahedralSphere3_mem_iff.mp hmem
    have h6 : ∀ ψ ∈ octahedralSphere3Facets,
        ψ ∈ octahedralSphere3After23Facets ∨ ψ = {0, 1, 3, 4} ∨ ψ = {1, 2, 3, 4} := by decide
    have hv134 : (Finset.univ \ ({0, 2} : Finset (Fin 5))).image
        (Fin.castSuccOrderEmb (n := 5)) = ({1, 3, 4} : Finset (Fin 6)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, Fin.coe_castSuccOrderEmb, true_and, not_or]
      fin_cases x <;> decide
    rw [hv134]
    by_cases h134 : ({a, b, d} : Finset (Fin 6)) = {1, 3, 4}
    · exact Or.inr h134
    rcases h6 φ hφ with hφ2 | rfl | rfl
    · exact Or.inl (octahedralSphere3After23_mem_iff.mpr ⟨hne, φ, hφ2, hsub⟩)
    · exact Or.inl (mem_oct2_of_subset_0134_or_1234 hne Finset.card_le_three h134 (Or.inl hsub))
    · exact Or.inl (mem_oct2_of_subset_0134_or_1234 hne Finset.card_le_three h134 (Or.inr hsub))
  tri_right a b d hmem := by
    have hv02 : ({(Fin.castSuccOrderEmb (n := 5)) 0,
        (Fin.castSuccOrderEmb (n := 5)) 2} : Finset (Fin 6)) = {0, 2} := by
      simp
    have hv012 : ({(Fin.castSuccOrderEmb (n := 5)) 0, (Fin.castSuccOrderEmb (n := 5)) 2,
        (Fin.castSuccOrderEmb (n := 5)) 1} : Finset (Fin 6)) = {0, 1, 2} := by
      ext x; fin_cases x <;> decide
    have hv023 : ({(Fin.castSuccOrderEmb (n := 5)) 0, (Fin.castSuccOrderEmb (n := 5)) 2,
        (Fin.castSuccOrderEmb (n := 5)) 3} : Finset (Fin 6)) = {0, 2, 3} := by
      simp
    have hv024 : ({(Fin.castSuccOrderEmb (n := 5)) 0, (Fin.castSuccOrderEmb (n := 5)) 2,
        (Fin.castSuccOrderEmb (n := 5)) 4} : Finset (Fin 6)) = {0, 2, 4} := by
      simp
    rw [hv02]
    by_cases h02 : ({0, 2} : Finset (Fin 6)) ⊆ {a, b, d}
    · obtain ⟨-, φ, hφ, hsub⟩ := octahedralSphere3After23_mem_iff.mp hmem
      have hsub0 : ({0, 2} : Finset (Fin 6)) ⊆ φ := h02.trans hsub
      have hcand : ∀ ψ ∈ octahedralSphere3After23Facets, ({0, 2} : Finset (Fin 6)) ⊆ ψ →
          ψ = {0, 1, 2, 3} ∨ ψ = {0, 1, 2, 4} ∨ ψ = {0, 2, 3, 4} := by decide
      rcases hcand φ hφ hsub0 with rfl | rfl | rfl
      · have hsub' : ({a, b, d} : Finset (Fin 6)) ⊆ {0, 2, 1, 3} := fun z hz ↦ by
          have := hsub hz; fin_cases z <;> simp_all
        rcases subset_pair02_cases (by decide) (by decide) (by decide) (by decide) (by decide)
            h02 hsub' Finset.card_le_three with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨1, by decide, h.trans (by rw [hv012]; decide)⟩)
        · exact Or.inr (Or.inr ⟨3, by decide, h.trans (by rw [hv023])⟩)
      · have hsub' : ({a, b, d} : Finset (Fin 6)) ⊆ {0, 2, 1, 4} := fun z hz ↦ by
          have := hsub hz; fin_cases z <;> simp_all
        rcases subset_pair02_cases (by decide) (by decide) (by decide) (by decide) (by decide)
            h02 hsub' Finset.card_le_three with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨1, by decide, h.trans (by rw [hv012]; decide)⟩)
        · exact Or.inr (Or.inr ⟨4, by decide, h.trans (by rw [hv024])⟩)
      · rcases subset_pair02_cases (by decide) (by decide) (by decide) (by decide) (by decide)
            h02 hsub Finset.card_le_three with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨3, by decide, h.trans (by rw [hv023])⟩)
        · exact Or.inr (Or.inr ⟨4, by decide, h.trans (by rw [hv024])⟩)
    · exact Or.inl (mem_oct1_of_card_le_three (Finset.insert_nonempty _ _) Finset.card_le_three h02)

private lemma mem_oct1_one_pair (x : Fin 6) : ({1, x} : Finset (Fin 6)) ∈ octahedralSphere3 :=
  mem_oct1_of_card_le_three (Finset.insert_nonempty _ _) (Finset.card_le_two.trans (by omega))
    fun h02 ↦ by
      have h0 : (0 : Fin 6) ∈ ({1, x} : Finset (Fin 6)) := h02 (by decide)
      have h2 : (2 : Fin 6) ∈ ({1, x} : Finset (Fin 6)) := h02 (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h2
      rcases h0 with h01 | rfl
      · exact absurd h01 (by decide)
      · rcases h2 with h21 | h20 <;> exact absurd (by first | exact h21 | exact h20) (by decide)

private lemma mem_oct1_pair_one (x : Fin 6) : ({x, 1} : Finset (Fin 6)) ∈ octahedralSphere3 := by
  simpa [Finset.pair_comm] using mem_oct1_one_pair x

private lemma octahedral_eval_eq_one_pair {G : Type*} [Group G]
    (φ : FlatColoring octahedralSphere3 G) {u v : Fin 6}
    (huv : ({u, v} : Finset (Fin 6)) ∈ octahedralSphere3) :
    (φ.eval (mem_oct1_one_pair u))⁻¹ * φ.eval (mem_oct1_one_pair v) = φ.eval huv := by
  have hne02 : ¬ ({0, 2} : Finset (Fin 6)) ⊆ {u, v} := not_pair02_subset_of_mem_oct1 huv
  have htri : ({u, 1, v} : Finset (Fin 6)) ∈ octahedralSphere3 :=
    mem_oct1_of_card_le_three (Finset.insert_nonempty _ _) Finset.card_le_three fun hsub ↦ by
      apply hne02
      intro z hz
      have h' := hsub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
      rcases h' with rfl | h1 | rfl
      · exact Or.inl rfl
      · exfalso
        have h02 : z = 0 ∨ z = 2 := by
          fin_cases z <;> simp_all
        rcases h02 with rfl | rfl <;> exact absurd h1 (by decide)
      · exact Or.inr rfl
  rw [← φ.eval_symm (mem_oct1_one_pair u) (mem_oct1_pair_one u)]
  exact (φ.eval_triangle (mem_oct1_pair_one u) (mem_oct1_one_pair v) huv htri).symm

private noncomputable def octahedralPullback {G : Type*} [Group G]
    (φ : FlatColoring octahedralSphere3 G) :
    FlatColoring (⊤ : AbstractSimplicialComplex (Fin 6)) G where
  toFun e := (φ.eval (mem_oct1_one_pair e.1.1))⁻¹ * φ.eval (mem_oct1_one_pair e.1.2)
  isFlat := (isFlatEdgeColoring_def _ _).mpr ⟨fun _ _ _ _ ↦ by group, fun _ _ ↦ by group⟩

private lemma octahedralPullback_eval_of_mem {G : Type*} [Group G]
    (φ : FlatColoring octahedralSphere3 G) {u v : Fin 6}
    (huv : ({u, v} : Finset (Fin 6)) ∈ octahedralSphere3)
    (htop : ({u, v} : Finset (Fin 6)) ∈ (⊤ : AbstractSimplicialComplex (Fin 6))) :
    (octahedralPullback φ).eval htop = φ.eval huv := by
  rw [FlatColoring.eval_def]
  exact octahedral_eval_eq_one_pair φ huv

private def skipOneIdx : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]

private noncomputable def octahedralFlatColoringEquiv (G : Type*) [Group G] :
    FlatColoring octahedralSphere3 G ≃ (Fin 5 → G) where
  toFun φ i := φ.eval (mem_oct1_one_pair (skipOneIdx i))
  invFun g :=
    let val : Fin 6 → G := ![g 0, 1, g 1, g 2, g 3, g 4]
    { toFun := fun e ↦ (val e.1.1)⁻¹ * val e.1.2
      isFlat := (isFlatEdgeColoring_def _ _).mpr ⟨fun _ _ _ _ ↦ by group, fun _ _ ↦ by group⟩ }
  left_inv φ := by
    ext x y hxy
    let val : Fin 6 → G := ![
      φ.eval (mem_oct1_one_pair (skipOneIdx 0)),
      1,
      φ.eval (mem_oct1_one_pair (skipOneIdx 1)),
      φ.eval (mem_oct1_one_pair (skipOneIdx 2)),
      φ.eval (mem_oct1_one_pair (skipOneIdx 3)),
      φ.eval (mem_oct1_one_pair (skipOneIdx 4))]
    have hval : ∀ z : Fin 6, val z = φ.eval (mem_oct1_one_pair z) := fun z ↦ by
      fin_cases z <;> try rfl
      exact (φ.eval_self 1 _).symm
    dsimp only
    rw [FlatColoring.eval_def]
    change (val x)⁻¹ * val y = φ.eval hxy
    rw [hval x, hval y]
    exact octahedral_eval_eq_one_pair φ hxy
  right_inv g := by
    ext i
    dsimp only
    rw [FlatColoring.eval_def]
    fin_cases i <;> simp [skipOneIdx]

/-- Exact evaluation of the Dijkgraaf--Witten state sum on `(octahedralSphere3, octahedralChain1)`
for every finite group `G` and multiplicative 3-cocycle `α`: every flat coloring has Boltzmann
weight `1` since `octahedralChain1 = ∂([01345] + [12345])`, yielding `(Fintype.card G : R)⁻¹`. -/
theorem dijkgraafWittenStateSum_octahedralSphere3 {G : Type*} {A : Type*} {R : Type*}
    [Group G] [Fintype G] [CommGroup A] [Field R]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum octahedralSphere3 octahedralChain1 α χ = (Fintype.card G : R)⁻¹ := by
  classical
  have hboltz : ∀ φ : FlatColoring octahedralSphere3 G,
      boltzmannWeight octahedralSphere3 octahedralChain1 α φ = 1 := fun φ ↦ by
    let φTop := octahedralPullback φ
    have hw_top : ∀ (σ₁ : RealizationCell octahedralSphere3 3)
        (σ₂ : RealizationCell (⊤ : AbstractSimplicialComplex (Fin 6)) 3),
        σ₁.1.1 = σ₂.1.1 → simplexWeight α σ₁ φ = simplexWeight α σ₂ φTop := fun σ₁ σ₂ h ↦ by
      rw [simplexWeight_def, simplexWeight_def]
      congr 1; ext i
      have hv := vertexEmbedding_eq_of_set_eq σ₁ σ₂ h
      rw [simplexEdgeTuple_apply, simplexEdgeTuple_apply]
      have htop₁ :
          ({σ₁.vertexEmbedding i.castSucc, σ₁.vertexEmbedding i.succ} : Finset (Fin 6)) ∈
            (⊤ : AbstractSimplicialComplex (Fin 6)) :=
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)
      have heq : φTop.eval htop₁ = φ.eval (pair_mem_of_cell σ₁ i.castSucc i.succ) :=
        octahedralPullback_eval_of_mem φ (pair_mem_of_cell σ₁ i.castSucc i.succ) htop₁
      exact heq.symm.trans (φTop.eval_congr (congrFun hv i.castSucc) (congrFun hv i.succ)
        htop₁ (pair_mem_of_cell σ₂ i.castSucc i.succ))
    have hcoc1 := prod_face_simplexWeight_eq_one hα cell01345 φTop
    have hcoc2 := prod_face_simplexWeight_eq_one hα cell12345 φTop
    rw [Fin.prod_univ_five] at hcoc1 hcoc2
    rw [boltzmannWeight_def]
    have hsub : ∀ σ : RealizationCell octahedralSphere3 3,
        σ.1.1 ∈ octahedralSphere3Facets := fun σ ↦ by
      obtain ⟨-, ψ, hψ, hσψ⟩ := σ.1.2
      have hcard4 : ∀ φ ∈ octahedralSphere3Facets, φ.card = 4 := by decide
      exact (Finset.eq_of_subset_of_card_le hσψ (by rw [σ.2, hcard4 ψ hψ])) ▸ hψ
    let c0345 := oct1Cell {0, 3, 4, 5} (by decide) (by decide)
    let c0145 := oct1Cell {0, 1, 4, 5} (by decide) (by decide)
    let c0135 := oct1Cell {0, 1, 3, 5} (by decide) (by decide)
    let c0134 := oct1Cell {0, 1, 3, 4} (by decide) (by decide)
    let c2345 := oct1Cell {2, 3, 4, 5} (by decide) (by decide)
    let c1245 := oct1Cell {1, 2, 4, 5} (by decide) (by decide)
    let c1235 := oct1Cell {1, 2, 3, 5} (by decide) (by decide)
    let c1234 := oct1Cell {1, 2, 3, 4} (by decide) (by decide)
    let g : Fin 8 → RealizationCell octahedralSphere3 3 :=
      ![c0345, c0145, c0135, c0134, c2345, c1245, c1235, c1234]
    have hg_inj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd (congrArg (fun x ↦ x.1.1) hij) (by decide)
    have hg_surj : Function.Surjective g := fun σ ↦ by
      have hmem := hsub σ
      simp only [octahedralSphere3Facets, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · exact ⟨0, RealizationCell.ext h.symm⟩
      · exact ⟨1, RealizationCell.ext h.symm⟩
      · exact ⟨2, RealizationCell.ext h.symm⟩
      · exact ⟨3, RealizationCell.ext h.symm⟩
      · exact ⟨4, RealizationCell.ext h.symm⟩
      · exact ⟨5, RealizationCell.ext h.symm⟩
      · exact ⟨6, RealizationCell.ext h.symm⟩
      · exact ⟨7, RealizationCell.ext h.symm⟩
    let e := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
    have he : ∀ i : Fin 8, e i = g i := fun _ ↦ rfl
    rw [← Equiv.prod_comp e, Fin.prod_univ_eight]
    simp only [he, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcs :
        octahedralChain1 c0345 = -1 ∧ octahedralChain1 c0145 = 1 ∧
        octahedralChain1 c0135 = -1 ∧ octahedralChain1 c0134 = 1 ∧
        octahedralChain1 c2345 = 1 ∧ octahedralChain1 c1245 = 1 ∧
        octahedralChain1 c1235 = -1 ∧ octahedralChain1 c1234 = 1 := by
      simp only [octahedralChain1, Finsupp.add_apply, Finsupp.single_apply, realCell_eq_iff,
        oct1Cell_val]
      decide
    rw [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2]
    rw [hw_top c0345 (cell01345.face 1) (cell01345_face_val 1).symm,
      hw_top c0145 (cell01345.face 2) (cell01345_face_val 2).symm,
      hw_top c0135 (cell01345.face 3) (cell01345_face_val 3).symm,
      hw_top c0134 (cell01345.face 4) (cell01345_face_val 4).symm,
      hw_top c2345 (cell12345.face 0) (cell12345_face_val 0).symm,
      hw_top c1245 (cell12345.face 2) (cell12345_face_val 2).symm,
      hw_top c1235 (cell12345.face 3) (cell12345_face_val 3).symm,
      hw_top c1234 (cell12345.face 4) (cell12345_face_val 4).symm]
    have h1345 : cell01345.face 0 = cell12345.face 1 :=
      RealizationCell.ext ((cell01345_face_val 0).trans (cell12345_face_val 1).symm)
    have hmul := congrArg₂ (· * ·) hcoc1 hcoc2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl, pow_zero, pow_one,
      show (-1 : ℤ) ^ 2 = 1 by decide, show (-1 : ℤ) ^ 3 = -1 by decide,
      show (-1 : ℤ) ^ 4 = 1 by decide, zpow_one, zpow_neg_one, mul_one] at hmul
    rw [← h1345] at hmul
    have hadd := congrArg Additive.ofMul hmul
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at hadd
    refine Additive.ofMul.injective ?_
    simp only [zpow_neg_one, zpow_one, ofMul_mul, ofMul_inv, ofMul_one]
    rw [← hadd]
    abel
  rw [dijkgraafWittenStateSum_def, dijkgraafWittenUnnormalized_def, vertexCount_eq_card,
    Fintype.card_fin]
  simp only [hboltz, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr (octahedralFlatColoringEquiv G), Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, show (6 : ℕ) = 5 + 1 by rfl, pow_succ, mul_inv_rev]
  calc
    (Fintype.card G : R)⁻¹ * ((Fintype.card G : R) ^ 5)⁻¹ * (Fintype.card G : R) ^ 5
      = (Fintype.card G : R)⁻¹ * (((Fintype.card G : R) ^ 5)⁻¹ * (Fintype.card G : R) ^ 5) := by
          ring
    _ = (Fintype.card G : R)⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero 5 hG), mul_one]

/-- Exact evaluation of the Dijkgraaf--Witten state sum on `(octahedralSphere3After23,
octahedralChain2)`, equal to `(Fintype.card G : R)⁻¹` by Pachner 2-3 invariance. -/
theorem dijkgraafWittenStateSum_octahedralSphere3After23 {G : Type*} {A : Type*} {R : Type*}
    [Group G] [Fintype G] [CommGroup A] [Field R]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum octahedralSphere3After23 octahedralChain2 α χ =
      (Fintype.card G : R)⁻¹ :=
  (dijkgraafWittenStateSum_eq_of_isPachner23Move isPachner23Move_octahedralSphere3 hα χ).symm.trans
    (dijkgraafWittenStateSum_octahedralSphere3 hα χ hG)

end OctahedralSphere23

end Papers.arxiv_2309_01735
