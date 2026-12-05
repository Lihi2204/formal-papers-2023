module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cesa, Arash Behboodi, "Algebraic
   Topological Networks via the Persistent Local Homology Sheaf", arXiv:2311.10156 (v1),
   https://arxiv.org/abs/2311.10156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Papers.arxiv_2311_10156.ExamplesHomology

/-!
# Concrete Cohomological Persistence Arrow Witnesses

This module constructs the worked cohomological filtration witness for Appendix C.3
(`apx_algorithm.tex:125-148`, Eq. 10) of Gabriele Cesa and Arash Behboodi, *Algebraic Topological
Networks via the Persistent Local Homology Sheaf* (`arXiv:2311.10156v1`).

Specifically, for the 2-step filtration `hollowToFilledFiltration` from the hollow triangle
boundary `S_0 = ∂Δ^2 ≅ S^1` to the filled 2-simplex `S_1 = Δ^2`, we prove:
* `Nontrivial (H^1(S_0; ℚ))` (`hollowTriangle_cohomology_one_nontrivial`);
* `Subsingleton (H^1(S_1; ℚ))` (`filledTriangle_cohomology_one_subsingleton`);
* no injective covariant linear map `H^1(S_0; ℚ) →ₗ[ℚ] H^1(S_1; ℚ)` exists, whereas the
  contravariant restriction pullback `subcomplexCohomologyPullback : H^1(S_1; ℚ) ⟶ H^1(S_0; ℚ)`
  is canonical and has range `⊥` (`hollowToFilled_no_injective_covariant_map`).
-/

public section

open CategoryTheory

namespace Papers.arxiv_2311_10156

section AppendixC3ContravariantArrowWitness

/-- Filled 2-simplex `Δ^2` on `Fin 3` (all 7 nonempty subsets of `{0, 1, 2}`). -/
def filledTriangleComplex : AbstractSimplicialComplex (Fin 3) :=
  complexOfMaximal {{0, 1, 2}} fun v => by
    fin_cases v
    · decide
    · decide
    · decide

/-- Hollow triangle boundary `∂Δ^2 ≅ S^1` (3 vertices and 3 edges, closed subcomplex). -/
def hollowTriangleSet : Set (Finset (Fin 3)) :=
  {σ : Finset (Fin 3) | σ.Nonempty ∧ σ.card ≤ 2}

theorem isAlexandrovClosed_hollowTriangleSet :
    IsAlexandrovClosed filledTriangleComplex hollowTriangleSet := by
  refine ⟨fun σ hσ => ⟨hσ.1, {0, 1, 2}, by simp, Finset.subset_univ σ⟩, ?_⟩
  intro σ τ hσ hτ hτσ
  exact ⟨hτ, (Finset.card_le_card hτσ).trans hσ.2⟩

/-- Two-step filtration adding the single 2-simplex `{0, 1, 2}` at `t = 1` (`S_0 = ∂Δ^2`,
`S_1 = Δ^2`), matching the single-simplex addition hypothesis of Appendix C.3
(`apx_algorithm.tex:122`). -/
def hollowToFilledFiltration : SimplicialFiltration filledTriangleComplex (Fin 2) where
  subcomplex t := if t = 0 then hollowTriangleSet else filledTriangleComplex.faces
  closed t := by
    fin_cases t
    · exact isAlexandrovClosed_hollowTriangleSet
    · refine ⟨Set.Subset.rfl, ?_⟩
      intro σ τ hσ hτ hτσ
      exact (filledTriangleComplex.isRelLowerSet_faces hσ).2 hτσ hτ
  mono {t₁ t₂} hle := by
    fin_cases t₁
    · fin_cases t₂
      · exact Set.Subset.rfl
      · exact isAlexandrovClosed_hollowTriangleSet.1
    · fin_cases t₂
      · exfalso
        revert hle
        decide
      · exact Set.Subset.rfl

private theorem hollowTriangle_no_two_cells {k : ℕ} (hk : 2 ≤ k)
    (c : filledTriangleComplex.RealizationCell k) (hc : c.1.1 ∈ hollowTriangleSet) : False := by
  have hcard := hc.2
  rw [c.2] at hcard
  omega

private theorem filledTriangle_edge_cases (c : filledTriangleComplex.RealizationCell 1) :
    c = cellOfFace filledTriangleComplex {0, 1}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) ∨
    c = cellOfFace filledTriangleComplex {1, 2}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) ∨
    c = cellOfFace filledTriangleComplex {0, 2}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) := by
  rcases c with ⟨⟨σ, hσ⟩, hcard⟩
  have hcases : σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {0, 2} := by
    have h2 : σ.card = 2 := hcard
    clear hσ hcard
    revert σ
    decide
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext (Subtype.ext rfl))
  · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext rfl)))
  · exact Or.inr (Or.inr (Subtype.ext (Subtype.ext rfl)))

private theorem fin3_pair_faces (c : filledTriangleComplex.RealizationCell 1)
    {a b : Fin 3} (hab : a < b) (hc : c.1.1 = {a, b}) :
    (c.face 0).1.1 = {b} ∧ (c.face 1).1.1 = {a} := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hm0 : c.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 3)) := hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 3)) := hc ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hv0 : c.vertexEmbedding 0 = a := by
    rcases hm0 with h0 | h0
    · exact h0
    · rcases hm1 with h1 | h1
      · omega
      · omega
  have hv1 : c.vertexEmbedding 1 = b := by
    rcases hm1 with h1 | h1
    · omega
    · exact h1
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val, hc, hv0, hv1]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨by omega, Or.inr rfl⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨by omega, Or.inl rfl⟩

private theorem fin3_triple_faces (c : filledTriangleComplex.RealizationCell 2)
    {a b d : Fin 3} (hab : a < b) (hbd : b < d) (hc : c.1.1 = {a, b, d}) :
    (c.face 0).1.1 = {b, d} ∧ (c.face 1).1.1 = {a, d} ∧ (c.face 2).1.1 = {a, b} := by
  have hlt01 : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have hlt12 : c.vertexEmbedding 1 < c.vertexEmbedding 2 :=
    c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm0 : c.vertexEmbedding 0 ∈ ({a, b, d} : Finset (Fin 3)) := hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({a, b, d} : Finset (Fin 3)) := hc ▸ c.vertexEmbedding_mem 1
  have hm2 : c.vertexEmbedding 2 ∈ ({a, b, d} : Finset (Fin 3)) := hc ▸ c.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hv0 : c.vertexEmbedding 0 = a := by
    rcases hm0 with h0 | h0 | h0
    · exact h0
    · rcases hm1 with h1 | h1 | h1
      · omega
      · omega
      · rcases hm2 with h2 | h2 | h2
        · omega
        · omega
        · omega
    · rcases hm1 with h1 | h1 | h1
      · omega
      · omega
      · omega
  have hv2 : c.vertexEmbedding 2 = d := by
    rcases hm2 with h2 | h2 | h2
    · omega
    · rcases hm1 with h1 | h1 | h1
      · omega
      · omega
      · omega
    · exact h2
  have hv1 : c.vertexEmbedding 1 = b := by
    rcases hm1 with h1 | h1 | h1
    · omega
    · exact h1
    · omega
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val, hc, hv0, hv1, hv2]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩

private theorem filledTriangle_boundary_012 :
    TauCeti.OrderedSimplicialChain.boundary ℚ 1
      (Finsupp.single
        (cellOfFace filledTriangleComplex {0, 1, 2}
          ⟨by decide, {0, 1, 2}, by decide, Finset.Subset.rfl⟩ (by decide)) (1 : ℚ)) =
    Finsupp.single
      (cellOfFace filledTriangleComplex {0, 1}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 +
    Finsupp.single
      (cellOfFace filledTriangleComplex {1, 2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 -
    Finsupp.single
      (cellOfFace filledTriangleComplex {0, 2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 := by
  let c012 : filledTriangleComplex.RealizationCell 2 :=
    cellOfFace filledTriangleComplex {0, 1, 2}
      ⟨by decide, {0, 1, 2}, by decide, Finset.Subset.rfl⟩ (by decide)
  have hf := fin3_triple_faces c012 (by decide : (0 : Fin 3) < 1) (by decide) rfl
  rw [boundary_two_cell_eq]
  have hf0 : c012.face 0 = (cellOfFace filledTriangleComplex {1, 2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 1) :=
    Subtype.ext (Subtype.ext hf.1)
  have hf1 : c012.face 1 = (cellOfFace filledTriangleComplex {0, 2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 1) :=
    Subtype.ext (Subtype.ext hf.2.1)
  have hf2 : c012.face 2 = (cellOfFace filledTriangleComplex {0, 1}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 1) :=
    Subtype.ext (Subtype.ext hf.2.2)
  rw [hf0, hf1, hf2]
  abel

private theorem hollowTriangle_cycle_boundary_zero :
    TauCeti.OrderedSimplicialChain.boundary ℚ 0
      (Finsupp.single
        (cellOfFace filledTriangleComplex {0, 1}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 +
       Finsupp.single
        (cellOfFace filledTriangleComplex {1, 2}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 -
       Finsupp.single
        (cellOfFace filledTriangleComplex {0, 2}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1) = 0 := by
  rw [← filledTriangle_boundary_012]
  exact LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary ℚ 0) _

private theorem filledTriangle_boundary_01 :
    TauCeti.OrderedSimplicialChain.boundary ℚ 0
      (Finsupp.single
        (cellOfFace filledTriangleComplex {0, 1}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) (1 : ℚ)) =
    Finsupp.single
      (cellOfFace filledTriangleComplex {1}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 -
    Finsupp.single
      (cellOfFace filledTriangleComplex {0}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 := by
  let c01 : filledTriangleComplex.RealizationCell 1 :=
    cellOfFace filledTriangleComplex {0, 1}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
  have hf := fin3_pair_faces c01 (by decide : (0 : Fin 3) < 1) rfl
  rw [boundary_one_cell_eq]
  have hf0 : c01.face 0 = (cellOfFace filledTriangleComplex {1}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 0) :=
    Subtype.ext (Subtype.ext hf.1)
  have hf1 : c01.face 1 = (cellOfFace filledTriangleComplex {0}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 0) :=
    Subtype.ext (Subtype.ext hf.2)
  rw [hf0, hf1]

private theorem filledTriangle_boundary_02 :
    TauCeti.OrderedSimplicialChain.boundary ℚ 0
      (Finsupp.single
        (cellOfFace filledTriangleComplex {0, 2}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) (1 : ℚ)) =
    Finsupp.single
      (cellOfFace filledTriangleComplex {2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 -
    Finsupp.single
      (cellOfFace filledTriangleComplex {0}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 := by
  let c02 : filledTriangleComplex.RealizationCell 1 :=
    cellOfFace filledTriangleComplex {0, 2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
  have hf := fin3_pair_faces c02 (by decide : (0 : Fin 3) < 2) rfl
  rw [boundary_one_cell_eq]
  have hf0 : c02.face 0 = (cellOfFace filledTriangleComplex {2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 0) :=
    Subtype.ext (Subtype.ext hf.1)
  have hf1 : c02.face 1 = (cellOfFace filledTriangleComplex {0}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 0) :=
    Subtype.ext (Subtype.ext hf.2)
  rw [hf0, hf1]

private theorem filledTriangle_boundary_12 :
    TauCeti.OrderedSimplicialChain.boundary ℚ 0
      (Finsupp.single
        (cellOfFace filledTriangleComplex {1, 2}
          ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) (1 : ℚ)) =
    Finsupp.single
      (cellOfFace filledTriangleComplex {2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 -
    Finsupp.single
      (cellOfFace filledTriangleComplex {1}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)) 1 := by
  let c12 : filledTriangleComplex.RealizationCell 1 :=
    cellOfFace filledTriangleComplex {1, 2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
  have hf := fin3_pair_faces c12 (by decide : (1 : Fin 3) < 2) rfl
  rw [boundary_one_cell_eq]
  have hf0 : c12.face 0 = (cellOfFace filledTriangleComplex {2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 0) :=
    Subtype.ext (Subtype.ext hf.1)
  have hf1 : c12.face 1 = (cellOfFace filledTriangleComplex {1}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide) :
      filledTriangleComplex.RealizationCell 0) :=
    Subtype.ext (Subtype.ext hf.2)
  rw [hf0, hf1]

/-- At `t = 0` (`S_0 = ∂Δ^2`), `H^1(S_0; ℚ)` is nontrivial (dimension 1). -/
theorem hollowTriangle_cohomology_one_nontrivial :
    Nontrivial
      (SubcomplexCohomology filledTriangleComplex (hollowToFilledFiltration.closed 0) ℚ 1) := by
  let hS0 := hollowToFilledFiltration.closed 0
  let c01 : filledTriangleComplex.RealizationCell 1 :=
    cellOfFace filledTriangleComplex {0, 1}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
  let c12 : filledTriangleComplex.RealizationCell 1 :=
    cellOfFace filledTriangleComplex {1, 2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
  let c02 : filledTriangleComplex.RealizationCell 1 :=
    cellOfFace filledTriangleComplex {0, 2}
      ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
  have hc01 : c01.1.1 ∈ hollowToFilledFiltration.subcomplex 0 := by
    change ({0, 1} : Finset (Fin 3)) ∈ hollowTriangleSet
    exact ⟨by decide, by decide⟩
  have hc12 : c12.1.1 ∈ hollowToFilledFiltration.subcomplex 0 := by
    change ({1, 2} : Finset (Fin 3)) ∈ hollowTriangleSet
    exact ⟨by decide, by decide⟩
  have hc02 : c02.1.1 ∈ hollowToFilledFiltration.subcomplex 0 := by
    change ({0, 2} : Finset (Fin 3)) ∈ hollowTriangleSet
    exact ⟨by decide, by decide⟩
  let z1 : faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 0) ℚ 1 :=
    ⟨Finsupp.single c01 1 + Finsupp.single c12 1 - Finsupp.single c02 1, by
      rw [mem_faceSupportedChains_iff]
      intro c _
      rcases filledTriangle_edge_cases c with rfl | rfl | rfl
      · exact hc01
      · exact hc12
      · exact hc02⟩
  let ω0 : (subcomplexCochainComplex filledTriangleComplex hS0 ℚ).X 1 :=
    ModuleCat.ofHom
      { toFun := fun x => ULift.up (x.1 c01)
        map_add' := fun x y => by
          ext
          simp [Finsupp.add_apply]
        map_smul' := fun r x => by
          ext
          simp [Finsupp.smul_apply] }
  have h01_12 : c01 ≠ c12 := cellOfFace_ne _ _ _ _ _ (by decide)
  have h01_02 : c01 ≠ c02 := cellOfFace_ne _ _ _ _ _ (by decide)
  refine nontrivial_cochainHomology_of_cocycle_functional
    (subcomplexCochainComplex filledTriangleComplex hS0 ℚ) 0
    ω0 ?_
    { toFun := fun η => (η.hom z1).down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ?_ ?_
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    rcases y with ⟨y, hy⟩
    have hy0 : y = 0 := by
      ext c
      by_contra hne
      exact hollowTriangle_no_two_cells (by omega) c
        (mem_faceSupportedChains_iff.mp hy c (Finsupp.mem_support_iff.mpr hne))
    have hy_eq : (⟨y, hy⟩ :
        faceSupportedChains filledTriangleComplex
          (hollowToFilledFiltration.subcomplex 0) ℚ (0 + 2)) = 0 :=
      Subtype.ext hy0
    rw [hy_eq]
    change (((subcomplexCochainComplex filledTriangleComplex hS0 ℚ).d (0 + 1) (0 + 2)).hom
      ω0).hom 0 =
      (0 : (subcomplexCochainComplex filledTriangleComplex hS0 ℚ).X (0 + 2)).hom 0
    rw [map_zero (((subcomplexCochainComplex filledTriangleComplex hS0 ℚ).d (0 + 1) (0 + 2)).hom
      ω0).hom,
      map_zero (0 : (subcomplexCochainComplex filledTriangleComplex hS0 ℚ).X (0 + 2)).hom]
  · refine LinearMap.ext fun α => ?_
    change (α.hom ⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0 z1.1,
      boundary_mapsTo_faceSupportedChains hS0 ℚ 0 z1 z1.2⟩).down = 0
    have hsub0 : (⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0 z1.1,
        boundary_mapsTo_faceSupportedChains hS0 ℚ 0 z1 z1.2⟩ :
        faceSupportedChains filledTriangleComplex
          (hollowToFilledFiltration.subcomplex 0) ℚ 0) = 0 :=
      Subtype.ext hollowTriangle_cycle_boundary_zero
    rw [hsub0]
    exact congrArg ULift.down (map_zero α.hom)
  · change (z1.1) c01 ≠ 0
    simp only [z1, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h01_12, Finsupp.single_eq_of_ne h01_02]
    norm_num

/-- At `t = 1` (`S_1 = Δ^2`), adding the single 2-simplex `{0, 1, 2}` kills the 1-cocycle, so
`H^1(S_1; ℚ) = 0` (`Subsingleton`). -/
theorem filledTriangle_cohomology_one_subsingleton :
    Subsingleton
      (SubcomplexCohomology filledTriangleComplex (hollowToFilledFiltration.closed 1) ℚ 1) := by
  let K := subcomplexCochainComplex filledTriangleComplex (hollowToFilledFiltration.closed 1) ℚ
  let sc := K.sc' 0 1 2
  have hcycles_zero : ∀ z : sc.cycles, sc.homologyπ.hom z = 0 := by
    intro z
    let ηMor : (subcomplexChainComplex filledTriangleComplex
        (hollowToFilledFiltration.closed 1) ℚ).X 1 ⟶ ModuleCat.of ℚ (ULift.{0} ℚ) :=
      sc.iCycles.hom z
    let η : faceSupportedChains filledTriangleComplex
        (hollowToFilledFiltration.subcomplex 1) ℚ 1 →ₗ[ℚ] ℚ :=
      ULift.moduleEquiv.toLinearMap.comp ηMor.hom
    have hcocycle : sc.g.hom ηMor = 0 := by
      have hcomp : (sc.iCycles ≫ sc.g).hom z = 0 := by
        rw [sc.iCycles_g]
        rfl
      exact hcomp
    let c0 : filledTriangleComplex.RealizationCell 0 :=
      cellOfFace filledTriangleComplex {0}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
    let c1 : filledTriangleComplex.RealizationCell 0 :=
      cellOfFace filledTriangleComplex {1}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
    let c2 : filledTriangleComplex.RealizationCell 0 :=
      cellOfFace filledTriangleComplex {2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
    let c01 : filledTriangleComplex.RealizationCell 1 :=
      cellOfFace filledTriangleComplex {0, 1}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
    let c12 : filledTriangleComplex.RealizationCell 1 :=
      cellOfFace filledTriangleComplex {1, 2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
    let c02 : filledTriangleComplex.RealizationCell 1 :=
      cellOfFace filledTriangleComplex {0, 2}
        ⟨by decide, {0, 1, 2}, by decide, by decide⟩ (by decide)
    let c012 : filledTriangleComplex.RealizationCell 2 :=
      cellOfFace filledTriangleComplex {0, 1, 2}
        ⟨by decide, {0, 1, 2}, by decide, Finset.Subset.rfl⟩ (by decide)
    have hc012 : Finsupp.single c012 (1 : ℚ) ∈
        faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 2 := by
      rw [mem_faceSupportedChains_iff]
      intro c hc
      rw [Finsupp.mem_support_iff] at hc
      have hceq : c = c012 := by
        by_contra hne
        simp [hne] at hc
      subst hceq
      change ({0, 1, 2} : Finset (Fin 3)) ∈ filledTriangleComplex.faces
      exact ⟨by decide, {0, 1, 2}, by decide, Finset.Subset.rfl⟩
    have hmem01 : Finsupp.single c01 (1 : ℚ) ∈
        faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 1 := by
      rw [mem_faceSupportedChains_iff]
      intro c hc
      rw [Finsupp.mem_support_iff] at hc
      have hceq : c = c01 := by
        by_contra hne
        simp [hne] at hc
      subst hceq
      change ({0, 1} : Finset (Fin 3)) ∈ filledTriangleComplex.faces
      exact ⟨by decide, {0, 1, 2}, by decide, by decide⟩
    have hmem12 : Finsupp.single c12 (1 : ℚ) ∈
        faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 1 := by
      rw [mem_faceSupportedChains_iff]
      intro c hc
      rw [Finsupp.mem_support_iff] at hc
      have hceq : c = c12 := by
        by_contra hne
        simp [hne] at hc
      subst hceq
      change ({1, 2} : Finset (Fin 3)) ∈ filledTriangleComplex.faces
      exact ⟨by decide, {0, 1, 2}, by decide, by decide⟩
    have hmem02 : Finsupp.single c02 (1 : ℚ) ∈
        faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 1 := by
      rw [mem_faceSupportedChains_iff]
      intro c hc
      rw [Finsupp.mem_support_iff] at hc
      have hceq : c = c02 := by
        by_contra hne
        simp [hne] at hc
      subst hceq
      change ({0, 2} : Finset (Fin 3)) ∈ filledTriangleComplex.faces
      exact ⟨by decide, {0, 1, 2}, by decide, by decide⟩
    have hmem_tri : Finsupp.single c01 (1 : ℚ) + Finsupp.single c12 1 - Finsupp.single c02 1 ∈
        faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 1 :=
      Submodule.sub_mem _ (Submodule.add_mem _ hmem01 hmem12) hmem02
    have htri : η ⟨Finsupp.single c01 1 + Finsupp.single c12 1 - Finsupp.single c02 1,
        hmem_tri⟩ = 0 := by
      have h0 : ((sc.g.hom ηMor).hom ⟨Finsupp.single c012 1, hc012⟩).down = 0 := by
        rw [hcocycle]
        rfl
      have hsub_eq : (⟨TauCeti.OrderedSimplicialChain.boundary ℚ 1 (Finsupp.single c012 (1 : ℚ)),
          boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 1
            (Finsupp.single c012 1) hc012⟩ :
          faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 1) =
        ⟨Finsupp.single c01 1 + Finsupp.single c12 1 - Finsupp.single c02 1, hmem_tri⟩ :=
        Subtype.ext filledTriangle_boundary_012
      change η ⟨TauCeti.OrderedSimplicialChain.boundary ℚ 1 (Finsupp.single c012 (1 : ℚ)),
        boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 1
          (Finsupp.single c012 1) hc012⟩ = 0 at h0
      rwa [hsub_eq] at h0
    let α : (subcomplexCochainComplex filledTriangleComplex
        (hollowToFilledFiltration.closed 1) ℚ).X 0 :=
      ModuleCat.ofHom
        { toFun := fun x => ULift.up
            (x.1 c1 * η ⟨Finsupp.single c01 1, hmem01⟩ +
             x.1 c2 * η ⟨Finsupp.single c02 1, hmem02⟩)
          map_add' := fun x y => by
            ext
            simp [add_mul]
            ring
          map_smul' := fun r x => by
            ext
            simp [mul_assoc]
            ring }
    have hc01_ne_c12 : c01 ≠ c12 := cellOfFace_ne _ _ _ _ _ (by decide)
    have hc12_ne_c01 : c12 ≠ c01 := hc01_ne_c12.symm
    have hc01_ne_c02 : c01 ≠ c02 := cellOfFace_ne _ _ _ _ _ (by decide)
    have hc02_ne_c01 : c02 ≠ c01 := hc01_ne_c02.symm
    have hc12_ne_c02 : c12 ≠ c02 := cellOfFace_ne _ _ _ _ _ (by decide)
    have hc02_ne_c12 : c02 ≠ c12 := hc12_ne_c02.symm
    have hc0_ne_c1 : c0 ≠ c1 := cellOfFace_ne _ _ _ _ _ (by decide)
    have hc1_ne_c0 : c1 ≠ c0 := hc0_ne_c1.symm
    have hc0_ne_c2 : c0 ≠ c2 := cellOfFace_ne _ _ _ _ _ (by decide)
    have hc2_ne_c0 : c2 ≠ c0 := hc0_ne_c2.symm
    have hc1_ne_c2 : c1 ≠ c2 := cellOfFace_ne _ _ _ _ _ (by decide)
    have hc2_ne_c1 : c2 ≠ c1 := hc1_ne_c2.symm
    have hη_eq : ηMor = sc.f.hom α := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
      rcases x with ⟨x, hx⟩
      have hx_decomp : x = x c01 • Finsupp.single c01 1 + x c12 • Finsupp.single c12 1 +
          x c02 • Finsupp.single c02 1 := by
        ext c
        rcases filledTriangle_edge_cases c with rfl | rfl | rfl
        · change x c01 = (x c01 • Finsupp.single c01 (1 : ℚ) +
            x c12 • Finsupp.single c12 1 + x c02 • Finsupp.single c02 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 1) c01
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hc01_ne_c12,
            Finsupp.single_eq_of_ne hc01_ne_c02]
          ring
        · change x c12 = (x c01 • Finsupp.single c01 (1 : ℚ) +
            x c12 • Finsupp.single c12 1 + x c02 • Finsupp.single c02 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 1) c12
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_of_ne hc12_ne_c01, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hc12_ne_c02]
          ring
        · change x c02 = (x c01 • Finsupp.single c01 (1 : ℚ) +
            x c12 • Finsupp.single c12 1 + x c02 • Finsupp.single c02 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 1) c02
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_of_ne hc02_ne_c01, Finsupp.single_eq_of_ne hc02_ne_c12,
            Finsupp.single_eq_same]
          ring
      have hx_sub : (⟨x, hx⟩ :
          faceSupportedChains filledTriangleComplex (hollowToFilledFiltration.subcomplex 1) ℚ 1) =
        x c01 • ⟨Finsupp.single c01 1, hmem01⟩ +
        x c12 • ⟨Finsupp.single c12 1, hmem12⟩ +
        x c02 • ⟨Finsupp.single c02 1, hmem02⟩ :=
        Subtype.ext hx_decomp
      let fLin : faceSupportedChains filledTriangleComplex
          (hollowToFilledFiltration.subcomplex 1) ℚ 1 →ₗ[ℚ] ℚ :=
        ULift.moduleEquiv.toLinearMap.comp (sc.f.hom α).hom
      change η ⟨x, hx⟩ = fLin ⟨x, hx⟩
      rw [hx_sub, map_add, map_add, map_smul, map_smul, map_smul,
        map_add, map_add, map_smul, map_smul, map_smul]
      have h01 : fLin ⟨Finsupp.single c01 1, hmem01⟩ =
          η ⟨Finsupp.single c01 1, hmem01⟩ := by
        change (α.hom ⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0
          (Finsupp.single c01 (1 : ℚ)), _⟩).down = _
        have hb01 : (⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0 (Finsupp.single c01 (1 : ℚ)),
            boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 0
              (Finsupp.single c01 1) hmem01⟩ :
            faceSupportedChains filledTriangleComplex
              (hollowToFilledFiltration.subcomplex 1) ℚ 0) =
          ⟨Finsupp.single c1 1 - Finsupp.single c0 1,
            filledTriangle_boundary_01 ▸
              boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 0
                (Finsupp.single c01 1) hmem01⟩ :=
          Subtype.ext filledTriangle_boundary_01
        rw [hb01]
        change (Finsupp.single c1 (1 : ℚ) - Finsupp.single c0 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 0) c1 *
          η ⟨Finsupp.single c01 1, hmem01⟩ +
          (Finsupp.single c1 (1 : ℚ) - Finsupp.single c0 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 0) c2 *
          η ⟨Finsupp.single c02 1, hmem02⟩ =
          η ⟨Finsupp.single c01 1, hmem01⟩
        simp only [Finsupp.sub_apply]
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hc1_ne_c0,
          Finsupp.single_eq_of_ne hc2_ne_c1, Finsupp.single_eq_of_ne hc2_ne_c0]
        ring
      have h02 : fLin ⟨Finsupp.single c02 1, hmem02⟩ =
          η ⟨Finsupp.single c02 1, hmem02⟩ := by
        change (α.hom ⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0
          (Finsupp.single c02 (1 : ℚ)), _⟩).down = _
        have hb02 : (⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0 (Finsupp.single c02 (1 : ℚ)),
            boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 0
              (Finsupp.single c02 1) hmem02⟩ :
            faceSupportedChains filledTriangleComplex
              (hollowToFilledFiltration.subcomplex 1) ℚ 0) =
          ⟨Finsupp.single c2 1 - Finsupp.single c0 1,
            filledTriangle_boundary_02 ▸
              boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 0
                (Finsupp.single c02 1) hmem02⟩ :=
          Subtype.ext filledTriangle_boundary_02
        rw [hb02]
        change (Finsupp.single c2 (1 : ℚ) - Finsupp.single c0 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 0) c1 *
          η ⟨Finsupp.single c01 1, hmem01⟩ +
          (Finsupp.single c2 (1 : ℚ) - Finsupp.single c0 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 0) c2 *
          η ⟨Finsupp.single c02 1, hmem02⟩ =
          η ⟨Finsupp.single c02 1, hmem02⟩
        simp only [Finsupp.sub_apply]
        rw [Finsupp.single_eq_of_ne hc1_ne_c2, Finsupp.single_eq_of_ne hc1_ne_c0,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hc2_ne_c0]
        ring
      have h12 : fLin ⟨Finsupp.single c12 1, hmem12⟩ =
          η ⟨Finsupp.single c12 1, hmem12⟩ := by
        change (α.hom ⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0
          (Finsupp.single c12 (1 : ℚ)), _⟩).down = _
        have hb12 : (⟨TauCeti.OrderedSimplicialChain.boundary ℚ 0 (Finsupp.single c12 (1 : ℚ)),
            boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 0
              (Finsupp.single c12 1) hmem12⟩ :
            faceSupportedChains filledTriangleComplex
              (hollowToFilledFiltration.subcomplex 1) ℚ 0) =
          ⟨Finsupp.single c2 1 - Finsupp.single c1 1,
            filledTriangle_boundary_12 ▸
              boundary_mapsTo_faceSupportedChains (hollowToFilledFiltration.closed 1) ℚ 0
                (Finsupp.single c12 1) hmem12⟩ :=
          Subtype.ext filledTriangle_boundary_12
        have hrel : η ⟨Finsupp.single c01 1, hmem01⟩ + η ⟨Finsupp.single c12 1, hmem12⟩ -
            η ⟨Finsupp.single c02 1, hmem02⟩ = 0 := by
          have hsplit : (⟨Finsupp.single c01 1 + Finsupp.single c12 1 - Finsupp.single c02 1,
              hmem_tri⟩ :
              faceSupportedChains filledTriangleComplex
                (hollowToFilledFiltration.subcomplex 1) ℚ 1) =
            ⟨Finsupp.single c01 1, hmem01⟩ + ⟨Finsupp.single c12 1, hmem12⟩ -
              ⟨Finsupp.single c02 1, hmem02⟩ :=
            Subtype.ext rfl
          rw [hsplit, map_sub, map_add] at htri
          exact htri
        rw [hb12]
        change (Finsupp.single c2 (1 : ℚ) - Finsupp.single c1 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 0) c1 *
          η ⟨Finsupp.single c01 1, hmem01⟩ +
          (Finsupp.single c2 (1 : ℚ) - Finsupp.single c1 1 :
            TauCeti.OrderedSimplicialChain filledTriangleComplex ℚ 0) c2 *
          η ⟨Finsupp.single c02 1, hmem02⟩ =
          η ⟨Finsupp.single c12 1, hmem12⟩
        simp only [Finsupp.sub_apply]
        rw [Finsupp.single_eq_of_ne hc1_ne_c2, Finsupp.single_eq_same,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hc2_ne_c1]
        linarith
      rw [h01, h12, h02]
    have hz_eq : z = sc.toCycles.hom α := by
      apply (ModuleCat.mono_iff_injective sc.iCycles).mp inferInstance
      change ηMor = (sc.toCycles ≫ sc.iCycles).hom α
      rw [ShortComplex.toCycles_i]
      exact hη_eq
    rw [hz_eq, ← ConcreteCategory.comp_apply, ShortComplex.toCycles_comp_homologyπ]
    rfl
  have hsub_sc : Subsingleton sc.homology := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨za, rfl⟩ := (ModuleCat.epi_iff_surjective sc.homologyπ).mp inferInstance a
    obtain ⟨zb, rfl⟩ := (ModuleCat.epi_iff_surjective sc.homologyπ).mp inferInstance b
    rw [hcycles_zero za, hcycles_zero zb]
  refine ⟨fun a b => ?_⟩
  let e := (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).toLinearEquiv
  apply e.injective
  exact @Subsingleton.elim _ hsub_sc (e a) (e b)

/-- Refutation of the covariant downward arrow direction drawn in Appendix C.3, Eq. 10
(`apx_algorithm.tex:125-148`): there exists no injective linear map
`H^1(S_0; ℚ) →ₗ[ℚ] H^1(S_1; ℚ)`, whereas the contravariant restriction pullback
`subcomplexCohomologyPullback : H^1(S_1; ℚ) ⟶ H^1(S_0; ℚ)` is canonical and has range `⊥`. -/
theorem hollowToFilled_no_injective_covariant_map :
    (¬ ∃ f :
      SubcomplexCohomology filledTriangleComplex (hollowToFilledFiltration.closed 0) ℚ 1 →ₗ[ℚ]
        SubcomplexCohomology filledTriangleComplex (hollowToFilledFiltration.closed 1) ℚ 1,
      Function.Injective f) ∧
    LinearMap.range
      (subcomplexCohomologyPullback filledTriangleComplex
        (hollowToFilledFiltration.closed 0) (hollowToFilledFiltration.closed 1)
        (hollowToFilledFiltration.mono (by decide : (0 : Fin 2) ≤ 1)) ℚ 1).hom = ⊥ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨x, y, hxy⟩ := @exists_pair_ne
      (SubcomplexCohomology filledTriangleComplex (hollowToFilledFiltration.closed 0) ℚ 1)
      hollowTriangle_cohomology_one_nontrivial
    exact hxy (hf (@Subsingleton.elim _ filledTriangle_cohomology_one_subsingleton (f x) (f y)))
  · refine eq_bot_iff.mpr ?_
    rintro _ ⟨z, rfl⟩
    rw [@Subsingleton.elim _ filledTriangle_cohomology_one_subsingleton z 0,
      map_zero, Submodule.mem_bot]

end AppendixC3ContravariantArrowWitness

end Papers.arxiv_2311_10156
