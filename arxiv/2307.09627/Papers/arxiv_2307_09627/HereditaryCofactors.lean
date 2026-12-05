module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maritza Sirvent, Tatyana Sorokina, Nelly
   Villamizar, Beihui Yuan, "Multivariate polynomial splines on generalized oranges",
   arXiv:2307.09627, https://arxiv.org/abs/2307.09627v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.CofactorCriterion
public import Papers.arxiv_2307_09627.CofactorsHilbert

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Hereditary Ridge Cofactor Factorization, Figure 1, and Eq. (1) Counterexample

This module formalizes three parts of Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, and
Beihui Yuan, *Multivariate polynomial splines on generalized oranges* (`arXiv:2307.09627v1`,
`oranges.tex`), proved under standard Lean axioms:

1. **Section 3 ridge-hyperplane alignment, cofactor factorization, and hereditary transfer**
   (`oranges.tex:438-525`): every `(k - 1)`-ridge of a medial-aligned `(k, i)`-orange `O`
   contains `hO.medialSimplex`, ridge affine functionals factor uniquely through `orangeProj`,
   `O.IsHereditary k ↔ halign.projectedOrange.IsHereditary i`, and Billera's smoothing cofactor
   criterion on `O` splits ridge jumps along `ℓ_π ∘ orangeProj`.
2. **Figure 1 (`orange1.pdf`) and skew companion**: we construct the
   4-tetrahedron `(3, 2)`-orange `fig1Orange` in `ℝ^3` with interior medial edge
   `{(0, 0, 0), (0, 0, 1)}` (`(0, 0, 1 / 2) ∈ interior fig1Orange.space`) and a distinct skew
   non-lifted companion `skewFig1Orange` having identical projected orange and `S^r_d` isomorphism.
3. **Counterexample to the literal printed subscript in Eq. (1)**
   (`\label{eq:main_result_formula}`, `oranges.tex:252`): on `twoTriangleOrange` (`k = 2, i = 1`),
   `dim S^0_0(O) = 1` whereas `dim S^0_1(C) = 3`, disproving the literal subscript `S^r_i(C)`.

## Main declarations

- `Papers.arxiv_2307_09627.IsOrange.medialSimplex_subset_inter_facets`,
  `Papers.arxiv_2307_09627.IsMedialAligned.ncard_projFace_inter_facets_eq_iff`,
  `Papers.arxiv_2307_09627.IsMedialAligned.exists_projected_ridge_affineMap`,
  `Papers.arxiv_2307_09627.IsMedialAligned.ridge_affineMap_factors_through_orangeProj`:
  ridge alignment and unique factorization through `orangeProj`.
- `Papers.arxiv_2307_09627.IsMedialAligned.isHereditary_iff_projectedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.mem_range_facetPolyLM_iff_projected_ridge_cofactor`:
  hereditary transfer across projection and projected smoothing cofactor criterion.
- `Papers.arxiv_2307_09627.bipyramid4Orange`, `Papers.arxiv_2307_09627.fig1Orange`,
  `Papers.arxiv_2307_09627.skewFig1Orange`,
  `Papers.arxiv_2307_09627.skewFig1Orange_splineSpace_equiv`:
  4-tetrahedron `(3, 2)`-orange witnesses inspired by Fig. 1 (`orange1.pdf`).
- `Papers.arxiv_2307_09627.twoTriangleOrange`,
  `Papers.arxiv_2307_09627.twoTriangleOrange_eq_main_result_formula_counterexample`:
  Figure 2 `(2, 1)`-orange and counterexample to Eq. (1)'s literal subscript `dim S^r_i(C)`.

## Source correspondence

- `\label{section:cofactor_on_oranges}` (`arXiv:2307.09627v1`, `oranges.tex:438-525`) —
  `IsOrange.medialSimplex_subset_inter_facets`,
  `IsMedialAligned.ncard_projFace_inter_facets_eq_iff`,
  `IsMedialAligned.exists_projected_ridge_affineMap`,
  `IsMedialAligned.ridge_affineMap_comp_orangeProj`,
  `IsMedialAligned.ridge_affineMap_factors_through_orangeProj`,
  `IsMedialAligned.isHereditary_iff_projectedOrange`,
  `IsMedialAligned.mem_range_facetPolyLM_iff_projected_ridge_cofactor`
- `\label{fig:fan}`, `\label{standard_orange}` (`orange1.pdf`, `oranges.tex:236-245, 528-540`) —
  `bipyramid4Orange`, `fig1Orange`, `mem_interior_space_fig1Orange`, `skewFig1Orange`,
  `skewFig1Orange_ne_fig1Orange`, `skewFig1Orange_splineSpace_equiv`
- `\label{eq:main_result_formula}` (`oranges.tex:252`) — `twoTriangleOrange`,
  `twoTriangleOrange_eq_main_result_formula_counterexample`

## Formalization Notes

In Eq. (1) (`arXiv:2307.09627v1`, `oranges.tex:252`), the summand prints `dim S^r_i(C)` instead of
`dim S^r_j(C)`; `twoTriangleOrange_eq_main_result_formula_counterexample` refutes the literal
printed expression at `k = 2, i = 1, r = 0, d = 0` (`1 ≠ 3`).
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex
open scoped Topology

/-! ### 1. Section 3 Ridge Alignment, Cofactor Factorization & Hereditary Transfer -/

section Section3Hereditary

private lemma affineMap_sub_eq_linear' {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ᵃ[ℝ] ℝ) (a b : E) : ℓ a - ℓ b = ℓ.linear (a - b) := by
  have h := ℓ.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h; linarith

private lemma affineMap_eq_zero_of_mem_affineSpan' {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {ℓ : E →ᵃ[ℝ] ℝ} (h0 : ∀ v ∈ s, ℓ v = 0) {x : E}
    (hx : x ∈ affineSpan ℝ s) : ℓ x = 0 := by
  let H : AffineSubspace ℝ E := ((⊥ : Submodule ℝ ℝ).toAffineSubspace).comap ℓ
  have hsub : s ⊆ (H : Set E) := fun v hv ↦ by
    change ℓ v ∈ (⊥ : Submodule ℝ ℝ).toAffineSubspace; simp [h0 v hv]
  simpa [H, AffineSubspace.mem_comap] using affineSpan_le.mpr hsub hx

private lemma isChain_map_of_mem {α β : Type*} (f : α → β) {R : α → α → Prop}
    {S : β → β → Prop} {l : List α} (hl : l.IsChain R)
    (hRS : ∀ a ∈ l, ∀ b ∈ l, R a b → S (f a) (f b)) : (l.map f).IsChain S := by
  rw [List.isChain_map]
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [List.isChain_cons_cons] at hl ⊢
      exact ⟨hRS a (by simp) b (by simp) hl.1, ih hl.2 fun x hx y hy ↦
        hRS x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

/-- Every pair of facets of a `(k, i)`-orange contains `hO.medialSimplex` in its intersection. -/
theorem IsOrange.medialSimplex_subset_inter_facets {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k i)
    {σ σ' : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.facets) (hσ' : σ' ∈ O.facets) :
    hO.medialSimplex ⊆ σ ∩ σ' :=
  Finset.subset_inter (hO.medialSimplex_subset_of_mem_facets hσ)
    (hO.medialSimplex_subset_of_mem_facets hσ')

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Set-cardinality (`ncard`) equivalence between `(k - 1)`-ridges of `O` and `(i - 1)`-ridges of
`halign.projectedOrange`. -/
theorem ncard_projFace_inter_facets_eq_iff (halign : IsMedialAligned hO)
    {σ σ' : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.facets) (hσ' : σ' ∈ O.facets) :
    ((projFace hO.le σ : Set (EuclideanSpace ℝ (Fin i))) ∩ (projFace hO.le σ' : Set _)).ncard =
      i ↔ ((σ : Set (EuclideanSpace ℝ (Fin k))) ∩ (σ' : Set _)).ncard = k := by
  rw [ncard_inter_eq_iff_card_inter_eq, ncard_inter_eq_iff_card_inter_eq]
  exact halign.card_projFace_inter_facets_eq_iff hσ hσ'

/-- Existence of a nontrivial affine functional on `ℝ^i` vanishing on an `(i - 1)`-ridge of
`halign.projectedOrange` (`1 ≤ i`). -/
theorem exists_projected_ridge_affineMap (halign : IsMedialAligned hO) (hi : 1 ≤ i)
    {ω ω' : halign.projectedOrange.facets}
    (hridge : ((ω.1 : Set (EuclideanSpace ℝ (Fin i))) ∩ (ω'.1 : Set _)).ncard = i) :
    ∃ ℓ_π : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ,
      ℓ_π.linear ≠ 0 ∧ ∀ u ∈ (ω.1 : Set _) ∩ (ω'.1 : Set _), ℓ_π u = 0 := by
  classical
  have hcard : (ω.1 ∩ ω'.1).card = i := by rwa [← Set.ncard_coe_finset, Finset.coe_inter]
  obtain ⟨ℓ_π, hne, h0⟩ := exists_ridge_affineMap hi finrank_euclideanSpace_fin
    ((halign.projectedOrange.indep ω.2.1).mono Finset.inter_subset_left) hcard
  exact ⟨ℓ_π, hne, fun u hu ↦ h0 u (Finset.mem_coe.mp (Finset.coe_inter ω.1 ω'.1 ▸ hu))⟩

/-- Lifting a nontrivial affine functional `ℓ_π : ℝ^i →ᵃ[ℝ] ℝ` vanishing on `ω ∩ ω'` along
`orangeProj hO.le` gives a nontrivial affine functional vanishing on `(facetsEquiv.symm ω) ∩
(facetsEquiv.symm ω')`. -/
theorem ridge_affineMap_comp_orangeProj (halign : IsMedialAligned hO)
    (ω ω' : halign.projectedOrange.facets) {ℓ_π : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ}
    (hℓne : ℓ_π.linear ≠ 0) (hℓ0 : ∀ u ∈ (ω.1 : Set _) ∩ (ω'.1 : Set _), ℓ_π u = 0) :
    let ℓ : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] ℝ :=
      ℓ_π.comp (orangeProj hO.le).toLinearMap.toAffineMap
    ℓ.linear ≠ 0 ∧ ∀ v ∈ ((halign.facetsEquiv.symm ω).1 : Set _) ∩
      ((halign.facetsEquiv.symm ω').1 : Set _), ℓ v = 0 := by
  refine ⟨fun h0 ↦ hℓne (LinearMap.ext fun u ↦ ?_), fun v hv ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := orangeProj_surjective hO.le u; exact LinearMap.congr_fun h0 x
  · refine hℓ0 (orangeProj hO.le v) ⟨?_, ?_⟩
    · rw [← halign.projFace_facetsEquiv_symm ω, coe_projFace]; exact ⟨v, hv.1, rfl⟩
    · rw [← halign.projFace_facetsEquiv_symm ω', coe_projFace]; exact ⟨v, hv.2, rfl⟩

/-- Any affine functional `ℓ : ℝ^k →ᵃ[ℝ] ℝ` vanishing on `σ ∩ σ'` vanishes on
`hO.medialSimplex` and factors uniquely as `ℓ = ℓ_π ∘ orangeProj hO.le` with `ℓ_π` vanishing on
`(facetsEquiv σ) ∩ (facetsEquiv σ')`. -/
theorem ridge_affineMap_factors_through_orangeProj (halign : IsMedialAligned hO)
    (σ σ' : O.facets) {ℓ : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] ℝ}
    (hℓ0 : ∀ v ∈ (σ.1 : Set _) ∩ (σ'.1 : Set _), ℓ v = 0) :
    (∀ z ∈ hO.medialSimplex, ℓ z = 0) ∧
      ∃! ℓ_π : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ,
        (∀ u ∈ ((halign.facetsEquiv σ).1 : Set _) ∩ ((halign.facetsEquiv σ').1 : Set _),
          ℓ_π u = 0) ∧
        ℓ = ℓ_π.comp (orangeProj hO.le).toLinearMap.toAffineMap := by
  have hmed : ∀ z ∈ hO.medialSimplex, ℓ z = 0 := fun z hz ↦
    hℓ0 z ⟨hO.medialSimplex_subset_of_mem_facets σ.2 hz,
      hO.medialSimplex_subset_of_mem_facets σ'.2 hz⟩
  have hker : ∀ w, orangeProj hO.le w = 0 → ℓ w = 0 := fun w hw ↦
    affineMap_eq_zero_of_mem_affineSpan' hmed
      (halign.affineSpan_medialSimplex_eq_ker_orangeProj ▸ LinearMap.mem_ker.mpr hw)
  let incl : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((orangeSplitEquiv hO.le).symm.toLinearMap.comp
      (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i))))).toAffineMap
  have heq_proj : ∀ x u, orangeProj hO.le x = u → ℓ x = ℓ (incl u) := fun x u hxu ↦ by
    have h0 := hker _ (by simp [incl, map_sub, hxu] : orangeProj hO.le (x - incl u) = 0)
    have h0' := hker 0 (map_zero _)
    have h1 := affineMap_sub_eq_linear' ℓ x (incl u)
    have h2 := affineMap_sub_eq_linear' ℓ (x - incl u) 0
    rw [sub_zero, h0, h0', sub_zero] at h2; linarith
  let ℓ_π : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ := ℓ.comp incl
  have hfactor : ℓ = ℓ_π.comp (orangeProj hO.le).toLinearMap.toAffineMap :=
    AffineMap.ext fun x ↦ heq_proj x _ rfl
  refine ⟨hmed, ⟨ℓ_π, ⟨fun u hu ↦ ?_, hfactor⟩, fun ℓ' ⟨_, hfac'⟩ ↦ ?_⟩⟩
  · have hu' : u ∈ projFace hO.le σ.1 ∩ projFace hO.le σ'.1 := by
      simpa only [Finset.mem_inter, Set.mem_inter_iff, Finset.mem_coe, coe_facetsEquiv_apply]
        using hu
    rw [halign.projFace_inter_of_medialSimplex_subset (O.facets_subset σ.2) (O.facets_subset σ'.2)
      (hO.medialSimplex_subset_of_mem_facets σ.2)
      (hO.medialSimplex_subset_of_mem_facets σ'.2)] at hu'
    obtain ⟨y, hy, hyu⟩ := mem_projFace_iff.mp hu'
    exact (heq_proj y u hyu).symm.trans (hℓ0 y (by simpa using hy))
  · ext u; obtain ⟨x, rfl⟩ := orangeProj_surjective hO.le u
    exact (congrArg (fun f : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] ℝ ↦ f x)
      (hfactor.symm.trans hfac')).symm

/-- A medial-aligned `(k, i)`-orange `O` is hereditary of dimension `k` if and only if its
projected `(i, i)`-orange `halign.projectedOrange` is hereditary of dimension `i`. -/
theorem isHereditary_iff_projectedOrange (halign : IsMedialAligned hO) :
    O.IsHereditary k ↔ halign.projectedOrange.IsHereditary i := by
  classical
  let C := halign.projectedOrange
  let lift : Finset (EuclideanSpace ℝ (Fin i)) → Finset (EuclideanSpace ℝ (Fin k)) := fun ω ↦
    if hω : ω ∈ C.facets then (halign.facetsEquiv.symm ⟨ω, hω⟩).1 else ∅
  have hlift_eq : ∀ {ω} (hω : ω ∈ C.facets), lift ω = (halign.facetsEquiv.symm ⟨ω, hω⟩).1 :=
    fun hω ↦ by dsimp only [lift]; split_ifs; rfl
  have hsub_lift : ∀ {η : Finset (EuclideanSpace ℝ (Fin k))} (hη : η ∈ O.faces)
      (ω : C.facets), projFace hO.le η ⊆ ω.1 → η ⊆ (halign.facetsEquiv.symm ω).1 :=
    fun hη ω hθω x hxη ↦ by
      by_cases hxτ : x ∈ hO.medialSimplex
      · exact halign.medialSimplex_subset_facetsEquiv_symm ω hxτ
      · have hxω : orangeProj hO.le x ∈ projFace hO.le (halign.facetsEquiv.symm ω).1 :=
          (halign.projFace_facetsEquiv_symm ω).symm ▸ hθω (mem_projFace_iff.mpr ⟨x, hxη, rfl⟩)
        obtain ⟨y, hy, hyx⟩ := mem_projFace_iff.mp hxω
        have hyτ : y ∉ hO.medialSimplex := fun hyτ ↦
          halign.zero_notMem_projFace_sdiff hη (mem_projFace_iff.mpr
            ⟨x, Finset.mem_sdiff.mpr ⟨hxη, hxτ⟩, hyx.symm.trans (halign.orangeProj_eq_zero hyτ)⟩)
        exact (halign.eq_of_mem_vertices_of_orangeProj_eq
          (O.down_closed hη (Finset.singleton_subset_iff.mpr hxη) (Finset.singleton_nonempty x))
          (O.down_closed (O.facets_subset (halign.facetsEquiv.symm ω).2)
            (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty y))
          hxτ hyτ hyx.symm) ▸ hy
  refine ⟨fun hO_hered ↦ isHereditary_iff.mpr fun θ hθ ω₁ hω₁ ω₂ hω₂ hθ₁ hθ₂ ↦ ?_,
    fun hC_hered ↦ isHereditary_iff.mpr fun η hη σ₁ hσ₁ σ₂ hσ₂ hη₁ hη₂ ↦ ?_⟩
  · obtain ⟨η, hη, rfl⟩ := halign.mem_projectedOrange_faces_iff.mp hθ
    obtain ⟨l, hl_head, hl_last, hl_mem, hl_chain⟩ := (isHereditary_iff.mp hO_hered) η hη
      (halign.facetsEquiv.symm ⟨ω₁, hω₁⟩).1 (halign.facetsEquiv.symm ⟨ω₁, hω₁⟩).2
      (halign.facetsEquiv.symm ⟨ω₂, hω₂⟩).1 (halign.facetsEquiv.symm ⟨ω₂, hω₂⟩).2
      (hsub_lift hη ⟨ω₁, hω₁⟩ hθ₁) (hsub_lift hη ⟨ω₂, hω₂⟩ hθ₂)
    refine ⟨l.map (projFace hO.le), ?_, ?_, fun τ hτ ↦ ?_, ?_⟩
    · rw [List.head?_map, hl_head, Option.map_some, halign.projFace_facetsEquiv_symm ⟨ω₁, hω₁⟩]
    · rw [List.getLast?_map, hl_last, Option.map_some, halign.projFace_facetsEquiv_symm ⟨ω₂, hω₂⟩]
    · obtain ⟨ρ, hρl, rfl⟩ := List.mem_map.mp hτ
      exact ⟨halign.projFace_mem_projectedOrange_facets (hl_mem ρ hρl).1,
        projFace_mono (hl_mem ρ hρl).2⟩
    · exact isChain_map_of_mem (projFace hO.le) hl_chain fun ρ₁ hρ₁ ρ₂ hρ₂ hc ↦
        (halign.ncard_projFace_inter_facets_eq_iff (hl_mem ρ₁ hρ₁).1
          (hl_mem ρ₂ hρ₂).1).mpr hc
  · obtain ⟨l, hl_head, hl_last, hl_mem, hl_chain⟩ := (isHereditary_iff.mp hC_hered)
      (projFace hO.le η) (halign.projFace_mem_projectedOrange_faces hη)
      (halign.facetsEquiv ⟨σ₁, hσ₁⟩).1 (halign.facetsEquiv ⟨σ₁, hσ₁⟩).2
      (halign.facetsEquiv ⟨σ₂, hσ₂⟩).1 (halign.facetsEquiv ⟨σ₂, hσ₂⟩).2
      (by rw [halign.coe_facetsEquiv_apply]; exact projFace_mono hη₁)
      (by rw [halign.coe_facetsEquiv_apply]; exact projFace_mono hη₂)
    refine ⟨l.map lift, ?_, ?_, fun σ hσ ↦ ?_, ?_⟩
    · rw [List.head?_map, hl_head, Option.map_some, hlift_eq (halign.facetsEquiv ⟨σ₁, hσ₁⟩).2]
      exact congrArg (some ∘ Subtype.val) (halign.facetsEquiv.symm_apply_apply ⟨σ₁, hσ₁⟩)
    · rw [List.getLast?_map, hl_last, Option.map_some, hlift_eq (halign.facetsEquiv ⟨σ₂, hσ₂⟩).2]
      exact congrArg (some ∘ Subtype.val) (halign.facetsEquiv.symm_apply_apply ⟨σ₂, hσ₂⟩)
    · obtain ⟨ω, hωl, rfl⟩ := List.mem_map.mp hσ
      rw [hlift_eq (hl_mem ω hωl).1]
      exact ⟨(halign.facetsEquiv.symm ⟨ω, (hl_mem ω hωl).1⟩).2,
        hsub_lift hη ⟨ω, (hl_mem ω hωl).1⟩ (hl_mem ω hωl).2⟩
    · exact isChain_map_of_mem lift hl_chain fun a ha b hb hc ↦ by
        have ha_f := (hl_mem a ha).1; have hb_f := (hl_mem b hb).1
        rw [hlift_eq ha_f, hlift_eq hb_f]
        have hiff := halign.ncard_projFace_inter_facets_eq_iff
          (halign.facetsEquiv.symm ⟨a, ha_f⟩).2 (halign.facetsEquiv.symm ⟨b, hb_f⟩).2
        rw [halign.projFace_facetsEquiv_symm ⟨a, ha_f⟩,
          halign.projFace_facetsEquiv_symm ⟨b, hb_f⟩] at hiff
        exact hiff.mp hc

/-- **Billera's Smoothing Cofactor Criterion on Hereditary Oranges** (`oranges.tex:480-525`):
when `1 ≤ i` and `halign.projectedOrange` is hereditary of dimension `i`, a facet polynomial family
`p` on `O` lies in `S^r_d(O)` iff across every `(i - 1)`-ridge `ω ∩ ω'` of `projectedOrange`, the
jump `p(π⁻¹ ω) - p(π⁻¹ ω')` is uniquely divisible by `(ℓ_π ∘ orangeProj hO.le)^{r + 1}`. -/
theorem mem_range_facetPolyLM_iff_projected_ridge_cofactor (halign : IsMedialAligned hO)
    (hi : 1 ≤ i) (hhered : halign.projectedOrange.IsHereditary i) (r d : ℕ)
    {p : O.facets → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin k)) d} :
    p ∈ LinearMap.range (O.facetPolyLM hO.isPure (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
      r d) ↔
      ∀ (ω ω' : halign.projectedOrange.facets),
        ((ω.1 : Set (EuclideanSpace ℝ (Fin i))) ∩ (ω'.1 : Set _)).ncard = i →
        ∀ ℓ_π : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ, ℓ_π.linear ≠ 0 →
          (∀ u ∈ (ω.1 : Set _) ∩ (ω'.1 : Set _), ℓ_π u = 0) →
          ∃! c : EuclideanSpace ℝ (Fin k) → ℝ,
            c ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin k)) (d - (r + 1)) ∧
            (d ≤ r → c = 0) ∧
            ∀ x : EuclideanSpace ℝ (Fin k),
              (p (halign.facetsEquiv.symm ω)).1 x - (p (halign.facetsEquiv.symm ω')).1 x =
                c x * (ℓ_π (orangeProj hO.le x)) ^ (r + 1) := by
  have hdim_k : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hk : 1 ≤ k := le_trans hi hO.le
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩ ω ω' hridge ℓ_π hℓne hℓ0
    have hridge_O : (((halign.facetsEquiv.symm ω).1 : Set (EuclideanSpace ℝ (Fin k))) ∩
        ((halign.facetsEquiv.symm ω').1 : Set _)).ncard = k := by
      rw [← halign.ncard_projFace_inter_facets_eq_iff (halign.facetsEquiv.symm ω).2
        (halign.facetsEquiv.symm ω').2, halign.projFace_facetsEquiv_symm ω,
        halign.projFace_facetsEquiv_symm ω']
      exact hridge
    obtain ⟨hcomp_ne, hcomp_0⟩ := halign.ridge_affineMap_comp_orangeProj ω ω' hℓne hℓ0
    obtain ⟨c, ⟨hc_mem, hc_zero, hc_eq⟩, hc_uniq⟩ := O.exists_ridge_cofactor_of_mem_splineSpace
      hO.isPure hdim_k hk f (halign.facetsEquiv.symm ω).2 (halign.facetsEquiv.symm ω').2
      hridge_O hcomp_ne hcomp_0
    have hcomp_eval : ∀ x : EuclideanSpace ℝ (Fin k),
        (ℓ_π.comp (orangeProj hO.le).toLinearMap.toAffineMap) x = ℓ_π (orangeProj hO.le x) :=
      fun _ ↦ rfl
    have hfac_ω : (⟨(halign.facetsEquiv.symm ω).1, (halign.facetsEquiv.symm ω).2⟩ :
        O.facets) = halign.facetsEquiv.symm ω := Subtype.coe_eta _ _
    have hfac_ω' : (⟨(halign.facetsEquiv.symm ω').1, (halign.facetsEquiv.symm ω').2⟩ :
        O.facets) = halign.facetsEquiv.symm ω' := Subtype.coe_eta _ _
    refine ⟨c, ⟨hc_mem, hc_zero, fun x ↦ ?_⟩, fun c' ⟨hc'm, hc'z, hc'e⟩ ↦ hc_uniq c' ⟨hc'm, hc'z,
      fun x ↦ ?_⟩⟩
    · have := hc_eq x; rw [hfac_ω, hfac_ω', hcomp_eval] at this
      simpa only [facetPolyLM_apply] using this
    · have := hc'e x; rw [hfac_ω, hfac_ω', hcomp_eval]; simpa only [facetPolyLM_apply] using this
  · rw [O.mem_range_facetPolyLM_iff_ridge_cofactor hO.faces_finite hO.isPure hdim_k
      (halign.isHereditary_iff_projectedOrange.mpr hhered) r d]
    intro σ σ' hridge ℓ hℓne hℓ0
    obtain ⟨_, ℓ_π, ⟨hℓπ_0, hℓ_fac⟩, _⟩ :=
      halign.ridge_affineMap_factors_through_orangeProj σ σ' hℓ0
    have hℓπ_ne : ℓ_π.linear ≠ 0 := fun h0 ↦ hℓne <| LinearMap.ext fun x ↦ by
      have hd := affineMap_sub_eq_linear' ℓ x 0
      have hd' := affineMap_sub_eq_linear' ℓ_π (orangeProj hO.le x) 0
      have hx0 : ℓ x = ℓ_π (orangeProj hO.le x) := by rw [hℓ_fac]; rfl
      have hz0 : ℓ 0 = ℓ_π 0 := by
        simpa [map_zero] using congrArg (fun f : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] ℝ ↦ f 0) hℓ_fac
      have hl0 : ℓ_π.linear (orangeProj hO.le x) = 0 := LinearMap.congr_fun h0 _
      rw [sub_zero] at hd hd'; change ℓ.linear x = 0; linarith
    have hridge_C : (((halign.facetsEquiv σ).1 : Set (EuclideanSpace ℝ (Fin i))) ∩
        ((halign.facetsEquiv σ').1 : Set _)).ncard = i := by
      simpa only [coe_facetsEquiv_apply] using
        (halign.ncard_projFace_inter_facets_eq_iff σ.2 σ'.2).mpr hridge
    obtain ⟨c, ⟨hc_mem, hc_zero, hc_eq⟩, _⟩ :=
      h (halign.facetsEquiv σ) (halign.facetsEquiv σ') hridge_C ℓ_π hℓπ_ne hℓπ_0
    have hℓx : ∀ x, ℓ x = ℓ_π (orangeProj hO.le x) := fun x ↦ by rw [hℓ_fac]; rfl
    refine ⟨c, hc_mem, hc_zero, fun x ↦ ?_⟩
    simpa only [halign.facetsEquiv.symm_apply_apply, hℓx] using hc_eq x

end IsMedialAligned
end Section3Hereditary

/-! ### 2. Figure 1 (`orange1.pdf`): Concrete `(3, 2)`-Oranges -/

section Figure1Orange

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private lemma eq_max_of_sub {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ∨ b = 0)
    (ht : a - b = t) : a = max t 0 ∧ b = max (-t) 0 := by
  rcases hz with rfl | rfl
  · rw [zero_sub] at ht; subst ht
    exact ⟨(max_eq_right (neg_nonpos.mpr hb)).symm, by simp [hb]⟩
  · rw [sub_zero] at ht; subst ht
    exact ⟨(max_eq_left ha).symm, (max_eq_right (neg_nonpos.mpr ha)).symm⟩

private lemma finset_sum_smul_coord {n : ℕ} (f : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n) :
    (∑ v ∈ f, w v • v) j = ∑ v ∈ f, w v * v j := by
  classical
  induction f using Finset.induction_on with
  | empty => simp
  | insert a f ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, ih]

private def med0 : E₃ := WithLp.toLp 2 ![0, 0, 0]
private def med1 : E₃ := WithLp.toLp 2 ![0, 0, 1]

private def eqVert (z : Fin 4 → ℝ) : Fin 4 → E₃
  | 0 => WithLp.toLp 2 ![1, 0, z 0]
  | 1 => WithLp.toLp 2 ![0, 1, z 1]
  | 2 => WithLp.toLp 2 ![-1, 0, z 2]
  | 3 => WithLp.toLp 2 ![0, -1, z 3]

private noncomputable def bipPts (z : Fin 4 → ℝ) (m : Fin 4) : Fin 4 → E₃
  | 0 => med0
  | 1 => med1
  | 2 => eqVert z m
  | 3 => eqVert z (m + 1)

private lemma med0_ne_med1 : med0 ≠ med1 := fun h ↦ by
  have := congrArg (fun v : E₃ ↦ v 2) h; simp [med0, med1] at this

private lemma med_ne_eqVert (z : Fin 4 → ℝ) (m : Fin 4) :
    med0 ≠ eqVert z m ∧ med1 ≠ eqVert z m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (have h0 := congrArg (fun v : E₃ ↦ v 0) h; have h1 := congrArg (fun v : E₃ ↦ v 1) h;
     fin_cases m <;> simp [med0, med1, eqVert] at h0 h1)

private lemma eqVert_inj (z : Fin 4 → ℝ) : Function.Injective (eqVert z) := fun a b h ↦ by
  have h0 := congrArg (fun v : E₃ ↦ v 0) h; have h1 := congrArg (fun v : E₃ ↦ v 1) h
  fin_cases a <;> fin_cases b <;> simp [eqVert] at h0 h1 ⊢ <;> norm_num at *

private lemma bipPts_injective (z : Fin 4 → ℝ) (m : Fin 4) : Function.Injective (bipPts z m) :=
  fun a b h ↦ by
    have h0 := congrArg (fun x : E₃ ↦ x 0) h; have h1 := congrArg (fun x : E₃ ↦ x 1) h
    have h2 := congrArg (fun x : E₃ ↦ x 2) h
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [bipPts, med0, med1, eqVert] at h0 h1 h2 ⊢

private lemma affineIndependent_bipPts (z : Fin 4 → ℝ) (m : Fin 4) :
    AffineIndependent ℝ (bipPts z m) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (bipPts z m) 0]
  let e : Fin 3 ≃ {i : Fin 4 // i ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  rw [← linearIndependent_equiv e]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun x : E₃ ↦ x 0) hg; have h1 := congrArg (fun x : E₃ ↦ x 1) hg
  have h2 := congrArg (fun x : E₃ ↦ x 2) hg; rw [Fin.sum_univ_three] at h0 h1 h2
  have hg2 : g 2 = 0 := by
    fin_cases m <;>
      simp [e, bipPts, med0, med1, eqVert, vsub_eq_sub, PiLp.smul_apply] at h0 h1 ⊢ <;> linarith
  have hg1 : g 1 = 0 := by
    fin_cases m <;>
      simp [e, bipPts, med0, med1, eqVert, vsub_eq_sub, PiLp.smul_apply, hg2] at h0 h1 ⊢ <;>
      linarith
  have hg0 : g 0 = 0 := by
    fin_cases m <;>
      simp [e, bipPts, med0, med1, eqVert, vsub_eq_sub, PiLp.smul_apply, hg1, hg2] at h2 ⊢ <;>
      linarith
  fin_cases j <;> assumption

private noncomputable def bipFacet (z : Fin 4 → ℝ) (m : Fin 4) : Finset E₃ :=
  Finset.univ.map ⟨bipPts z m, bipPts_injective z m⟩

private lemma mem_bipFacet_iff (z : Fin 4 → ℝ) (m : Fin 4) {v : E₃} :
    v ∈ bipFacet z m ↔ v = med0 ∨ v = med1 ∨ v = eqVert z m ∨ v = eqVert z (m + 1) := by
  simp only [bipFacet, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [bipPts], ?_⟩
  rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma bipFacet_inter_add_two (z : Fin 4 → ℝ) (m : Fin 4) :
    bipFacet z m ∩ bipFacet z (m + 2) = {med0, med1} := by
  ext v; simp only [Finset.mem_inter, mem_bipFacet_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, Or.inl e⟩)
    (fun e ↦ ⟨Or.inr (Or.inl e), Or.inr (Or.inl e)⟩)⟩
  rcases hL with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases hR with h | h | h | h
    · exact absurd h.symm (med_ne_eqVert z _).1
    · exact absurd h.symm (med_ne_eqVert z _).2
    · exact absurd (eqVert_inj z h) (by fin_cases m <;> decide)
    · exact absurd (eqVert_inj z h) (by fin_cases m <;> decide)
  · rcases hR with h | h | h | h
    · exact absurd h.symm (med_ne_eqVert z _).1
    · exact absurd h.symm (med_ne_eqVert z _).2
    · exact absurd (eqVert_inj z h) (by fin_cases m <;> decide)
    · exact absurd (eqVert_inj z h) (by fin_cases m <;> decide)

private lemma bipFacet_inter_succ (z : Fin 4 → ℝ) (m : Fin 4) :
    bipFacet z m ∩ bipFacet z (m + 1) = {med0, med1, eqVert z (m + 1)} := by
  ext v; simp only [Finset.mem_inter, mem_bipFacet_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hL with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hR with h | h | h | h
      · exact absurd h.symm (med_ne_eqVert z _).1
      · exact absurd h.symm (med_ne_eqVert z _).2
      · exact absurd (eqVert_inj z h) (by fin_cases m <;> decide)
      · exact absurd (eqVert_inj z h) (by fin_cases m <;> decide)
    · exact Or.inr (Or.inr rfl)
  · rcases h with rfl | rfl | rfl
    exacts [⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩,
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩]

private lemma bip_inter_subset (z : Fin 4 → ℝ) {s t : Finset E₃}
    (hs : ∃ m, s ⊆ bipFacet z m) (ht : ∃ n, t ⊆ bipFacet z n) :
    convexHull ℝ (s : Set E₃) ∩ convexHull ℝ (t : Set E₃) ⊆
      convexHull ℝ ((s : Set E₃) ∩ (t : Set E₃)) := by
  classical
  obtain ⟨m, hsm⟩ := hs; obtain ⟨n, htn⟩ := ht; intro x ⟨hxs, hxt⟩
  let eqC : Fin 4 → ℝ := ![max (x 0) 0, max (x 1) 0, max (-x 0) 0, max (-x 1) 0]
  let c1 : ℝ := x 2 - (z 0 * eqC 0 + z 1 * eqC 1 + z 2 * eqC 2 + z 3 * eqC 3)
  let c0 : ℝ := 1 - c1 - (eqC 0 + eqC 1 + eqC 2 + eqC 3)
  have extract : ∀ {u : Finset E₃} {k : Fin 4}, u ⊆ bipFacet z k → x ∈ convexHull ℝ (u : Set E₃) →
      ∃ w : E₃ → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v ∉ u, w v = 0) ∧
        (∑ v ∈ u, w v = 1) ∧ (∑ v ∈ u, w v • v = x) ∧
        w med0 = c0 ∧ w med1 = c1 ∧ ∀ i : Fin 4, w (eqVert z i) = eqC i := by
    intro u k huk hxu
    obtain ⟨w0, hw0_nn, hw0_sum, hw0_eq⟩ := Finset.mem_convexHull'.mp hxu
    let w : E₃ → ℝ := fun v ↦ if v ∈ u then w0 v else 0
    have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ by
      dsimp only [w]; split_ifs with hv
      · exact hw0_nn v hv
      · exact le_rfl
    have hw_out : ∀ v ∉ u, w v = 0 := fun v hv ↦ by simp [w, hv]
    have hw_sum : ∑ v ∈ u, w v = 1 := by simpa [w] using hw0_sum
    have hw_eq : ∑ v ∈ u, w v • v = x := by simpa [w] using hw0_eq
    have hnot : ∀ i : Fin 4, i ≠ k → i ≠ k + 1 → w (eqVert z i) = 0 := fun i h1 h2 ↦
      hw_out _ fun hmem ↦ by
        rcases (mem_bipFacet_iff z k).mp (huk hmem) with h | h | h | h
        exacts [(med_ne_eqVert z i).1 h.symm, (med_ne_eqVert z i).2 h.symm,
          h1 (eqVert_inj z h), h2 (eqVert_inj z h)]
    have hsum_eq : ∑ v ∈ bipFacet z k, w v = 1 :=
      (Finset.sum_subset huk fun v _ hvu ↦ hw_out v hvu).symm.trans hw_sum
    have hcoord : ∀ j : Fin 3, ∑ v ∈ bipFacet z k, w v * v j = x j := fun j ↦ by
      have h1 : ∑ v ∈ bipFacet z k, w v • v = ∑ v ∈ u, w v • v :=
        (Finset.sum_subset huk fun v _ hvu ↦ by rw [hw_out v hvu, zero_smul]).symm
      rw [← finset_sum_smul_coord, h1, hw_eq]
    have h02 : w (eqVert z 0) = 0 ∨ w (eqVert z 2) = 0 := by
      fin_cases k <;> [right; left; left; right] <;> exact hnot _ (by decide) (by decide)
    have h13 : w (eqVert z 1) = 0 ∨ w (eqVert z 3) = 0 := by
      fin_cases k <;> [right; right; left; left] <;> exact hnot _ (by decide) (by decide)
    have hx0 := hcoord 0; have hx1 := hcoord 1; have hx2 := hcoord 2
    rw [bipFacet, Finset.sum_map, Fin.sum_univ_four] at hsum_eq hx0 hx1 hx2
    have hlin : w (eqVert z 0) - w (eqVert z 2) = x 0 ∧ w (eqVert z 1) - w (eqVert z 3) = x 1 ∧
        w med1 + (w (eqVert z 0) * z 0 + w (eqVert z 1) * z 1 +
          w (eqVert z 2) * z 2 + w (eqVert z 3) * z 3) = x 2 ∧
        w med0 + w med1 + (w (eqVert z 0) + w (eqVert z 1) +
          w (eqVert z 2) + w (eqVert z 3)) = 1 := by
      fin_cases k
      · have hA := hnot 2 (by decide) (by decide); have hB := hnot 3 (by decide) (by decide)
        simp only [Function.Embedding.coeFn_mk, bipPts] at hsum_eq hx0 hx1 hx2
        change w med0 * 0 + w med1 * 0 + w (eqVert z 0) * 1 + w (eqVert z 1) * 0 = _ at hx0
        change w med0 * 0 + w med1 * 0 + w (eqVert z 0) * 0 + w (eqVert z 1) * 1 = _ at hx1
        change w med0 * 0 + w med1 * 1 + w (eqVert z 0) * z 0 + w (eqVert z 1) * z 1 = _ at hx2
        change w med0 + w med1 + w (eqVert z 0) + w (eqVert z 1) = 1 at hsum_eq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try rw [hA]); (try rw [hB]); linarith)
      · have hA := hnot 3 (by decide) (by decide); have hB := hnot 0 (by decide) (by decide)
        simp only [Function.Embedding.coeFn_mk, bipPts] at hsum_eq hx0 hx1 hx2
        change w med0 * 0 + w med1 * 0 + w (eqVert z 1) * 0 + w (eqVert z 2) * (-1) = _ at hx0
        change w med0 * 0 + w med1 * 0 + w (eqVert z 1) * 1 + w (eqVert z 2) * 0 = _ at hx1
        change w med0 * 0 + w med1 * 1 + w (eqVert z 1) * z 1 + w (eqVert z 2) * z 2 = _ at hx2
        change w med0 + w med1 + w (eqVert z 1) + w (eqVert z 2) = 1 at hsum_eq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try rw [hA]); (try rw [hB]); linarith)
      · have hA := hnot 0 (by decide) (by decide); have hB := hnot 1 (by decide) (by decide)
        simp only [Function.Embedding.coeFn_mk, bipPts] at hsum_eq hx0 hx1 hx2
        change w med0 * 0 + w med1 * 0 + w (eqVert z 2) * (-1) + w (eqVert z 3) * 0 = _ at hx0
        change w med0 * 0 + w med1 * 0 + w (eqVert z 2) * 0 + w (eqVert z 3) * (-1) = _ at hx1
        change w med0 * 0 + w med1 * 1 + w (eqVert z 2) * z 2 + w (eqVert z 3) * z 3 = _ at hx2
        change w med0 + w med1 + w (eqVert z 2) + w (eqVert z 3) = 1 at hsum_eq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try rw [hA]); (try rw [hB]); linarith)
      · have hA := hnot 1 (by decide) (by decide); have hB := hnot 2 (by decide) (by decide)
        simp only [Function.Embedding.coeFn_mk, bipPts] at hsum_eq hx0 hx1 hx2
        change w med0 * 0 + w med1 * 0 + w (eqVert z 3) * 0 + w (eqVert z 0) * 1 = _ at hx0
        change w med0 * 0 + w med1 * 0 + w (eqVert z 3) * (-1) + w (eqVert z 0) * 0 = _ at hx1
        change w med0 * 0 + w med1 * 1 + w (eqVert z 3) * z 3 + w (eqVert z 0) * z 0 = _ at hx2
        change w med0 + w med1 + w (eqVert z 3) + w (eqVert z 0) = 1 at hsum_eq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try rw [hA]); (try rw [hB]); linarith)
    obtain ⟨hw0, hw2⟩ := eq_max_of_sub (hw_nn _) (hw_nn _) h02 hlin.1
    obtain ⟨hw1, hw3⟩ := eq_max_of_sub (hw_nn _) (hw_nn _) h13 hlin.2.1
    have hweq : ∀ i : Fin 4, w (eqVert z i) = eqC i := fun i ↦ by
      fin_cases i <;> simp [eqC, hw0, hw1, hw2, hw3]
    have hwm1 : w med1 = c1 := by
      simp only [c1, ← hweq]; linear_combination hlin.2.2.1
    have hwm0 : w med0 = c0 := by simp only [c0, ← hweq, ← hwm1]; linarith [hlin.2.2.2]
    exact ⟨w, hw_nn, hw_out, hw_sum, hw_eq, hwm0, hwm1, hweq⟩
  obtain ⟨w₁, hw₁_nn, _, hw₁_sum, hw₁_eq, hw₁_m0, hw₁_m1, hw₁_eqv⟩ := extract hsm hxs
  obtain ⟨w₂, _, hw₂_out, _, _, hw₂_m0, hw₂_m1, hw₂_eqv⟩ := extract htn hxt
  have hkill : ∀ v ∈ s, v ∉ s ∩ t → w₁ v = 0 := fun v hvs hnst ↦ by
    have hvt : v ∉ t := fun hvt ↦ hnst (Finset.mem_inter.mpr ⟨hvs, hvt⟩)
    have h12 : w₁ v = w₂ v := by
      rcases (mem_bipFacet_iff z m).mp (hsm hvs) with rfl | rfl | rfl | rfl
      exacts [hw₁_m0.trans hw₂_m0.symm, hw₁_m1.trans hw₂_m1.symm,
        (hw₁_eqv m).trans (hw₂_eqv m).symm, (hw₁_eqv (m + 1)).trans (hw₂_eqv (m + 1)).symm]
    exact h12.trans (hw₂_out v hvt)
  rw [← Finset.coe_inter, Finset.mem_convexHull']
  refine ⟨w₁, fun v _ ↦ hw₁_nn v, ?_, ?_⟩
  · rw [← hw₁_sum]; exact Finset.sum_subset Finset.inter_subset_left hkill
  · rw [← hw₁_eq]; exact Finset.sum_subset Finset.inter_subset_left
      fun v hvs hnst ↦ by rw [hkill v hvs hnst, zero_smul]

/-- Parametric 4-tetrahedron bipyramidal `(3, 2)`-orange in `ℝ³` with medial edge
`{(0, 0, 0), (0, 0, 1)}` and equatorial vertices `(1, 0, z 0)`, `(0, 1, z 1)`, `(-1, 0, z 2)`,
`(0, -1, z 3)`. -/
noncomputable def bipyramid4Orange (z : Fin 4 → ℝ) : Geometry.SimplicialComplex ℝ E₃ where
  faces := {s : Finset E₃ | s.Nonempty ∧ ∃ m : Fin 4, s ⊆ bipFacet z m}
  isRelLowerSet_faces := fun _ ⟨hne, m, hm⟩ ↦ ⟨hne, fun _ hts ht ↦ ⟨ht, m, hts.trans hm⟩⟩
  indep := fun ⟨_, m, hm⟩ ↦ ((affineIndependent_bipPts z m).range.mono (by simp [bipFacet])).mono hm
  inter_subset_convexHull := fun ⟨_, hs⟩ ⟨_, ht⟩ ↦ bip_inter_subset z hs ht

private lemma bipFacet_mem_facets (z : Fin 4 → ℝ) (m : Fin 4) :
    bipFacet z m ∈ (bipyramid4Orange z).facets := by
  rw [mem_facets]
  refine ⟨⟨⟨med0, (mem_bipFacet_iff z m).mpr (Or.inl rfl)⟩, m, Finset.Subset.rfl⟩,
    fun t ⟨_, n, htn⟩ hmt ↦ Finset.eq_of_subset_of_card_le hmt ?_⟩
  simpa [bipFacet] using Finset.card_le_card htn

private lemma facets_bipyramid4Orange (z : Fin 4 → ℝ) :
    (bipyramid4Orange z).facets = Set.range (bipFacet z) := by
  ext s; refine ⟨fun ⟨hs, hmax⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, m, hm⟩ := hs; exact ⟨m, (hmax (bipFacet_mem_facets z m).1 hm).symm⟩
  · rintro ⟨m, rfl⟩; exact bipFacet_mem_facets z m

/-- Every `bipyramid4Orange z` is a `(3, 2)`-orange with medial simplex `{(0, 0, 0), (0, 0, 1)}`. -/
theorem isOrange_bipyramid4Orange (z : Fin 4 → ℝ) : IsOrange (bipyramid4Orange z) 3 2 := by
  classical
  have hfin : (bipyramid4Orange z).faces.Finite :=
    ((Finset.univ : Finset (Fin 4)).finite_toSet.biUnion
      fun m _ ↦ (bipFacet z m).powerset.finite_toSet).subset fun s ⟨_, m, hm⟩ ↦
        Set.mem_iUnion₂.mpr ⟨m, Finset.mem_univ m, Finset.mem_powerset.mpr hm⟩
  have hpure : (bipyramid4Orange z).toPreAbstractSimplicialComplex.IsPure 3 := by
    rw [PreAbstractSimplicialComplex.isPure_iff]; rintro s ⟨_, m, hm⟩
    exact ⟨bipFacet z m, (bipFacet_mem_facets z m).1, hm, by simp [bipFacet]⟩
  have hτ_sub : ∀ m : Fin 4, ({med0, med1} : Finset E₃) ⊆ bipFacet z m := fun m x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [(mem_bipFacet_iff z m).mpr (Or.inl rfl),
      (Finset.mem_singleton.mp hx) ▸ (mem_bipFacet_iff z m).mpr (Or.inr (Or.inl rfl))]
  refine isOrange_iff.mpr ⟨by omega, hfin, hpure,
    ⟨{med0, med1}, ⟨⟨⟨med0, by simp⟩, 0, hτ_sub 0⟩, Finset.card_pair med0_ne_med1, fun σ hσ ↦ by
      rw [facets_bipyramid4Orange] at hσ; obtain ⟨m, rfl⟩ := hσ; exact hτ_sub m⟩,
    fun τ' ⟨_, hcard', hsub'⟩ ↦ ?_⟩⟩
  have hsub02 : τ' ⊆ bipFacet z 0 ∩ bipFacet z (0 + 2) := Finset.subset_inter
    (hsub' _ (bipFacet_mem_facets z 0)) (hsub' _ (bipFacet_mem_facets z 2))
  rw [bipFacet_inter_add_two z 0] at hsub02
  exact Finset.eq_of_subset_of_card_le hsub02 (by rw [Finset.card_pair med0_ne_med1]; omega)

/-- The medial simplex of `bipyramid4Orange z` is `{(0, 0, 0), (0, 0, 1)}`. -/
theorem medialSimplex_bipyramid4Orange (z : Fin 4 → ℝ) :
    (isOrange_bipyramid4Orange z).medialSimplex =
      {WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 0, 1]} := by
  have hsub : ∀ m : Fin 4, ({med0, med1} : Finset E₃) ⊆ bipFacet z m := fun m x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [(mem_bipFacet_iff z m).mpr (Or.inl rfl),
      (Finset.mem_singleton.mp hx) ▸ (mem_bipFacet_iff z m).mpr (Or.inr (Or.inl rfl))]
  refine ((isOrange_bipyramid4Orange z).eq_medialSimplex_of_subset_facets
    ⟨⟨med0, by simp⟩, 0, hsub 0⟩ (Finset.card_pair med0_ne_med1) fun σ hσ ↦ by
      rw [facets_bipyramid4Orange] at hσ; obtain ⟨m, rfl⟩ := hσ; exact hsub m).symm

/-- Every `bipyramid4Orange z` is medial-aligned. -/
theorem isMedialAligned_bipyramid4Orange (z : Fin 4 → ℝ) :
    IsMedialAligned (isOrange_bipyramid4Orange z) := isMedialAligned_iff.mpr fun w hw ↦ by
  rw [medialSimplex_bipyramid4Orange] at hw; rcases Finset.mem_insert.mp hw with rfl | hw
  · ext j; fin_cases j <;> simp
  · rw [Finset.mem_singleton.mp hw]; ext j; fin_cases j <;> simp

private lemma projFace_bipFacet (z : Fin 4 → ℝ) (m : Fin 4) :
    projFace (isOrange_bipyramid4Orange z).le (bipFacet z m) =
      projFace (isOrange_bipyramid4Orange 0).le (bipFacet 0 m) := by
  have hproj_v : ∀ i : Fin 4,
      orangeProj (isOrange_bipyramid4Orange z).le (eqVert z i) =
      orangeProj (isOrange_bipyramid4Orange 0).le (eqVert 0 i) := fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;> simp [eqVert]
  ext u; simp only [mem_projFace_iff, mem_bipFacet_iff]; constructor
  · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
    exacts [⟨med0, Or.inl rfl, rfl⟩, ⟨med1, Or.inr (Or.inl rfl), rfl⟩,
      ⟨eqVert 0 m, Or.inr (Or.inr (Or.inl rfl)), (hproj_v m).symm⟩,
      ⟨eqVert 0 (m + 1), Or.inr (Or.inr (Or.inr rfl)), (hproj_v (m + 1)).symm⟩]
  · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
    exacts [⟨med0, Or.inl rfl, rfl⟩, ⟨med1, Or.inr (Or.inl rfl), rfl⟩,
      ⟨eqVert z m, Or.inr (Or.inr (Or.inl rfl)), hproj_v m⟩,
      ⟨eqVert z (m + 1), Or.inr (Or.inr (Or.inr rfl)), hproj_v (m + 1)⟩]

/-- All `bipyramid4Orange z` project to the same `(2, 2)`-orange in `ℝ²`. -/
theorem projectedOrange_bipyramid4Orange_eq (z : Fin 4 → ℝ) :
    (isMedialAligned_bipyramid4Orange z).projectedOrange =
      (isMedialAligned_bipyramid4Orange 0).projectedOrange := by
  ext ω
  rw [(isMedialAligned_bipyramid4Orange z).mem_projectedOrange_faces_iff,
    (isMedialAligned_bipyramid4Orange 0).mem_projectedOrange_faces_iff]
  have dir : ∀ (z₁ z₂ : Fin 4 → ℝ),
      (∀ m, projFace (isOrange_bipyramid4Orange z₁).le (bipFacet z₁ m) =
        projFace (isOrange_bipyramid4Orange z₂).le (bipFacet z₂ m)) →
      ∀ {ω}, (∃ σ ∈ (bipyramid4Orange z₁).faces,
        projFace (isOrange_bipyramid4Orange z₁).le σ = ω) →
        ∃ σ' ∈ (bipyramid4Orange z₂).faces,
          projFace (isOrange_bipyramid4Orange z₂).le σ' = ω := by
    rintro z₁ z₂ hpf ω ⟨σ, ⟨hne, m, hm⟩, rfl⟩
    obtain ⟨σ', hσ', hproj⟩ := Finset.subset_image_iff.mp
      (by rw [← projFace_def, ← hpf m]; exact projFace_mono hm :
        projFace (isOrange_bipyramid4Orange z₁).le σ ⊆
          Finset.image (orangeProj (isOrange_bipyramid4Orange z₂).le) (bipFacet z₂ m))
    have hproj' : projFace (isOrange_bipyramid4Orange z₂).le σ' =
        projFace (isOrange_bipyramid4Orange z₁).le σ := by rw [projFace_def]; exact hproj
    have hne' : σ'.Nonempty := by
      have him : (projFace (isOrange_bipyramid4Orange z₂).le σ').Nonempty := by
        rw [hproj']
        exact (projFace_nonempty_iff (hik := (isOrange_bipyramid4Orange z₁).le)).mpr hne
      exact (projFace_nonempty_iff (hik := (isOrange_bipyramid4Orange z₂).le)).mp him
    exact ⟨σ', ⟨hne', m, hσ'⟩, hproj'⟩
  exact ⟨dir z 0 (projFace_bipFacet z), dir 0 z fun m ↦ (projFace_bipFacet z m).symm⟩

/-- Every `bipyramid4Orange z` is hereditary of dimension `3`. -/
theorem isHereditary_bipyramid4Orange (z : Fin 4 → ℝ) :
    (bipyramid4Orange z).IsHereditary 3 := by
  classical
  rw [isHereditary_iff]; intro η _ σ₁ hσ₁ σ₂ hσ₂ hη₁ hη₂
  rw [facets_bipyramid4Orange] at hσ₁ hσ₂
  obtain ⟨m₁, rfl⟩ := hσ₁; obtain ⟨m₂, rfl⟩ := hσ₂
  have hadj : ∀ m : Fin 4,
      ((bipFacet z m : Set E₃) ∩ (bipFacet z (m + 1) : Set E₃)).ncard = 3 := fun m ↦ by
    rw [ncard_inter_eq_iff_card_inter_eq, bipFacet_inter_succ]
    have hne : med0 ∉ ({med1, eqVert z (m + 1)} : Finset E₃) := fun h ↦ by
      rcases Finset.mem_insert.mp h with h | h
      exacts [med0_ne_med1 h, (med_ne_eqVert z (m + 1)).1 (Finset.mem_singleton.mp h)]
    rw [Finset.card_insert_of_notMem hne, Finset.card_pair (med_ne_eqVert z (m + 1)).2]
  by_cases h0 : m₂ = m₁
  · subst h0; exact ⟨[bipFacet z m₂], rfl, rfl, fun τ h ↦ (List.mem_singleton.mp h) ▸
      ⟨bipFacet_mem_facets z m₂, hη₁⟩, List.isChain_singleton _⟩
  · by_cases h1 : m₂ = m₁ + 1
    · subst h1; exact ⟨[bipFacet z m₁, bipFacet z (m₁ + 1)], rfl, rfl, fun τ h ↦ by
        rcases List.mem_cons.mp h with rfl | h
        exacts [⟨bipFacet_mem_facets z m₁, hη₁⟩,
          (List.mem_singleton.mp h) ▸ ⟨bipFacet_mem_facets z (m₁ + 1), hη₂⟩],
        List.isChain_cons_cons.mpr ⟨hadj m₁, List.isChain_singleton _⟩⟩
    · by_cases h3 : m₁ = m₂ + 1
      · subst h3; exact ⟨[bipFacet z (m₂ + 1), bipFacet z m₂], rfl, rfl, fun τ h ↦ by
          rcases List.mem_cons.mp h with rfl | h
          exacts [⟨bipFacet_mem_facets z (m₂ + 1), hη₁⟩,
            (List.mem_singleton.mp h) ▸ ⟨bipFacet_mem_facets z m₂, hη₂⟩],
          List.isChain_cons_cons.mpr ⟨by rw [Set.inter_comm]; exact hadj m₂,
            List.isChain_singleton _⟩⟩
      · have h2 : m₂ = m₁ + 2 := by fin_cases m₁ <;> fin_cases m₂ <;> simp_all
        subst h2
        have hmed : η ⊆ {med0, med1} :=
          bipFacet_inter_add_two z m₁ ▸ Finset.subset_inter hη₁ hη₂
        have hsub : ∀ k, {med0, med1} ⊆ bipFacet z k := fun k v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv
          exacts [(mem_bipFacet_iff z k).mpr (Or.inl rfl),
            (Finset.mem_singleton.mp hv) ▸ (mem_bipFacet_iff z k).mpr (Or.inr (Or.inl rfl))]
        exact ⟨[bipFacet z m₁, bipFacet z (m₁ + 1), bipFacet z (m₁ + 2)], rfl, rfl, fun τ h ↦ by
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨bipFacet_mem_facets z m₁, hmed.trans (hsub m₁)⟩
          · rcases List.mem_cons.mp h with rfl | h
            exacts [⟨bipFacet_mem_facets z (m₁ + 1), hmed.trans (hsub (m₁ + 1))⟩,
              (List.mem_singleton.mp h) ▸ ⟨bipFacet_mem_facets z (m₁ + 2), hmed.trans (hsub _)⟩],
          List.isChain_cons_cons.mpr ⟨hadj m₁, List.isChain_cons_cons.mpr
            ⟨by simpa only [add_assoc, show (1 : Fin 4) + 1 = 2 from rfl] using hadj (m₁ + 1),
              List.isChain_singleton _⟩⟩⟩

/-- Figure 1 (`orange1.pdf`): flat equatorial `(3, 2)`-orange with 4
tetrahedra around the interior medial edge `{(0, 0, 0), (0, 0, 1)}`. -/
noncomputable def fig1Orange : Geometry.SimplicialComplex ℝ E₃ := bipyramid4Orange 0

/-- `IsOrange fig1Orange 3 2`. -/
theorem isOrange_fig1Orange : IsOrange fig1Orange 3 2 := isOrange_bipyramid4Orange 0

/-- The medial simplex of `fig1Orange` is `{(0, 0, 0), (0, 0, 1)}`. -/
theorem medialSimplex_fig1Orange :
    isOrange_fig1Orange.medialSimplex =
      {WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 0, 1]} :=
  medialSimplex_bipyramid4Orange 0

/-- `fig1Orange` is medial-aligned. -/
theorem isMedialAligned_fig1Orange : IsMedialAligned isOrange_fig1Orange :=
  isMedialAligned_bipyramid4Orange 0

/-- The origin `0` belongs to the medial simplex of `fig1Orange`. -/
theorem zero_mem_medialSimplex_fig1Orange : (0 : E₃) ∈ isOrange_fig1Orange.medialSimplex := by
  rw [medialSimplex_fig1Orange]
  exact Finset.mem_insert.mpr (Or.inl (PiLp.ext fun j ↦ by fin_cases j <;> simp))

/-- `fig1Orange` is hereditary of dimension `3`. -/
theorem isHereditary_fig1Orange : fig1Orange.IsHereditary 3 := isHereditary_bipyramid4Orange 0

/-- The projected `(2, 2)`-orange of `fig1Orange` is hereditary of dimension `2`. -/
theorem isHereditary_projectedOrange_fig1Orange :
    isMedialAligned_fig1Orange.projectedOrange.IsHereditary 2 :=
  isMedialAligned_fig1Orange.isHereditary_iff_projectedOrange.mp isHereditary_fig1Orange

/-- The midpoint `(0, 0, 1 / 2)` of the medial edge lies in `interior fig1Orange.space`, confirming
that the medial edge is genuinely an interior edge (`oranges.tex:243-245`). -/
theorem mem_interior_space_fig1Orange :
    WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] ∈ interior fig1Orange.space := by
  let U : Set E₃ := {p : E₃ | |p 0| + |p 1| < 1 / 4 ∧ 1 / 4 < p 2 ∧ p 2 < 3 / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt ((continuous_abs.comp (EuclideanSpace.proj 0).continuous).add
      (continuous_abs.comp (EuclideanSpace.proj 1).continuous)) continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).inter
        (isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const))
  have hcomb : ∀ (m : Fin 4) (w : Fin 4 → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (w 0 • med0 + w 1 • med1 + w 2 • eqVert 0 m + w 3 • eqVert 0 (m + 1)) ∈
        fig1Orange.space := fun m w hwnn hwsum ↦ by
    have hpt : w 0 • med0 + w 1 • med1 + w 2 • eqVert 0 m + w 3 • eqVert 0 (m + 1) =
        Finset.univ.affineCombination ℝ (bipPts 0 m) w := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ (bipPts 0 m) w hwsum,
        Fin.sum_univ_four]; simp only [bipPts]
    have hrange : Set.range (bipPts 0 m) ⊆ (bipFacet 0 m : Set E₃) := by
      rintro _ ⟨i, rfl⟩; rw [Finset.mem_coe, bipFacet]; exact Finset.mem_map.mpr ⟨i, by simp, rfl⟩
    exact fig1Orange.convexHull_subset_space (bipFacet_mem_facets 0 m).1
      (hpt ▸ convexHull_mono hrange (affineCombination_mem_convexHull (fun i _ ↦ hwnn i) hwsum))
  have hU_sub : U ⊆ fig1Orange.space := fun p ⟨hp01, hp2lo, hp2hi⟩ ↦ by
    have hp01_le : |p 0| + |p 1| ≤ 1 / 4 := hp01.le
    have h0 : ∀ (m : Fin 4) (c₀ c₁ c₂ c₃ : ℝ),
        p = c₀ • med0 + c₁ • med1 + c₂ • eqVert 0 m + c₃ • eqVert 0 (m + 1) →
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        p ∈ fig1Orange.space := fun m c₀ c₁ c₂ c₃ hp h0 h1 h2 h3 hsum ↦ by
      let w : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
      have hsub := hcomb m w (fun i ↦ by fin_cases i <;> assumption)
        (by rw [Fin.sum_univ_four]; exact hsum)
      have hw0 : w 0 = c₀ := rfl; have hw1 : w 1 = c₁ := rfl
      have hw2 : w 2 = c₂ := rfl; have hw3 : w 3 = c₃ := rfl
      rwa [hw0, hw1, hw2, hw3, ← hp] at hsub
    rcases le_total 0 (p 0) with hx0 | hx0 <;> rcases le_total 0 (p 1) with hx1 | hx1
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1] at hp01_le
      exact h0 0 (1 - p 2 - p 0 - p 1) (p 2) (p 0) (p 1)
        (by ext j; fin_cases j <;> simp [med0, med1, eqVert])
        (by linarith) (by linarith) hx0 hx1 (by ring)
    · rw [abs_of_nonneg hx0, abs_of_nonpos hx1] at hp01_le
      exact h0 3 (1 - p 2 - p 0 + p 1) (p 2) (-p 1) (p 0)
        (by ext j; fin_cases j <;> simp [med0, med1, eqVert])
        (by linarith) (by linarith) (neg_nonneg.mpr hx1) hx0 (by ring)
    · rw [abs_of_nonpos hx0, abs_of_nonneg hx1] at hp01_le
      exact h0 1 (1 - p 2 + p 0 - p 1) (p 2) (p 1) (-p 0)
        (by ext j; fin_cases j <;> simp [med0, med1, eqVert])
        (by linarith) (by linarith) hx1 (neg_nonneg.mpr hx0) (by ring)
    · rw [abs_of_nonpos hx0, abs_of_nonpos hx1] at hp01_le
      exact h0 2 (1 - p 2 + p 0 + p 1) (p 2) (-p 0) (-p 1)
        (by ext j; fin_cases j <;> simp [med0, med1, eqVert])
        (by linarith) (by linarith) (neg_nonneg.mpr hx0) (neg_nonneg.mpr hx1) (by ring)
  refine interior_maximal hU_sub hU_open ?_
  simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- Non-lifted skew companion `(3, 2)`-orange sharing `{(0, 0, 0), (0, 0, 1)}` with tilted
equatorial vertices `(1, 0, 1)`, `(0, 1, 2)`, `(-1, 0, -1)`, `(0, -1, 1)`. -/
noncomputable def skewFig1Orange : Geometry.SimplicialComplex ℝ E₃ :=
  bipyramid4Orange ![1, 2, -1, 1]

/-- `IsOrange skewFig1Orange 3 2`. -/
theorem isOrange_skewFig1Orange : IsOrange skewFig1Orange 3 2 :=
  isOrange_bipyramid4Orange ![1, 2, -1, 1]

/-- `skewFig1Orange` is medial-aligned. -/
theorem isMedialAligned_skewFig1Orange : IsMedialAligned isOrange_skewFig1Orange :=
  isMedialAligned_bipyramid4Orange ![1, 2, -1, 1]

/-- `skewFig1Orange` is genuinely distinct from `fig1Orange`. -/
theorem skewFig1Orange_ne_fig1Orange : skewFig1Orange ≠ fig1Orange := fun h ↦ by
  have hmem : eqVert ![1, 2, -1, 1] 0 ∈ skewFig1Orange.vertices := by
    rw [mem_vertices]
    exact ⟨Finset.singleton_nonempty _, 0, Finset.singleton_subset_iff.mpr
      ((mem_bipFacet_iff _ 0).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
  rw [h, mem_vertices] at hmem; obtain ⟨_, m, hm⟩ := hmem
  rcases (mem_bipFacet_iff 0 m).mp (Finset.singleton_subset_iff.mp hm) with h' | h' | h' | h'
  · exact (med_ne_eqVert ![1, 2, -1, 1] 0).1 h'.symm
  · exact (med_ne_eqVert ![1, 2, -1, 1] 0).2 h'.symm
  · have := congrArg (fun v : E₃ ↦ v 2) h'; fin_cases m <;> simp [eqVert] at this
  · have := congrArg (fun v : E₃ ↦ v 2) h'; fin_cases m <;> simp [eqVert] at this

/-- `skewFig1Orange` and `fig1Orange` have identical projected `(2, 2)`-orange. -/
theorem projectedOrange_skewFig1Orange_eq :
    isMedialAligned_skewFig1Orange.projectedOrange =
      isMedialAligned_fig1Orange.projectedOrange :=
  projectedOrange_bipyramid4Orange_eq ![1, 2, -1, 1]

/-- Corollary 3.2 witness on `(3, 2)`-oranges: `skewFig1Orange.splineSpace r d` is linearly
isomorphic to `fig1Orange.splineSpace r d` for every `r, d : ℕ`. -/
noncomputable def skewFig1Orange_splineSpace_equiv (r d : ℕ) :
    skewFig1Orange.splineSpace r d ≃ₗ[ℝ] fig1Orange.splineSpace r d :=
  isMedialAligned_skewFig1Orange.splineSpaceEquivOfProjectedOrangeEq
    isMedialAligned_fig1Orange projectedOrange_skewFig1Orange_eq r d

end Figure1Orange

/-! ### 3. Counterexample to Literal Printed Subscript in Eq. (1) -/

section Eq1Counterexample

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

private def tt00 : E₂ := WithLp.toLp 2 ![0, 0]
private def tt01 : E₂ := WithLp.toLp 2 ![0, 1]
private def ttPos : E₂ := WithLp.toLp 2 ![1, 0]
private def ttNeg : E₂ := WithLp.toLp 2 ![-1, 0]

private def ttPts (c : ℝ) : Fin 3 → E₂
  | 0 => tt00
  | 1 => tt01
  | 2 => WithLp.toLp 2 ![c, 0]

private lemma ttPts_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (ttPts c) := fun i j h ↦ by
  have h0 := congrArg (fun x : E₂ ↦ x 0) h; have h1 := congrArg (fun x : E₂ ↦ x 1) h
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso; change (0 : ℝ) = 1 at h1; norm_num at h1
  · exfalso; change (0 : ℝ) = c at h0; exact hc h0.symm
  · exfalso; change (1 : ℝ) = 0 at h1; norm_num at h1
  · rfl
  · exfalso; change (0 : ℝ) = c at h0; exact hc h0.symm
  · exfalso; change c = 0 at h0; exact hc h0
  · exfalso; change c = 0 at h0; exact hc h0
  · rfl

private lemma affineIndependent_ttPts {c : ℝ} (hc : c ≠ 0) : AffineIndependent ℝ (ttPts c) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (ttPts c) 0]
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  rw [← linearIndependent_equiv e]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun x : E₂ ↦ x 0) hg; have h1 := congrArg (fun x : E₂ ↦ x 1) hg
  rw [Fin.sum_univ_two] at h0 h1
  have h0' : g 1 * c = 0 := by
    simpa [e, ttPts, tt00, tt01, vsub_eq_sub, PiLp.smul_apply] using h0
  have hg0 : g 0 = 0 := by
    simpa [e, ttPts, tt00, tt01, vsub_eq_sub, PiLp.smul_apply] using h1
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h0').resolve_right hc
  fin_cases j <;> assumption

private def ttFacetPos : Finset E₂ := Finset.univ.map ⟨ttPts 1, ttPts_injective one_ne_zero⟩
private def ttFacetNeg : Finset E₂ := Finset.univ.map ⟨ttPts (-1), ttPts_injective (by norm_num)⟩

private lemma mem_ttFacetPos_iff {v : E₂} : v ∈ ttFacetPos ↔ v = tt00 ∨ v = tt01 ∨ v = ttPos := by
  simp only [ttFacetPos, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [ttPts, ttPos], ?_⟩
  rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, by simp [ttPts, ttPos]⟩]

private lemma mem_ttFacetNeg_iff {v : E₂} : v ∈ ttFacetNeg ↔ v = tt00 ∨ v = tt01 ∨ v = ttNeg := by
  simp only [ttFacetNeg, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [ttPts, ttNeg], ?_⟩
  rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, by simp [ttPts, ttNeg]⟩]

private lemma tt_inter_subset {s t : Finset E₂}
    (hs : s ⊆ ttFacetPos ∨ s ⊆ ttFacetNeg) (ht : t ⊆ ttFacetPos ∨ t ⊆ ttFacetNeg) :
    convexHull ℝ (s : Set E₂) ∩ convexHull ℝ (t : Set E₂) ⊆
      convexHull ℝ ((s : Set E₂) ∩ (t : Set E₂)) := by
  classical
  intro x ⟨hxs, hxt⟩
  let wp := max (x 0) 0; let wn := max (-x 0) 0; let w00 := 1 - x 1 - wp - wn
  have extract : ∀ {u : Finset E₂}, (u ⊆ ttFacetPos ∨ u ⊆ ttFacetNeg) →
      x ∈ convexHull ℝ (u : Set E₂) → ∃ w : E₂ → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v ∉ u, w v = 0) ∧
        (∑ v ∈ u, w v = 1) ∧ (∑ v ∈ u, w v • v = x) ∧
        w tt00 = w00 ∧ w tt01 = x 1 ∧ w ttPos = wp ∧ w ttNeg = wn := by
    intro u hu hxu
    obtain ⟨w0, hw0_nn, hw0_sum, hw0_eq⟩ := Finset.mem_convexHull'.mp hxu
    let w : E₂ → ℝ := fun v ↦ if v ∈ u then w0 v else 0
    have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ by
      dsimp only [w]; split_ifs with hv
      · exact hw0_nn v hv
      · exact le_rfl
    have hw_out : ∀ v ∉ u, w v = 0 := fun v hv ↦ by simp [w, hv]
    have hw_sum : ∑ v ∈ u, w v = 1 := by simpa [w] using hw0_sum
    have hw_eq : ∑ v ∈ u, w v • v = x := by simpa [w] using hw0_eq
    have hcoord : ∀ (F : Finset E₂), u ⊆ F → ∀ j : Fin 2, ∑ v ∈ F, w v * v j = x j :=
      fun F huF j ↦ by
        have h1 : ∑ v ∈ F, w v • v = ∑ v ∈ u, w v • v :=
          (Finset.sum_subset huF fun v _ hvu ↦ by rw [hw_out v hvu, zero_smul]).symm
        rw [← finset_sum_smul_coord, h1, hw_eq]
    have h0p : tt00 ≠ ttPos := fun h ↦ by
      have := congrArg (fun v : E₂ ↦ v 0) h; simp [tt00, ttPos] at this
    have h0n : tt00 ≠ ttNeg := fun h ↦ by
      have := congrArg (fun v : E₂ ↦ v 0) h; simp [tt00, ttNeg] at this
    have h1p : tt01 ≠ ttPos := fun h ↦ by
      have := congrArg (fun v : E₂ ↦ v 0) h; simp [tt01, ttPos] at this
    have h1n : tt01 ≠ ttNeg := fun h ↦ by
      have := congrArg (fun v : E₂ ↦ v 0) h; simp [tt01, ttNeg] at this
    have hpn : ttPos ≠ ttNeg := fun h ↦ by
      have := congrArg (fun v : E₂ ↦ v 0) h; simp [ttPos, ttNeg] at this; norm_num at this
    have hsys : (w ttPos = 0 ∨ w ttNeg = 0) ∧ w ttPos - w ttNeg = x 0 ∧ w tt01 = x 1 ∧
        w tt00 + w tt01 + w ttPos + w ttNeg = 1 := by
      have h00_0 : tt00 0 = 0 := rfl; have h01_0 : tt01 0 = 0 := rfl
      have h00_1 : tt00 1 = 0 := rfl; have h01_1 : tt01 1 = 1 := rfl
      have hp0 : ttPos 0 = 1 := rfl; have hp1 : ttPos 1 = 0 := rfl
      have hn0 : ttNeg 0 = -1 := rfl; have hn1 : ttNeg 1 = 0 := rfl
      rcases hu with huP | huN
      · have hnz : w ttNeg = 0 := hw_out ttNeg fun h ↦ by
          rcases mem_ttFacetPos_iff.mp (huP h) with h' | h' | h'
          exacts [h0n h'.symm, h1n h'.symm, hpn h'.symm]
        have hx0 := hcoord ttFacetPos huP 0; have hx1 := hcoord ttFacetPos huP 1
        have hsP : ∑ v ∈ ttFacetPos, w v = 1 :=
          (Finset.sum_subset huP fun v _ hvu ↦ hw_out v hvu).symm.trans hw_sum
        rw [ttFacetPos, Finset.sum_map, Fin.sum_univ_three] at hx0 hx1 hsP
        simp only [Function.Embedding.coeFn_mk, Fin.isValue, ttPts,
          show WithLp.toLp 2 ![(1 : ℝ), 0] = ttPos from rfl, h00_0, h01_0, hp0,
          h00_1, h01_1, hp1, mul_zero, mul_one, add_zero, zero_add] at hx0 hx1 hsP
        exact ⟨Or.inr hnz, by linarith, by linarith, by linarith⟩
      · have hpz : w ttPos = 0 := hw_out ttPos fun h ↦ by
          rcases mem_ttFacetNeg_iff.mp (huN h) with h' | h' | h'
          exacts [h0p h'.symm, h1p h'.symm, hpn h']
        have hx0 := hcoord ttFacetNeg huN 0; have hx1 := hcoord ttFacetNeg huN 1
        have hsN : ∑ v ∈ ttFacetNeg, w v = 1 :=
          (Finset.sum_subset huN fun v _ hvu ↦ hw_out v hvu).symm.trans hw_sum
        rw [ttFacetNeg, Finset.sum_map, Fin.sum_univ_three] at hx0 hx1 hsN
        simp only [Function.Embedding.coeFn_mk, Fin.isValue, ttPts,
          show WithLp.toLp 2 ![(-1 : ℝ), 0] = ttNeg from rfl, h00_0, h01_0, hn0,
          h00_1, h01_1, hn1, mul_zero, mul_one, mul_neg, add_zero, zero_add] at hx0 hx1 hsN
        exact ⟨Or.inl hpz, by linarith, by linarith, by linarith⟩
    obtain ⟨hwp, hwn⟩ := eq_max_of_sub (hw_nn ttPos) (hw_nn ttNeg) hsys.1 hsys.2.1
    exact ⟨w, hw_nn, hw_out, hw_sum, hw_eq, by dsimp [w00]; linarith [hsys.2.2.1, hsys.2.2.2],
      hsys.2.2.1, hwp, hwn⟩
  obtain ⟨w₁, hw₁_nn, _, hw₁_sum, hw₁_eq, h1_00, h1_01, h1_p, h1_n⟩ := extract hs hxs
  obtain ⟨w₂, _, hw₂_out, _, _, h2_00, h2_01, h2_p, h2_n⟩ := extract ht hxt
  have hkill : ∀ v ∈ s, v ∉ s ∩ t → w₁ v = 0 := fun v hvs hnst ↦ by
    have hvt : v ∉ t := fun hvt ↦ hnst (Finset.mem_inter.mpr ⟨hvs, hvt⟩)
    have h12 : w₁ v = w₂ v := by
      rcases hs with hsp | hsn
      · rcases mem_ttFacetPos_iff.mp (hsp hvs) with rfl | rfl | rfl
        exacts [h1_00.trans h2_00.symm, h1_01.trans h2_01.symm, h1_p.trans h2_p.symm]
      · rcases mem_ttFacetNeg_iff.mp (hsn hvs) with rfl | rfl | rfl
        exacts [h1_00.trans h2_00.symm, h1_01.trans h2_01.symm, h1_n.trans h2_n.symm]
    exact h12.trans (hw₂_out v hvt)
  rw [← Finset.coe_inter, Finset.mem_convexHull']
  refine ⟨w₁, fun v _ ↦ hw₁_nn v, ?_, ?_⟩
  · rw [← hw₁_sum]; exact Finset.sum_subset Finset.inter_subset_left hkill
  · rw [← hw₁_eq]; exact Finset.sum_subset Finset.inter_subset_left
      fun v hvs hnst ↦ by rw [hkill v hvs hnst, zero_smul]

/-- Concrete `(2, 1)`-orange in `ℝ²` consisting of two triangles sharing the medial edge
`{(0, 0), (0, 1)}`. -/
def twoTriangleOrange : Geometry.SimplicialComplex ℝ E₂ where
  faces := {s : Finset E₂ | s.Nonempty ∧ (s ⊆ ttFacetPos ∨ s ⊆ ttFacetNeg)}
  isRelLowerSet_faces := fun _ ⟨hne, hsub⟩ ↦
    ⟨hne, fun _ hts ht ↦ ⟨ht, hsub.imp hts.trans hts.trans⟩⟩
  indep := fun ⟨_, hsub⟩ ↦ hsub.elim
    (((affineIndependent_ttPts (c := 1) one_ne_zero).range.mono (by simp [ttFacetPos])).mono ·)
    (((affineIndependent_ttPts (c := -1) (by norm_num)).range.mono (by simp [ttFacetNeg])).mono ·)
  inter_subset_convexHull := fun ⟨_, hs⟩ ⟨_, ht⟩ ↦ tt_inter_subset hs ht

private lemma ttPos_notMem_ttFacetNeg : ttPos ∉ ttFacetNeg := fun h ↦ by
  rcases mem_ttFacetNeg_iff.mp h with h | h | h <;>
    (have := congrArg (fun v : E₂ ↦ v 0) h; simp [ttPos, tt00, tt01, ttNeg] at this)
  norm_num at this

private lemma ttNeg_notMem_ttFacetPos : ttNeg ∉ ttFacetPos := fun h ↦ by
  rcases mem_ttFacetPos_iff.mp h with h | h | h <;>
    (have := congrArg (fun v : E₂ ↦ v 0) h; simp [ttNeg, tt00, tt01, ttPos] at this)
  norm_num at this

/-- The two triangular facets of `twoTriangleOrange`. -/
theorem facets_twoTriangleOrange :
    twoTriangleOrange.facets =
      {{WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]},
       {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0]}} := by
  have hP : ttFacetPos ∈ twoTriangleOrange.faces :=
    ⟨⟨tt00, mem_ttFacetPos_iff.mpr (Or.inl rfl)⟩, Or.inl Finset.Subset.rfl⟩
  have hN : ttFacetNeg ∈ twoTriangleOrange.faces :=
    ⟨⟨tt00, mem_ttFacetNeg_iff.mpr (Or.inl rfl)⟩, Or.inr Finset.Subset.rfl⟩
  have hP_eq : ttFacetPos =
      {WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]} := by
    ext v; rw [mem_ttFacetPos_iff]; simp [tt00, tt01, ttPos]
  have hN_eq : ttFacetNeg =
      {WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0]} := by
    ext v; rw [mem_ttFacetNeg_iff]; simp [tt00, tt01, ttNeg]
  rw [← hP_eq, ← hN_eq]
  ext s; rw [mem_facets]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hs, hmax⟩ ↦ hs.2.imp (hmax _ hP) (hmax _ hN), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨hP, fun t ht hsub ↦ ht.2.elim (Finset.Subset.antisymm hsub) fun htN ↦
      absurd (htN (hsub (mem_ttFacetPos_iff.mpr (Or.inr (Or.inr rfl))))) ttPos_notMem_ttFacetNeg⟩
  · exact ⟨hN, fun t ht hsub ↦ ht.2.elim (fun htP ↦
      absurd (htP (hsub (mem_ttFacetNeg_iff.mpr (Or.inr (Or.inr rfl))))) ttNeg_notMem_ttFacetPos)
      (Finset.Subset.antisymm hsub)⟩

private lemma facets_twoTriangleOrange_priv :
    twoTriangleOrange.facets = {ttFacetPos, ttFacetNeg} := by
  have hP : ttFacetPos ∈ twoTriangleOrange.faces :=
    ⟨⟨tt00, mem_ttFacetPos_iff.mpr (Or.inl rfl)⟩, Or.inl Finset.Subset.rfl⟩
  have hN : ttFacetNeg ∈ twoTriangleOrange.faces :=
    ⟨⟨tt00, mem_ttFacetNeg_iff.mpr (Or.inl rfl)⟩, Or.inr Finset.Subset.rfl⟩
  ext s; rw [mem_facets]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hs, hmax⟩ ↦ hs.2.imp (hmax _ hP) (hmax _ hN), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨hP, fun t ht hsub ↦ ht.2.elim (Finset.Subset.antisymm hsub) fun htN ↦
      absurd (htN (hsub (mem_ttFacetPos_iff.mpr (Or.inr (Or.inr rfl))))) ttPos_notMem_ttFacetNeg⟩
  · exact ⟨hN, fun t ht hsub ↦ ht.2.elim (fun htP ↦
      absurd (htP (hsub (mem_ttFacetNeg_iff.mpr (Or.inr (Or.inr rfl))))) ttNeg_notMem_ttFacetPos)
      (Finset.Subset.antisymm hsub)⟩

private lemma ttFacetPos_inter_ttFacetNeg : ttFacetPos ∩ ttFacetNeg = {tt00, tt01} := by
  ext v; simp only [Finset.mem_inter, mem_ttFacetPos_iff, mem_ttFacetNeg_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, Or.inl e⟩)
    (fun e ↦ ⟨Or.inr (Or.inl e), Or.inr (Or.inl e)⟩)⟩
  rcases hL with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (mem_ttFacetNeg_iff.mpr hR) ttPos_notMem_ttFacetNeg

private lemma tt00_ne_tt01 : tt00 ≠ tt01 := fun h ↦ by
  have := congrArg (fun v : E₂ ↦ v 1) h; simp [tt00, tt01] at this

/-- `twoTriangleOrange` is a `(2, 1)`-orange. -/
theorem isOrange_twoTriangleOrange : IsOrange twoTriangleOrange 2 1 := by
  classical
  have hfin : twoTriangleOrange.faces.Finite :=
    (ttFacetPos.powerset.finite_toSet.union ttFacetNeg.powerset.finite_toSet).subset
      fun s hs ↦ hs.2.imp Finset.mem_powerset.mpr Finset.mem_powerset.mpr
  have hpure : twoTriangleOrange.toPreAbstractSimplicialComplex.IsPure 2 := by
    rw [PreAbstractSimplicialComplex.isPure_iff]; intro s hs
    exact hs.2.elim
      (fun h ↦ ⟨ttFacetPos, ⟨⟨tt00, mem_ttFacetPos_iff.mpr (Or.inl rfl)⟩, Or.inl Finset.Subset.rfl⟩,
        h, by simp [ttFacetPos]⟩)
      (fun h ↦ ⟨ttFacetNeg, ⟨⟨tt00, mem_ttFacetNeg_iff.mpr (Or.inl rfl)⟩, Or.inr Finset.Subset.rfl⟩,
        h, by simp [ttFacetNeg]⟩)
  have hτ_sub : ({tt00, tt01} : Finset E₂) ⊆ ttFacetPos ∧ ({tt00, tt01} : Finset E₂) ⊆ ttFacetNeg :=
    ttFacetPos_inter_ttFacetNeg ▸ ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
  refine isOrange_iff.mpr ⟨by omega, hfin, hpure,
    ⟨{tt00, tt01}, ⟨⟨⟨tt00, by simp⟩, Or.inl hτ_sub.1⟩, Finset.card_pair tt00_ne_tt01, fun σ hσ ↦ by
      rw [facets_twoTriangleOrange_priv] at hσ; rcases hσ with rfl | rfl
      · exact hτ_sub.1
      · exact hτ_sub.2⟩,
    fun τ' ⟨_, hcard', hsub'⟩ ↦ ?_⟩⟩
  have hsub : τ' ⊆ ttFacetPos ∩ ttFacetNeg := Finset.subset_inter
    (hsub' ttFacetPos (by simp [facets_twoTriangleOrange_priv]))
    (hsub' ttFacetNeg (by simp [facets_twoTriangleOrange_priv]))
  rw [ttFacetPos_inter_ttFacetNeg] at hsub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair tt00_ne_tt01, hcard'])

/-- The medial simplex of `twoTriangleOrange` is `{(0, 0), (0, 1)}`. -/
theorem medialSimplex_twoTriangleOrange :
    isOrange_twoTriangleOrange.medialSimplex =
      {WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![0, 1]} :=
  (isOrange_twoTriangleOrange.eq_medialSimplex_of_subset_facets
    ⟨⟨tt00, by simp⟩, Or.inl (ttFacetPos_inter_ttFacetNeg ▸ Finset.inter_subset_left)⟩
    (Finset.card_pair tt00_ne_tt01) fun σ hσ ↦ by
      rw [facets_twoTriangleOrange_priv] at hσ; rcases hσ with rfl | rfl
      exacts [ttFacetPos_inter_ttFacetNeg ▸ Finset.inter_subset_left,
        ttFacetPos_inter_ttFacetNeg ▸ Finset.inter_subset_right]).symm

/-- The origin `(0, 0)` belongs to the medial simplex of `twoTriangleOrange`. -/
theorem zero_mem_medialSimplex_twoTriangleOrange :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ isOrange_twoTriangleOrange.medialSimplex := by
  rw [medialSimplex_twoTriangleOrange]
  exact Finset.mem_insert.mpr (Or.inl (PiLp.ext fun j ↦ by fin_cases j <;> simp))

/-- `twoTriangleOrange` is medial-aligned. -/
theorem isMedialAligned_twoTriangleOrange : IsMedialAligned isOrange_twoTriangleOrange :=
  isMedialAligned_iff.mpr fun w hw ↦ by
    rw [medialSimplex_twoTriangleOrange] at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · ext j; fin_cases j; simp
    · rw [Finset.mem_singleton.mp hw]; ext j; fin_cases j; simp

/-- `twoTriangleOrange` is hereditary of dimension `2`. -/
theorem isHereditary_twoTriangleOrange : twoTriangleOrange.IsHereditary 2 := by
  classical
  rw [isHereditary_iff]; intro η _ σ₁ hσ₁ σ₂ hσ₂ hη₁ hη₂
  rw [facets_twoTriangleOrange_priv] at hσ₁ hσ₂
  have hadj : ((ttFacetPos : Set E₂) ∩ (ttFacetNeg : Set E₂)).ncard = 2 := by
    rw [ncard_inter_eq_iff_card_inter_eq, ttFacetPos_inter_ttFacetNeg,
      Finset.card_pair tt00_ne_tt01]
  have hP_fac : ttFacetPos ∈ twoTriangleOrange.facets := by simp [facets_twoTriangleOrange_priv]
  have hN_fac : ttFacetNeg ∈ twoTriangleOrange.facets := by simp [facets_twoTriangleOrange_priv]
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
  · exact ⟨[ttFacetPos], rfl, rfl, fun τ h ↦ (List.mem_singleton.mp h) ▸ ⟨hP_fac, hη₁⟩,
      List.isChain_singleton _⟩
  · exact ⟨[ttFacetPos, ttFacetNeg], rfl, rfl, fun τ h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      exacts [⟨hP_fac, hη₁⟩, (List.mem_singleton.mp h) ▸ ⟨hN_fac, hη₂⟩],
      List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩
  · exact ⟨[ttFacetNeg, ttFacetPos], rfl, rfl, fun τ h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      exacts [⟨hN_fac, hη₁⟩, (List.mem_singleton.mp h) ▸ ⟨hP_fac, hη₂⟩],
      List.isChain_cons_cons.mpr ⟨by rwa [Set.inter_comm], List.isChain_singleton _⟩⟩
  · exact ⟨[ttFacetNeg], rfl, rfl, fun τ h ↦ (List.mem_singleton.mp h) ▸ ⟨hN_fac, hη₁⟩,
      List.isChain_singleton _⟩

/-- The projected `(1, 1)`-orange `C = [-1, 0] ∪ [0, 1]` of `twoTriangleOrange` has facets
`{{0, ![1]}, {0, ![-1]}}`. -/
theorem facets_projectedOrange_twoTriangleOrange :
    isMedialAligned_twoTriangleOrange.projectedOrange.facets =
      {{(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![1]},
       {(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![-1]}} := by
  let e0 : E₁ := 0; let ePos : E₁ := WithLp.toLp 2 ![1]; let eNeg : E₁ := WithLp.toLp 2 ![-1]
  have hω_eq : ∀ (c : ℝ) {F : Finset E₂} {ec : E₁},
      (∀ v, v ∈ F ↔ v = tt00 ∨ v = tt01 ∨ v = WithLp.toLp 2 ![c, 0]) →
      orangeProj isOrange_twoTriangleOrange.le (WithLp.toLp 2 ![c, 0]) = ec →
      projFace isOrange_twoTriangleOrange.le F = {e0, ec} := fun c _ ec hF hec ↦ by
    ext u; simp only [mem_projFace_iff, hF, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨v, rfl | rfl | rfl, rfl⟩
      · left; ext j; fin_cases j; simp [tt00, e0]
      · left; ext j; fin_cases j; simp [tt01, e0]
      · right; exact hec
    · rintro (rfl | rfl)
      · exact ⟨tt00, Or.inl rfl, by ext j; fin_cases j; simp [tt00, e0]⟩
      · exact ⟨WithLp.toLp 2 ![c, 0], Or.inr (Or.inr rfl), hec⟩
  have hω_pos : projFace isOrange_twoTriangleOrange.le ttFacetPos = {e0, ePos} :=
    hω_eq 1 (fun _ ↦ mem_ttFacetPos_iff) (by ext j; fin_cases j; simp [ePos])
  have hω_neg : projFace isOrange_twoTriangleOrange.le ttFacetNeg = {e0, eNeg} :=
    hω_eq (-1) (fun _ ↦ mem_ttFacetNeg_iff) (by ext j; fin_cases j; simp [eNeg])
  ext ω; constructor
  · intro hω
    obtain ⟨σ, hσeq⟩ := isMedialAligned_twoTriangleOrange.facetsEquiv.surjective ⟨ω, hω⟩
    have hω' : ω = projFace isOrange_twoTriangleOrange.le σ.1 :=
      (congrArg Subtype.val hσeq).symm.trans
        (isMedialAligned_twoTriangleOrange.coe_facetsEquiv_apply σ)
    have hσ : σ.1 ∈ ({ttFacetPos, ttFacetNeg} : Set (Finset E₂)) :=
      facets_twoTriangleOrange_priv ▸ σ.2
    rw [hω']; rcases hσ with hσ | hσ
    exacts [Or.inl (hσ ▸ hω_pos), Or.inr (hσ ▸ hω_neg)]
  · rintro (rfl | rfl)
    · rw [← hω_pos]; exact isMedialAligned_twoTriangleOrange.projFace_mem_projectedOrange_facets
        (by simp [facets_twoTriangleOrange_priv])
    · rw [← hω_neg]; exact isMedialAligned_twoTriangleOrange.projFace_mem_projectedOrange_facets
        (by simp [facets_twoTriangleOrange_priv])

/-- On `twoTriangleOrange`, the degree-zero spline space `S^0_0(O)` has dimension `1`. -/
theorem finrank_twoTriangleOrange_splineSpace_zero_zero :
    Module.finrank ℝ (twoTriangleOrange.splineSpace 0 0) = 1 :=
  twoTriangleOrange.finrank_splineSpace_zero_of_common_point isOrange_twoTriangleOrange.isPure
    isOrange_twoTriangleOrange.facets_nonempty (x₀ := tt00) (Set.mem_iInter₂.mpr fun σ hσ ↦ by
      rw [facets_twoTriangleOrange_priv] at hσ; apply subset_convexHull ℝ (σ : Set E₂)
      rcases hσ with rfl | rfl
      exacts [mem_ttFacetPos_iff.mpr (Or.inl rfl), mem_ttFacetNeg_iff.mpr (Or.inl rfl)]) 0

/-- On the projected `(1, 1)`-orange `C := [-1, 0] ∪ [0, 1]` of `twoTriangleOrange`, the space
`S^0_1(C)` of continuous piecewise linear splines has dimension `3`. -/
theorem finrank_projected_twoTriangleOrange_splineSpace_zero_one :
    Module.finrank ℝ (isMedialAligned_twoTriangleOrange.projectedOrange.splineSpace 0 1) = 3 := by
  let C := isMedialAligned_twoTriangleOrange.projectedOrange
  let e0 : E₁ := 0; let ePos : E₁ := WithLp.toLp 2 ![1]; let eNeg : E₁ := WithLp.toLp 2 ![-1]
  have hC_facets : C.facets = {{e0, ePos}, {e0, eNeg}} := facets_projectedOrange_twoTriangleOrange
  have hmemP : ({e0, ePos} : Finset E₁) ∈ C.facets := by rw [hC_facets]; exact Set.mem_insert _ _
  have hmemN : ({e0, eNeg} : Finset E₁) ∈ C.facets := by
    rw [hC_facets]; exact Set.mem_insert_of_mem _ rfl
  have hePos_mem : ePos ∈ C.space :=
    C.convexHull_subset_space (C.facets_subset hmemP) (subset_convexHull ℝ _ (by simp))
  have heNeg_mem : eNeg ∈ C.space :=
    C.convexHull_subset_space (C.facets_subset hmemN) (subset_convexHull ℝ _ (by simp))
  have he0_mem : e0 ∈ C.space :=
    C.convexHull_subset_space (C.facets_subset hmemP) (subset_convexHull ℝ _ (by simp))
  have hlin1 : ∀ p ∈ Module.polyFunSubmodule E₁ 1, ∃ a b : ℝ, ∀ y : E₁, p y = a + b * y 0 :=
    fun p hp ↦ by
      obtain ⟨P, hP, hpP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
      rw [MvPolynomial.mem_restrictTotalDegree] at hP
      refine ⟨P.coeff 0, P.coeff (Finsupp.single 0 1), fun y ↦ ?_⟩
      rw [hpP y, P.as_sum, map_sum]
      have hsupp : P.support ⊆ {0, Finsupp.single 0 1} := fun α hα ↦ by
        have hle : α 0 ≤ 1 := by
          have := (MvPolynomial.le_totalDegree hα).trans hP; simpa [Finsupp.sum_fintype] using this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : α 0 = 0 ∨ α 0 = 1) with h0 | h1
        · left; exact Finsupp.ext fun j ↦ by fin_cases j; exact h0
        · right; exact Finsupp.ext fun j ↦ by fin_cases j; simp [h1]
      rw [Finset.sum_subset hsupp fun α _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns],
        Finset.sum_pair (fun h ↦ by have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this)]
      simp [MvPolynomial.eval_monomial, mul_comm (P.coeff _)]
  have hmem_poly1 : ∀ a b : ℝ, (fun y : E₁ ↦ a + b * y 0) ∈ Module.polyFunSubmodule E₁ 1 :=
    fun a b ↦ Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0,
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <|
          (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
            ((MvPolynomial.totalDegree_mul _ _).trans (by
              simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))),
        fun y ↦ by simp⟩
  have hsign : (∀ y ∈ convexHull ℝ (({e0, ePos} : Finset E₁) : Set E₁), 0 ≤ y 0) ∧
      (∀ y ∈ convexHull ℝ (({e0, eNeg} : Finset E₁) : Set E₁), y 0 ≤ 0) :=
    ⟨fun y hy ↦ convexHull_min (t := {u : E₁ | 0 ≤ u 0})
        (fun u hu ↦ by
          rcases (by simpa using hu : u = e0 ∨ u = ePos) with rfl | rfl <;> simp [e0, ePos])
        (fun _ ha _ hb _ _ _ _ _ ↦ by
          change 0 ≤ _; change 0 ≤ _ at ha hb; simp [PiLp.smul_apply]; nlinarith) hy,
      fun y hy ↦ convexHull_min (t := {u : E₁ | u 0 ≤ 0})
        (fun u hu ↦ by
          rcases (by simpa using hu : u = e0 ∨ u = eNeg) with rfl | rfl <;> simp [e0, eNeg])
        (fun _ ha _ hb _ _ _ _ _ ↦ by
          change _ ≤ 0; change _ ≤ 0 at ha hb; simp [PiLp.smul_apply]; nlinarith) hy⟩
  let toF : C.splineSpace 0 1 → (Fin 3 → ℝ) := fun f i ↦ match i with
    | 0 => f.1 ⟨e0, he0_mem⟩ | 1 => f.1 ⟨ePos, hePos_mem⟩ | 2 => f.1 ⟨eNeg, heNeg_mem⟩
  let invF : (Fin 3 → ℝ) → C.splineSpace 0 1 := fun c ↦
    ⟨fun y ↦ c 0 + (c 1 - c 0) * max 0 (y.1 0) + (c 2 - c 0) * max 0 (-y.1 0), by
      refine mem_splineSpace_iff.mpr ⟨⟨fun y : E₁ ↦
          c 0 + (c 1 - c 0) * max 0 (y 0) + (c 2 - c 0) * max 0 (-y 0),
        contDiffOn_zero.mpr (Continuous.continuousOn (by
          have h0 : Continuous (fun y : E₁ ↦ y 0) := (EuclideanSpace.proj 0).continuous
          exact (continuous_const.add (continuous_const.mul (continuous_const.max h0))).add
            (continuous_const.mul (continuous_const.max h0.neg)))),
        fun _ ↦ rfl⟩, fun ω hω ↦ ?_⟩
      rw [hC_facets] at hω; rcases hω with rfl | rfl
      · refine ⟨fun y : E₁ ↦ c 0 + (c 1 - c 0) * y 0, hmem_poly1 _ _, fun y hy ↦ ?_⟩
        have hy0 := hsign.1 y.1 hy
        rw [max_eq_right hy0, max_eq_left (neg_nonpos.mpr hy0), mul_zero, add_zero]
      · refine ⟨fun y : E₁ ↦ c 0 + (c 0 - c 2) * y 0, hmem_poly1 _ _, fun y hy ↦ ?_⟩
        have hy0 := hsign.2 y.1 hy
        rw [max_eq_left hy0, mul_zero, add_zero, max_eq_right (neg_nonneg.mpr hy0)]; ring⟩
  let eEquiv : C.splineSpace 0 1 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := toF
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := invF
      left_inv := fun f ↦ Subtype.ext <| funext fun y ↦ by
        obtain ⟨ω, hω, hyω⟩ := mem_iUnion₂.mp
          ((C.space_eq_biUnion_facets
            isMedialAligned_twoTriangleOrange.isPure_projectedOrange).subset y.2)
        obtain ⟨p, hp_mem, hfp⟩ := (mem_splineSpace_iff.mp f.2).2 ω hω
        obtain ⟨a, b, hp_eq⟩ := hlin1 p hp_mem
        have hy' := (hfp y hyω).trans (hp_eq y.1)
        rw [hC_facets] at hω; rcases hω with rfl | rfl
        · have h0 := (hfp ⟨e0, he0_mem⟩ (subset_convexHull ℝ _ (by simp))).trans (hp_eq e0)
          have h1 := (hfp ⟨ePos, hePos_mem⟩ (subset_convexHull ℝ _ (by simp))).trans (hp_eq ePos)
          have hy0 := hsign.1 y.1 hyω
          simp only [e0, ePos, PiLp.zero_apply, Matrix.cons_val_fin_one,
            mul_zero, add_zero, mul_one] at h0 h1
          change toF f 0 + (toF f 1 - toF f 0) * max 0 (y.1 0) +
            (toF f 2 - toF f 0) * max 0 (-y.1 0) = f.1 y
          dsimp only [toF]
          rw [max_eq_right hy0, max_eq_left (neg_nonpos.mpr hy0), mul_zero, add_zero, h0, h1, hy']
          ring
        · have h0 := (hfp ⟨e0, he0_mem⟩ (subset_convexHull ℝ _ (by simp))).trans (hp_eq e0)
          have h2 := (hfp ⟨eNeg, heNeg_mem⟩ (subset_convexHull ℝ _ (by simp))).trans (hp_eq eNeg)
          have hy0 := hsign.2 y.1 hyω
          simp only [e0, eNeg, PiLp.zero_apply, Matrix.cons_val_fin_one,
            mul_zero, add_zero, mul_neg, mul_one] at h0 h2
          change toF f 0 + (toF f 1 - toF f 0) * max 0 (y.1 0) +
            (toF f 2 - toF f 0) * max 0 (-y.1 0) = f.1 y
          dsimp only [toF]
          rw [max_eq_left hy0, mul_zero, add_zero, max_eq_right (neg_nonneg.mpr hy0), h0, h2, hy']
          ring
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp [toF, invF, e0, ePos, eNeg] }
  rw [eEquiv.finrank_eq, Module.finrank_fin_fun]

/-- **Counterexample to the literal printed subscript `S^r_i(\mathcal{C})` in Eq. (1)**
(`arXiv:2307.09627v1`, `oranges.tex:252`): for `twoTriangleOrange` (`k = 2`, `i = 1`, `r = 0`,
`d = 0`), `dim S^0_0(O) = 1 ≠ 3` (whereas replacing `S^r_i(C)` by `S^r_j(C)` gives `1 = 1` per
`finrank_splineSpace_eq_sum_choose`). -/
theorem twoTriangleOrange_eq_main_result_formula_counterexample :
    Module.finrank ℝ (twoTriangleOrange.splineSpace 0 0) ≠
      ∑ j ∈ Finset.range (0 + 1), (0 + 2 - 1 - j - 1).choose (2 - 1 - 1) *
        Module.finrank ℝ (isMedialAligned_twoTriangleOrange.projectedOrange.splineSpace 0 1) := by
  rw [finrank_twoTriangleOrange_splineSpace_zero_zero,
    finrank_projected_twoTriangleOrange_splineSpace_zero_one]
  decide

end Eq1Counterexample

end Papers.arxiv_2307_09627
