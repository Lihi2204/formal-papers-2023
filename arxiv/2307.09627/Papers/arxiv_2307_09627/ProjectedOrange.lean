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

public import Papers.arxiv_2307_09627.OrangeDefs
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Projected Oranges and Simplicial Projection Structure

This module formalizes Section 2 of Maritza Sirvent, Tatyana
Sorokina, Nelly Villamizar, and Beihui Yuan, *Multivariate polynomial splines on generalized
oranges* (`arXiv:2307.09627v1`), proved under standard Lean axioms.

Given a medial-aligned `(k, i)`-orange `O` in `EuclideanSpace ℝ (Fin k)` (`IsMedialAligned hO`), we
project each face `σ ∈ O.faces` onto `EuclideanSpace ℝ (Fin i)` via `projFace hO.le`, prove affine
independence, join decompositions, dimension formulas, unique preimage characterizations both away
from and through `0`, intersection preservation across faces, and conclude that `projectedOrange`
is a geometric `(i, i)`-orange equal to the closed star of `{0}` whose facets correspond
bijectively to `O.facets` (`facetsEquiv`).

## Main declarations

- `Papers.arxiv_2307_09627.projFace`: finite vertex-set projection onto `ℝ^i` via `orangeProj`.
- `Papers.arxiv_2307_09627.IsMedialAligned.affineIndependent_projFace`,
  `Papers.arxiv_2307_09627.IsMedialAligned.image_orangeProj_convexHull_eq`,
  `Papers.arxiv_2307_09627.IsMedialAligned.dim_projFace_of_disjoint`,
  `Papers.arxiv_2307_09627.IsMedialAligned.dim_projFace_of_inter_nonempty`: affine independence,
  join formulas, and dimension identities under projection.
- `Papers.arxiv_2307_09627.IsMedialAligned.eq_of_mem_vertices_of_orangeProj_eq`,
  `Papers.arxiv_2307_09627.IsMedialAligned.existsUnique_mem_faces_projFace_eq_of_zero_notMem`:
  injectivity outside the medial simplex and unique preimage faces in `O`.
- `Papers.arxiv_2307_09627.IsMedialAligned.projectedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.facetsEquiv`,
  `Papers.arxiv_2307_09627.IsMedialAligned.isOrange_projectedOrange`,
  `Papers.arxiv_2307_09627.IsMedialAligned.isClosedStarOf_projectedOrange`: projected orange,
  facet bijection, `(i, i)`-orange structure, and closed-star property.

## Implementation notes

In the source paper, `X * Y` uses `∅ * {0} = {0}` when `σ ⊆ τ`; since `convexJoin ℝ ∅ {0} = ∅` in
`Mathlib`, we prove both `image_orangeProj_convexHull_of_inter_nonempty` (`(σ \ τ).Nonempty`) and
the unconditional `insert 0 (convexJoin ...)` formula `image_orangeProj_convexHull_eq`.

## Source correspondence

- `\label{eq:projOrange}`, `\label{prop:ProjectionIsSimplicial}` (`arXiv:2307.09627v1`, Eq. (3) &
  Prop. 2.1) — `projFace`, `IsMedialAligned.projectedOrange`,
  `IsMedialAligned.isOrange_projectedOrange`, `IsMedialAligned.isClosedStarOf_projectedOrange`
- `\label{lemma:lemma1_for_prop1}`,
  `\label{cor:cor1_for_lemma1_for_prop1}` (`arXiv:2307.09627v1`, Lemma 2.2, Eq. (6) & Cor. 2.3) —
  `IsMedialAligned.affineIndependent_projFace`, `IsMedialAligned.image_orangeProj_convexHull_eq`,
  `IsMedialAligned.dim_projFace_of_disjoint`, `IsMedialAligned.dim_projFace_of_inter_nonempty`,
  `IsMedialAligned.mem_image_projFace_of_subset`
- `\label{lemma:lemma2_for_prop1}`, `\label{cor:maximal_faces_1to1}` (`arXiv:2307.09627v1`,
  Lemma 2.4 & Cors. 2.5–2.7) — `IsMedialAligned.eq_of_mem_vertices_of_orangeProj_eq`,
  `IsMedialAligned.existsUnique_mem_faces_projFace_eq_of_zero_notMem`,
  `IsMedialAligned.existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset`,
  `IsMedialAligned.facetsEquiv`
- `\label{lemma:lemma3_for_prop1}`,
  `\label{lemma:lemma4_for_prop1}` (`arXiv:2307.09627v1`, Lemmas 2.8, 2.10 & Cor. 2.9) —
  `IsMedialAligned.image_orangeProj_convexHull_inter_of_medialSimplex_subset`,
  `IsMedialAligned.image_orangeProj_convexHull_inter_of_disjoint`,
  `IsMedialAligned.convexHull_inter_subset_of_mem_image_projFace`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex

/-! ### Face projection under `orangeProj` -/

/-- Projection of a finite vertex set `σ ⊆ ℝ^k` onto `ℝ^i` via `orangeProj hik`. -/
noncomputable def projFace {k i : ℕ} (hik : i ≤ k)
    (σ : Finset (EuclideanSpace ℝ (Fin k))) : Finset (EuclideanSpace ℝ (Fin i)) :=
  σ.image (orangeProj hik)

theorem projFace_def {k i : ℕ} (hik : i ≤ k) (σ : Finset (EuclideanSpace ℝ (Fin k))) :
    projFace hik σ = σ.image (orangeProj hik) := by rfl

@[simp] theorem coe_projFace {k i : ℕ} (hik : i ≤ k) (σ : Finset (EuclideanSpace ℝ (Fin k))) :
    (projFace hik σ : Set (EuclideanSpace ℝ (Fin i))) = orangeProj hik '' (σ : Set _) := by
  rw [projFace_def, Finset.coe_image]

@[simp] theorem mem_projFace_iff {k i : ℕ} {hik : i ≤ k} {σ : Finset (EuclideanSpace ℝ (Fin k))}
    {y : EuclideanSpace ℝ (Fin i)} :
    y ∈ projFace hik σ ↔ ∃ x ∈ σ, orangeProj hik x = y := by rw [projFace_def, Finset.mem_image]

@[simp] theorem projFace_empty {k i : ℕ} (hik : i ≤ k) : projFace hik ∅ = ∅ := by
  rw [projFace_def, Finset.image_empty]

@[simp] theorem projFace_singleton {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k)) :
    projFace hik {x} = {orangeProj hik x} := by rw [projFace_def, Finset.image_singleton]

@[simp] theorem projFace_nonempty_iff {k i : ℕ} {hik : i ≤ k}
    {σ : Finset (EuclideanSpace ℝ (Fin k))} : (projFace hik σ).Nonempty ↔ σ.Nonempty := by
  rw [projFace_def, Finset.image_nonempty]

theorem projFace_mono {k i : ℕ} {hik : i ≤ k} {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin k))}
    (h : σ₁ ⊆ σ₂) : projFace hik σ₁ ⊆ projFace hik σ₂ := by
  rw [projFace_def, projFace_def]; exact Finset.image_subset_image h

theorem projFace_union {k i : ℕ} (hik : i ≤ k) (σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin k))) :
    projFace hik (σ₁ ∪ σ₂) = projFace hik σ₁ ∪ projFace hik σ₂ := by
  rw [projFace_def, projFace_def, projFace_def, Finset.image_union]

/-- The convex hull of `projFace hik σ` equals `orangeProj hik '' convexHull ℝ σ`. -/
theorem convexHull_projFace {k i : ℕ} (hik : i ≤ k) (σ : Finset (EuclideanSpace ℝ (Fin k))) :
    convexHull ℝ (projFace hik σ : Set (EuclideanSpace ℝ (Fin i))) =
      orangeProj hik '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [coe_projFace]; exact ((orangeProj hik).toLinearMap.image_convexHull (σ : Set _)).symm

/-! ### Simplicial structure and facet bijection of projected oranges -/

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Every vector in `ker (orangeProj hO.le)` is a zero-sum combination of `hO.medialSimplex`. -/
private theorem exists_sum_zero_eq_of_mem_ker (halign : IsMedialAligned hO)
    {v : EuclideanSpace ℝ (Fin k)} (hv : orangeProj hO.le v = 0) :
    ∃ d : EuclideanSpace ℝ (Fin k) → ℝ,
      (∑ z ∈ hO.medialSimplex, d z = 0) ∧ ∑ z ∈ hO.medialSimplex, d z • z = v := by
  obtain ⟨z₀, hz₀⟩ := hO.medialSimplex_nonempty
  have hv_mem : v ∈ vectorSpan ℝ (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) := by
    rw [halign.vectorSpan_medialSimplex_eq_ker_orangeProj, LinearMap.mem_ker]; exact hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).mp
    ((vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hz₀)) ▸ hv_mem)
  refine ⟨fun z ↦ if z = z₀ then c z₀ - ∑ u ∈ hO.medialSimplex, c u else c z, ?_, ?_⟩
  · have herase : ∑ x ∈ hO.medialSimplex.erase z₀,
        (if x = z₀ then c z₀ - ∑ u ∈ hO.medialSimplex, c u else c x) =
        ∑ x ∈ hO.medialSimplex.erase z₀, c x := Finset.sum_congr rfl fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hx h).elim
    rw [← Finset.add_sum_erase _ _ hz₀, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, herase,
      ← Finset.add_sum_erase _ _ hz₀]; ring
  · have herase : ∑ x ∈ hO.medialSimplex.erase z₀,
        (if x = z₀ then c z₀ - ∑ u ∈ hO.medialSimplex, c u else c x) • x =
        ∑ x ∈ hO.medialSimplex.erase z₀, c x • x := Finset.sum_congr rfl fun x hx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hx h).elim]
    rw [← Finset.add_sum_erase _ _ hz₀]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, herase, sub_smul, sub_add_eq_add_sub,
      Finset.add_sum_erase hO.medialSimplex (fun x ↦ c x • x) hz₀]
    simpa only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] using hc

private theorem projFace_eq_zero_of_subset (halign : IsMedialAligned hO)
    {β : Finset (EuclideanSpace ℝ (Fin k))} (hβ : β.Nonempty) (hsub : β ⊆ hO.medialSimplex) :
    projFace hO.le β = {0} := by
  ext y; rw [mem_projFace_iff, Finset.mem_singleton]
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ halign.orangeProj_eq_zero (hsub hz), fun hy ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hβ
  exact ⟨z₀, hz₀, by rw [hy, halign.orangeProj_eq_zero (hsub hz₀)]⟩

@[simp, grind =]
theorem projFace_medialSimplex (halign : IsMedialAligned hO) :
    projFace hO.le hO.medialSimplex = {0} :=
  halign.projFace_eq_zero_of_subset hO.medialSimplex_nonempty Finset.Subset.rfl

/-- Any nonempty subset of the medial simplex has convex hull projecting onto `{0}` in `ℝ^i`. -/
theorem image_orangeProj_convexHull_of_subset_medialSimplex (halign : IsMedialAligned hO)
    {β : Finset (EuclideanSpace ℝ (Fin k))} (hβ : β.Nonempty) (hsub : β ⊆ hO.medialSimplex) :
    orangeProj hO.le '' convexHull ℝ (β : Set (EuclideanSpace ℝ (Fin k))) = {0} := by
  rw [← convexHull_projFace, halign.projFace_eq_zero_of_subset hβ hsub, Finset.coe_singleton,
    convexHull_singleton]

/-- For any face `σ ∈ O.faces`, the projections of vertices in `σ \ hO.medialSimplex` are linearly
independent in `EuclideanSpace ℝ (Fin i)`. -/
theorem linearIndependent_orangeProj_sdiff (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    LinearIndependent ℝ (fun p : (σ \ hO.medialSimplex : Finset _) ↦ orangeProj hO.le p.1) := by
  set τ := hO.medialSimplex; set α := σ \ τ
  have hind := O.indep (s := α ∪ τ) (O.down_closed (hO.union_medialSimplex_mem_faces hσ)
    (Finset.union_subset_union_left (Finset.sdiff_subset (s := σ) (t := τ)))
    (hO.medialSimplex_nonempty.mono subset_union_right))
  obtain ⟨z₀, hz₀⟩ := hO.medialSimplex_nonempty
  rw [Fintype.linearIndependent_iff]; intro c hc
  set w : EuclideanSpace ℝ (Fin k) := ∑ p : α, c p • (p.1 - z₀)
  obtain ⟨d, hd_sum, hd_eq⟩ := halign.exists_sum_zero_eq_of_mem_ker (v := w)
    (by simp only [w, map_sum, map_smul, map_sub, halign.orangeProj_eq_zero hz₀, sub_zero, hc])
  set μ₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦
    if hxα : x ∈ α then c ⟨x, hxα⟩ else -d x - (if x = z₀ then ∑ p : α, c p else 0)
  have hdisj : Disjoint α τ := Finset.sdiff_disjoint
  have hz₀_τ : z₀ ∈ τ := hz₀
  have hα_val : ∀ x (hx : x ∈ α), μ₀ x = c ⟨x, hx⟩ := fun x hx ↦ by simp [μ₀, hx]
  have hτ_val : ∀ x ∈ τ, μ₀ x = -d x - (if x = z₀ then ∑ p : α, c p else 0) := fun x hxτ ↦
    dite_eq_right_iff.mpr fun h ↦ ((Finset.disjoint_right.mp hdisj hxτ) h).elim
  have hμ_sum : ∑ x : (α ∪ τ : Finset _), μ₀ x.1 = 0 := by
    rw [Finset.sum_coe_sort (α ∪ τ) μ₀, Finset.sum_union hdisj,
      show ∑ x ∈ α, μ₀ x = ∑ p : α, c p by
        rw [← Finset.sum_attach α]; exact Finset.sum_congr rfl fun p _ ↦ hα_val p.1 p.2,
      Finset.sum_congr rfl hτ_val, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq' τ z₀, ite_eq_left_iff.mpr fun h ↦ (h hz₀_τ).elim, hd_sum]; ring
  have hμ_comb : ∑ x : (α ∪ τ : Finset _), μ₀ x.1 • (x : EuclideanSpace ℝ (Fin k)) = 0 := by
    rw [Finset.sum_coe_sort (α ∪ τ) (fun x ↦ μ₀ x • x), Finset.sum_union hdisj,
      show ∑ x ∈ α, μ₀ x • x = ∑ p : α, c p • p.1 by
        rw [← Finset.sum_attach α]
        exact Finset.sum_congr rfl fun p _ ↦ congrArg (· • p.1) (hα_val p.1 p.2),
      Finset.sum_congr rfl fun x hxτ ↦ congrArg (· • x) (hτ_val x hxτ)]
    simp only [sub_smul, neg_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_ite_eq' τ z₀, ite_eq_left_iff.mpr fun h ↦ (h hz₀_τ).elim]
    have hw_exp : w = (∑ p : α, c p • p.1) - (∑ p : α, c p) • z₀ := by
      simp only [w, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [show ∑ x ∈ τ, d x • x = w from hd_eq, hw_exp]; abel
  intro p
  simpa [μ₀, p.2] using affineIndependent_iff.mp hind Finset.univ (fun x ↦ μ₀ x.1) hμ_sum hμ_comb
    ⟨p.1, Finset.mem_union_left τ p.2⟩ (Finset.mem_univ _)

private theorem injOn_orangeProj_sdiff (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    InjOn (orangeProj hO.le) ((σ \ hO.medialSimplex : Finset _) : Set _) :=
  fun x hx y hy heq ↦ congrArg Subtype.val
    ((halign.linearIndependent_orangeProj_sdiff hσ).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq)

/-- If `σ` is disjoint from `hO.medialSimplex`, `projFace` agrees on `σ` and `σ \ medialSimplex`. -/
theorem projFace_eq_of_disjoint {σ : Finset (EuclideanSpace ℝ (Fin k))}
    (hdisj : Disjoint σ hO.medialSimplex) :
    projFace hO.le σ = projFace hO.le (σ \ hO.medialSimplex) := by
  rw [Finset.sdiff_eq_self_of_disjoint hdisj]

/-- If `σ` meets `hO.medialSimplex`, `projFace hO.le σ` equals `insert 0` of
`projFace hO.le (σ \ hO.medialSimplex)`. -/
theorem projFace_eq_insert_zero_of_inter_nonempty (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hinter : (σ ∩ hO.medialSimplex).Nonempty) :
    projFace hO.le σ = insert 0 (projFace hO.le (σ \ hO.medialSimplex)) := by
  conv_lhs => rw [(Finset.sdiff_union_inter σ hO.medialSimplex).symm]
  rw [projFace_union, halign.projFace_eq_zero_of_subset hinter Finset.inter_subset_right,
    Finset.union_comm, Finset.singleton_union]

/-- Zero belongs to `projFace hO.le (σ \ hO.medialSimplex)` for no face `σ ∈ O.faces`. -/
theorem zero_notMem_projFace_sdiff (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    (0 : EuclideanSpace ℝ (Fin i)) ∉ projFace hO.le (σ \ hO.medialSimplex) := fun h0 ↦
  let ⟨p, hp, hp0⟩ := mem_projFace_iff.mp h0
  (halign.linearIndependent_orangeProj_sdiff hσ).ne_zero ⟨p, hp⟩ hp0

/-- For every face `σ ∈ O.faces`, `projFace hO.le σ` is affinely independent in
`EuclideanSpace ℝ (Fin i)`. -/
theorem affineIndependent_projFace (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    AffineIndependent ℝ ((↑) : projFace hO.le σ → EuclideanSpace ℝ (Fin i)) := by
  set α := σ \ hO.medialSimplex
  let g : Option α → EuclideanSpace ℝ (Fin i) := fun o ↦ o.elim 0 (fun p ↦ orangeProj hO.le p.1)
  have hg_aff : AffineIndependent ℝ g := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ g none]
    let e : {o : Option α // o ≠ none} ≃ α :=
      { toFun := fun o ↦ o.1.get (Option.isSome_iff_ne_none.mpr o.2)
        invFun := fun p ↦ ⟨some p, Option.some_ne_none p⟩
        left_inv := fun ⟨o, ho⟩ ↦ by cases o with | none => exact (ho rfl).elim | some _ => rfl
        right_inv := fun _ ↦ rfl }
    rw [show (fun o : {o : Option α // o ≠ none} ↦ g o -ᵥ g none) =
      (fun p : α ↦ orangeProj hO.le p.1) ∘ e from
      funext fun ⟨o, ho⟩ ↦ by cases o with | none => exact (ho rfl).elim | some _ => simp [g, e]]
    exact (halign.linearIndependent_orangeProj_sdiff hσ).comp e e.injective
  have hsub : ∀ y : projFace hO.le σ, ∃ o : Option α, g o = y.1 := fun ⟨_, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_projFace_iff.mp hy
    exact if hxτ : x ∈ hO.medialSimplex then ⟨none, (halign.orangeProj_eq_zero hxτ).symm⟩
      else ⟨some ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxτ⟩⟩, rfl⟩
  let f : projFace hO.le σ → Option α := fun y ↦ (hsub y).choose
  rw [show ((↑) : projFace hO.le σ → EuclideanSpace ℝ (Fin i)) = g ∘ f from
    funext fun y ↦ (hsub y).choose_spec.symm]
  exact hg_aff.comp_embedding ⟨f, fun y₁ y₂ h ↦ Subtype.ext <| by
    rw [← (hsub y₁).choose_spec, ← (hsub y₂).choose_spec]; exact congrArg g h⟩

/-- Join decomposition of `orangeProj '' convexHull ℝ σ` when `σ` is disjoint from
`hO.medialSimplex`. -/
theorem image_orangeProj_convexHull_of_disjoint
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hdisj : Disjoint σ hO.medialSimplex) :
    orangeProj hO.le '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin k))) =
      orangeProj hO.le '' convexHull ℝ ((σ \ hO.medialSimplex : Finset _) : Set _) := by
  rw [Finset.sdiff_eq_self_of_disjoint hdisj]

/-- Join decomposition of `orangeProj '' convexHull ℝ σ` when `σ` meets `hO.medialSimplex` and
also contains at least one vertex outside `hO.medialSimplex`. -/
theorem image_orangeProj_convexHull_of_inter_nonempty (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hinter : (σ ∩ hO.medialSimplex).Nonempty)
    (hsdiff : (σ \ hO.medialSimplex).Nonempty) :
    orangeProj hO.le '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin k))) =
      convexJoin ℝ
        (orangeProj hO.le ''
          convexHull ℝ ((σ \ hO.medialSimplex : Finset _) : Set (EuclideanSpace ℝ (Fin k))))
        {0} := by
  have hsplit : (σ : Set (EuclideanSpace ℝ (Fin k))) =
      ((σ \ hO.medialSimplex : Finset _) : Set _) ∪ ((σ ∩ hO.medialSimplex : Finset _) : Set _) :=
    by rw [← Finset.coe_union, Finset.sdiff_union_inter]
  rw [hsplit, convexHull_union (Finset.coe_nonempty.mpr hsdiff) (Finset.coe_nonempty.mpr hinter),
    image_orangeProj_convexJoin,
    halign.image_orangeProj_convexHull_of_subset_medialSimplex hinter Finset.inter_subset_right]

/-- Unconditional join formula for `orangeProj '' convexHull ℝ σ` across all faces `σ ∈ O.faces`. -/
theorem image_orangeProj_convexHull_eq (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    orangeProj hO.le '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin k))) =
      if Disjoint σ hO.medialSimplex then
        orangeProj hO.le '' convexHull ℝ ((σ \ hO.medialSimplex : Finset _) : Set _)
      else insert 0 (convexJoin ℝ
        (orangeProj hO.le '' convexHull ℝ ((σ \ hO.medialSimplex : Finset _) : Set _)) {0}) := by
  split_ifs with hdisj
  · exact image_orangeProj_convexHull_of_disjoint hdisj
  · have hinter := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
    rcases (σ \ hO.medialSimplex).eq_empty_or_nonempty with hemp | hsdiff
    · simp only [hemp, Finset.coe_empty, convexHull_empty, Set.image_empty, convexJoin_empty_left,
        insert_empty_eq]
      exact halign.image_orangeProj_convexHull_of_subset_medialSimplex
        (O.nonempty_of_mem_faces hσ) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    · rw [halign.image_orangeProj_convexHull_of_inter_nonempty hinter hsdiff, Set.insert_eq_of_mem]
      exact subset_convexJoin_right (((Finset.coe_nonempty.mpr hsdiff).convexHull).image _)
        (Set.mem_singleton 0)

/-- When `σ ∈ O.faces` is disjoint from `hO.medialSimplex`, `projFace hO.le σ` has the same vertex
cardinality as `σ`. -/
theorem card_projFace_of_disjoint (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces)
    (hdisj : Disjoint σ hO.medialSimplex) : (projFace hO.le σ).card = σ.card := by
  rw [projFace_eq_of_disjoint hdisj, projFace_def,
    Finset.card_image_of_injOn (halign.injOn_orangeProj_sdiff hσ),
    Finset.sdiff_eq_self_of_disjoint hdisj]

/-- When `σ ∈ O.faces` is disjoint from `hO.medialSimplex`, `projFace hO.le σ` and `σ` have the
same combinatorial simplex dimension. -/
theorem dim_projFace_of_disjoint (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces)
    (hdisj : Disjoint σ hO.medialSimplex) : (projFace hO.le σ).card - 1 = σ.card - 1 := by
  rw [halign.card_projFace_of_disjoint hσ hdisj]

/-- When `σ ∈ O.faces` meets `hO.medialSimplex`, `(projFace hO.le σ).card` equals
`σ.card + 1 - (σ ∩ hO.medialSimplex).card`. -/
theorem card_projFace_of_inter_nonempty (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces)
    (hinter : (σ ∩ hO.medialSimplex).Nonempty) :
    (projFace hO.le σ).card = σ.card + 1 - (σ ∩ hO.medialSimplex).card := by
  rw [halign.projFace_eq_insert_zero_of_inter_nonempty hinter,
    Finset.card_insert_of_notMem (halign.zero_notMem_projFace_sdiff hσ),
    projFace_def, Finset.card_image_of_injOn (halign.injOn_orangeProj_sdiff hσ)]
  have := Finset.card_sdiff_add_card_inter σ hO.medialSimplex
  have : 1 ≤ (σ ∩ hO.medialSimplex).card := Finset.card_pos.mpr hinter; omega

/-- When `σ ∈ O.faces` meets `hO.medialSimplex`, the simplex dimension `(projFace hO.le σ).card - 1`
equals `(σ.card - 1) - ((σ ∩ hO.medialSimplex).card - 1)`. -/
theorem dim_projFace_of_inter_nonempty (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces)
    (hinter : (σ ∩ hO.medialSimplex).Nonempty) :
    (projFace hO.le σ).card - 1 = (σ.card - 1) - ((σ ∩ hO.medialSimplex).card - 1) := by
  rw [halign.card_projFace_of_inter_nonempty hσ hinter]
  have : (σ ∩ hO.medialSimplex).card ≤ σ.card := Finset.card_le_card Finset.inter_subset_left
  have : 1 ≤ (σ ∩ hO.medialSimplex).card := Finset.card_pos.mpr hinter; omega

/-- Every element of `projFace hO.le '' O.faces` is nonempty and affinely independent. -/
theorem affineIndependent_of_mem_image_projFace (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ projFace hO.le '' O.faces) :
    ω.Nonempty ∧ AffineIndependent ℝ ((↑) : ω → EuclideanSpace ℝ (Fin i)) :=
  let ⟨_σ, hσ, h⟩ := hω
  h ▸ ⟨projFace_nonempty_iff.mpr (O.nonempty_of_mem_faces hσ), halign.affineIndependent_projFace hσ⟩

/-- Every nonempty subset of an element of `projFace hik '' O.faces` also belongs to
`projFace hik '' O.faces`. -/
theorem mem_image_projFace_of_subset {hik : i ≤ k} {ω ω' : Finset (EuclideanSpace ℝ (Fin i))}
    (hω : ω ∈ projFace hik '' O.faces) (hsub : ω' ⊆ ω) (hne : ω'.Nonempty) :
    ω' ∈ projFace hik '' O.faces := by
  obtain ⟨σ, hσ, rfl⟩ := hω; rw [projFace_def] at hsub
  obtain ⟨σ', hσ'σ, rfl⟩ := Finset.subset_image_iff.mp hsub
  exact ⟨σ', O.down_closed hσ hσ'σ (Finset.image_nonempty.mp hne), rfl⟩

/-- Core intersection helper: if `σ₁, σ₂ ∈ O.faces` both contain `hO.medialSimplex`, and
`a₁ ∈ convexHull ℝ σ₁`, `a₂ ∈ convexHull ℝ σ₂` satisfy `orangeProj hO.le a₁ = orangeProj hO.le a₂`,
then `a₁ ∈ convexHull ℝ (σ₁ ∩ σ₂)`. -/
private theorem mem_convexHull_inter_of_orangeProj_eq (halign : IsMedialAligned hO)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin k))} (hσ₁ : σ₁ ∈ O.faces) (hσ₂ : σ₂ ∈ O.faces)
    (hτ₁ : hO.medialSimplex ⊆ σ₁) (hτ₂ : hO.medialSimplex ⊆ σ₂) {a₁ a₂ : EuclideanSpace ℝ (Fin k)}
    (ha₁ : a₁ ∈ convexHull ℝ (σ₁ : Set _)) (ha₂ : a₂ ∈ convexHull ℝ (σ₂ : Set _))
    (heq : orangeProj hO.le a₁ = orangeProj hO.le a₂) :
    a₁ ∈ convexHull ℝ ((σ₁ : Set _) ∩ (σ₂ : Set _)) := by
  set τ := hO.medialSimplex
  obtain ⟨w₁, hw₁₀, hw₁₁, ha₁_eq⟩ := Finset.mem_convexHull'.mp ha₁
  obtain ⟨w₂, hw₂₀, hw₂₁, ha₂_eq⟩ := Finset.mem_convexHull'.mp ha₂
  obtain ⟨w, hw_sum, hw_eq⟩ := halign.exists_sum_zero_eq_of_mem_ker
    (by rw [map_sub, heq, sub_self] : orangeProj hO.le (a₁ - a₂) = 0)
  set wPos : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ max (-w z) 0
  set wNeg : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ max (w z) 0
  have hw_diff : ∀ z, wPos z - wNeg z = -w z := fun z ↦ by
    simp only [wPos, wNeg]; rcases le_total 0 (w z) with hwz | hwz
    · rw [max_eq_right (by linarith), max_eq_left hwz, zero_sub]
    · rw [max_eq_left (by linarith), max_eq_right hwz, sub_zero]
  have hsum_eq : ∑ z ∈ τ, wPos z = ∑ z ∈ τ, wNeg z := by
    have : ∑ z ∈ τ, (wPos z - wNeg z) = 0 := by
      simp only [hw_diff, Finset.sum_neg_distrib]
      change -(∑ z ∈ hO.medialSimplex, w z) = 0; rw [hw_sum, neg_zero]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at this
  set S : ℝ := 1 + ∑ z ∈ τ, wPos z
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ z ∈ τ, wPos z := Finset.sum_nonneg fun z _ ↦ le_max_right _ _; linarith
  set u : EuclideanSpace ℝ (Fin k) := S⁻¹ • (a₁ + ∑ z ∈ τ, wPos z • z)
  have hu_eq : u = S⁻¹ • (a₂ + ∑ z ∈ τ, wNeg z • z) := by
    dsimp only [u]; congr 1
    have hvec : ∑ z ∈ τ, wPos z • z - ∑ z ∈ τ, wNeg z • z = a₂ - a₁ := by
      rw [← Finset.sum_sub_distrib]; simp_rw [← sub_smul, hw_diff, neg_smul, Finset.sum_neg_distrib]
      rw [show (∑ z ∈ τ, w z • z) = a₁ - a₂ from hw_eq, neg_sub]
    exact eq_of_sub_eq_zero (calc (a₁ + ∑ z ∈ τ, wPos z • z) - (a₂ + ∑ z ∈ τ, wNeg z • z)
      _ = (a₁ - a₂) + (∑ z ∈ τ, wPos z • z - ∑ z ∈ τ, wNeg z • z) := by abel
      _ = (a₁ - a₂) + (a₂ - a₁) := by rw [hvec]
      _ = 0 := by abel)
  set μ₁ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ S⁻¹ * (w₁ x + if x ∈ τ then wPos x else 0)
  have hμ₁₀ : ∀ x ∈ σ₁, 0 ≤ μ₁ x := fun x hx ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le)
    (add_nonneg (hw₁₀ x hx) (by split_ifs <;> [exact le_max_right _ _; exact le_rfl]))
  have hμ₁₁ : ∑ x ∈ σ₁, μ₁ x = 1 := by
    simp only [μ₁, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hτ₁, hw₁₁]; exact inv_mul_cancel₀ hS_pos.ne'
  have hμ₁_comb : ∑ x ∈ σ₁, μ₁ x • x = u := by
    simp only [μ₁, mul_smul]; rw [← Finset.smul_sum]
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hτ₁, ha₁_eq, u]
  have hu_σ₁ : u ∈ convexHull ℝ (σ₁ : Set _) :=
    Finset.mem_convexHull'.mpr ⟨μ₁, hμ₁₀, hμ₁₁, hμ₁_comb⟩
  have hu_σ₂ : u ∈ convexHull ℝ (σ₂ : Set _) := by
    set μ₂ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ S⁻¹ * (w₂ x + if x ∈ τ then wNeg x else 0)
    refine Finset.mem_convexHull'.mpr ⟨μ₂, fun x hx ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le)
      (add_nonneg (hw₂₀ x hx) (by split_ifs <;> [exact le_max_right _ _; exact le_rfl])), ?_, ?_⟩
    · simp only [μ₂, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hτ₂, hw₂₁, ← hsum_eq]; exact inv_mul_cancel₀ hS_pos.ne'
    · simp only [μ₂, mul_smul]; rw [← Finset.smul_sum]
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hτ₂, ha₂_eq, hu_eq]
  have hu_inter : u ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset _) : Set _) :=
    Finset.coe_inter σ₁ σ₂ ▸ O.inter_subset_convexHull hσ₁ hσ₂ ⟨hu_σ₁, hu_σ₂⟩
  obtain ⟨ν, _, hν₁, hν_comb⟩ := Finset.mem_convexHull'.mp hu_inter
  set ν' : σ₁ → ℝ := fun x ↦ if (x : EuclideanSpace ℝ (Fin k)) ∈ σ₁ ∩ σ₂ then ν x else 0
  set μ₁' : σ₁ → ℝ := fun x ↦ μ₁ x
  have hν'_sum : ∑ x : σ₁, ν' x = 1 := by
    rw [Finset.sum_coe_sort σ₁ (fun x ↦ if x ∈ σ₁ ∩ σ₂ then ν x else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.inter_subset_left, hν₁]
  have hμ₁'_sum : ∑ x : σ₁, μ₁' x = 1 := by rw [Finset.sum_coe_sort σ₁ μ₁, hμ₁₁]
  have hν'_comb : ∑ x : σ₁, ν' x • (x : EuclideanSpace ℝ (Fin k)) =
      ∑ x : σ₁, μ₁' x • (x : EuclideanSpace ℝ (Fin k)) := by
    rw [Finset.sum_coe_sort σ₁ (fun x ↦ (if x ∈ σ₁ ∩ σ₂ then ν x else 0) • x),
      Finset.sum_coe_sort σ₁ (fun x ↦ μ₁ x • x), hμ₁_comb]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr Finset.inter_subset_left, hν_comb]
  have hcoeff_eq : ∀ x ∈ σ₁, x ∉ σ₁ ∩ σ₂ → w₁ x = 0 := fun x hx₁ hx12 ↦ by
    have hzero := sub_eq_zero.mp <| affineIndependent_iff.mp (O.indep hσ₁) Finset.univ
      (fun y ↦ μ₁' y - ν' y) (by rw [Finset.sum_sub_distrib, hμ₁'_sum, hν'_sum, sub_self])
      (by simp only [sub_smul, Finset.sum_sub_distrib, hν'_comb, sub_self])
      ⟨x, hx₁⟩ (Finset.mem_univ _)
    have hxτ : x ∉ τ := fun h ↦ hx12 (Finset.mem_inter.mpr ⟨hτ₁ h, hτ₂ h⟩)
    simpa only [μ₁', ν', μ₁, hx12, hxτ, ↓reduceIte, add_zero, mul_eq_zero,
      inv_eq_zero, hS_pos.ne', false_or] using hzero
  rw [← Finset.coe_inter, Finset.mem_convexHull']
  exact ⟨w₁, fun x hx ↦ hw₁₀ x (Finset.mem_of_mem_inter_left hx),
    hw₁₁ ▸ Finset.sum_subset Finset.inter_subset_left hcoeff_eq,
    ha₁_eq ▸ Finset.sum_subset Finset.inter_subset_left fun x hx₁ hx12 ↦ by
      rw [hcoeff_eq x hx₁ hx12, zero_smul]⟩

/-- Two vertices of `O` outside `hO.medialSimplex` having the same `orangeProj` image are equal. -/
theorem eq_of_mem_vertices_of_orangeProj_eq (halign : IsMedialAligned hO)
    {v₁ v₂ : EuclideanSpace ℝ (Fin k)} (hv₁ : v₁ ∈ O.vertices) (hv₂ : v₂ ∈ O.vertices)
    (hv₁τ : v₁ ∉ hO.medialSimplex) (_hv₂τ : v₂ ∉ hO.medialSimplex)
    (heq : orangeProj hO.le v₁ = orangeProj hO.le v₂) : v₁ = v₂ := by
  set σ₁ := {v₁} ∪ hO.medialSimplex; set σ₂ := {v₂} ∪ hO.medialSimplex
  have hσ₁ : σ₁ ∈ O.faces := hO.union_medialSimplex_mem_faces hv₁
  have hσ₂ : σ₂ ∈ O.faces := hO.union_medialSimplex_mem_faces hv₂
  have hv₁_mem : v₁ ∈ convexHull ℝ ((σ₁ : Set _) ∩ (σ₂ : Set _)) :=
    halign.mem_convexHull_inter_of_orangeProj_eq hσ₁ hσ₂ subset_union_right subset_union_right
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_union_left _ (mem_singleton_self v₁))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_union_left _ (mem_singleton_self v₂)))) heq
  have hinter_face : σ₁ ∩ σ₂ ∈ O.faces := O.down_closed hσ₁ Finset.inter_subset_left
    (hO.medialSimplex_nonempty.mono (Finset.subset_inter subset_union_right subset_union_right))
  rw [← Finset.coe_inter, O.vertex_mem_convexHull_iff hv₁ hinter_face] at hv₁_mem
  exact (Finset.mem_union.mp (Finset.mem_of_mem_inter_right hv₁_mem)).elim
    Finset.mem_singleton.mp fun h ↦ (hv₁τ h).elim

/-- For a face `σ ∈ O.faces`, `0 ∈ projFace hO.le σ` if and only if `σ` meets `hO.medialSimplex`. -/
theorem zero_mem_projFace_iff (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    (0 : EuclideanSpace ℝ (Fin i)) ∈ projFace hO.le σ ↔ (σ ∩ hO.medialSimplex).Nonempty := by
  refine ⟨fun h0 ↦ ?_, fun hinter ↦ by
    rw [halign.projFace_eq_insert_zero_of_inter_nonempty hinter]; exact Finset.mem_insert_self 0 _⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
  exact halign.zero_notMem_projFace_sdiff hσ (projFace_eq_of_disjoint hemp ▸ h0)

/-- Any face `α ∈ O.faces` projecting to `ω` with `0 ∉ ω` is disjoint from `hO.medialSimplex`. -/
theorem disjoint_medialSimplex_of_projFace_eq_of_zero_notMem (halign : IsMedialAligned hO)
    {α : Finset (EuclideanSpace ℝ (Fin k))} {ω : Finset (EuclideanSpace ℝ (Fin i))}
    (hα : α ∈ O.faces) (hproj : projFace hO.le α = ω) (h0 : (0 : EuclideanSpace ℝ (Fin i)) ∉ ω) :
    Disjoint α hO.medialSimplex := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  exact fun hinter ↦ h0 (hproj ▸ (halign.zero_mem_projFace_iff hα).mpr hinter)

/-- For `ω ∈ projFace hO.le '' O.faces`, `0 ∈ convexHull ℝ ω` if and only if `0 ∈ ω`. -/
theorem zero_mem_convexHull_iff_mem (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ projFace hO.le '' O.faces) :
    (0 : EuclideanSpace ℝ (Fin i)) ∈ convexHull ℝ (ω : Set _) ↔ 0 ∈ ω := by
  refine ⟨fun h0_hull ↦ ?_, fun h0 ↦ subset_convexHull ℝ _ h0⟩
  obtain ⟨σ, hσ, rfl⟩ := hω; by_contra h0_notMem
  have hdisj := halign.disjoint_medialSimplex_of_projFace_eq_of_zero_notMem hσ rfl h0_notMem
  rw [convexHull_projFace] at h0_hull; obtain ⟨x, hx, hx0⟩ := h0_hull
  obtain ⟨w, _, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hsdiff_eq : σ \ hO.medialSimplex = σ := Finset.sdiff_eq_self_of_disjoint hdisj
  have hcomb : ∑ p : (σ \ hO.medialSimplex : Finset _), w p.1 • orangeProj hO.le p.1 = 0 := by
    rw [Finset.sum_coe_sort (σ \ hO.medialSimplex) (fun p ↦ w p • orangeProj hO.le p), hsdiff_eq]
    simpa [map_sum, map_smul] using hx0
  have hsum0 : ∑ p ∈ σ, w p = 0 := Finset.sum_eq_zero fun p hp ↦
    Fintype.linearIndependent_iff.mp (halign.linearIndependent_orangeProj_sdiff hσ)
      (fun q ↦ w q.1) hcomb ⟨p, hsdiff_eq.symm ▸ hp⟩
  linarith

/-- Equivalent negated form: for `ω ∈ projFace hO.le '' O.faces`, `0 ∉ ω` iff
`0 ∉ convexHull ℝ ω`. -/
theorem zero_notMem_iff_notMem_convexHull (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ projFace hO.le '' O.faces) :
    (0 : EuclideanSpace ℝ (Fin i)) ∉ ω ↔
      (0 : EuclideanSpace ℝ (Fin i)) ∉ convexHull ℝ (ω : Set _) :=
  (halign.zero_mem_convexHull_iff_mem hω).symm.not

/-- Every projected face `ω` not containing `0` has a unique preimage face `α ∈ O.faces`. -/
theorem existsUnique_mem_faces_projFace_eq_of_zero_notMem (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ projFace hO.le '' O.faces)
    (h0 : (0 : EuclideanSpace ℝ (Fin i)) ∉ ω) :
    ∃! α, α ∈ O.faces ∧ projFace hO.le α = ω := by
  obtain ⟨α, hα, hα_eq⟩ := hω
  refine ⟨α, ⟨hα, hα_eq⟩, fun α' ⟨hα', hα'_eq⟩ ↦ ?_⟩
  have hdisj := halign.disjoint_medialSimplex_of_projFace_eq_of_zero_notMem hα hα_eq h0
  have hdisj' := halign.disjoint_medialSimplex_of_projFace_eq_of_zero_notMem hα' hα'_eq h0
  have hsub_dir : ∀ {s t : Finset (EuclideanSpace ℝ (Fin k))},
      s ∈ O.faces → t ∈ O.faces → Disjoint s hO.medialSimplex → Disjoint t hO.medialSimplex →
      projFace hO.le s = projFace hO.le t → s ⊆ t := fun hs ht hds hdt heq_proj x hxs ↦ by
    obtain ⟨y, hyt, hyx⟩ := mem_projFace_iff.mp (heq_proj ▸ mem_projFace_iff.mpr ⟨x, hxs, rfl⟩)
    exact halign.eq_of_mem_vertices_of_orangeProj_eq
      (O.down_closed hs (singleton_subset_iff.mpr hxs) (singleton_nonempty x))
      (O.down_closed ht (singleton_subset_iff.mpr hyt) (singleton_nonempty y))
      (Finset.disjoint_left.mp hds hxs) (Finset.disjoint_left.mp hdt hyt) hyx.symm ▸ hyt
  exact Finset.Subset.antisymm (hsub_dir hα' hα hdisj' hdisj (hα'_eq.trans hα_eq.symm))
    (hsub_dir hα hα' hdisj hdisj' (hα_eq.trans hα'_eq.symm))

/-- Every projected face `ω` containing `0` has a unique preimage face `σ ∈ O.faces` that contains
`hO.medialSimplex`. -/
theorem existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset
    (halign : IsMedialAligned hO) {ω : Finset (EuclideanSpace ℝ (Fin i))}
    (hω : ω ∈ projFace hO.le '' O.faces) (h0 : (0 : EuclideanSpace ℝ (Fin i)) ∈ ω) :
    ∃! σ, σ ∈ O.faces ∧ projFace hO.le σ = ω ∧ hO.medialSimplex ⊆ σ := by
  set θ := ω.erase 0
  rcases θ.eq_empty_or_nonempty with hθ_emp | hθ_ne
  · have hω_zero : ω = {0} := by
      have hins : ω = insert 0 θ := (Finset.insert_erase h0).symm; rw [hins, hθ_emp]; rfl
    refine ⟨hO.medialSimplex, ⟨hO.medialSimplex_mem_faces,
      by rw [halign.projFace_medialSimplex, hω_zero], Finset.Subset.rfl⟩,
      fun σ' ⟨hσ', hproj', hsub'⟩ ↦ Finset.Subset.antisymm (fun x hx ↦ ?_) hsub'⟩
    by_contra hxτ
    have : orangeProj hO.le x ∈ projFace hO.le σ' := mem_projFace_iff.mpr ⟨x, hx, rfl⟩
    rw [hproj', hω_zero, Finset.mem_singleton] at this
    exact halign.zero_notMem_projFace_sdiff hσ'
      (mem_projFace_iff.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxτ⟩, this⟩)
  · obtain ⟨α, ⟨hα, hα_proj⟩, hα_uniq⟩ := halign.existsUnique_mem_faces_projFace_eq_of_zero_notMem
      (mem_image_projFace_of_subset hω (Finset.erase_subset 0 ω) hθ_ne) (Finset.notMem_erase 0 ω)
    refine ⟨α ∪ hO.medialSimplex, ⟨hO.union_medialSimplex_mem_faces hα, by
      rw [projFace_union, hα_proj, halign.projFace_medialSimplex, Finset.union_comm,
        Finset.singleton_union, Finset.insert_erase h0], subset_union_right⟩,
      fun σ' ⟨hσ', hproj', hsub'⟩ ↦ ?_⟩
    set α' := σ' \ hO.medialSimplex
    have hα'_proj : projFace hO.le α' = θ := by
      have hins := halign.projFace_eq_insert_zero_of_inter_nonempty
        (hO.medialSimplex_nonempty.mono (Finset.subset_inter hsub' Finset.Subset.rfl))
      rw [hproj'] at hins
      simpa [θ, Finset.erase_insert (halign.zero_notMem_projFace_sdiff hσ')] using
        (congrArg (fun s ↦ s.erase 0) hins).symm
    rw [← Finset.sdiff_union_of_subset hsub']
    exact congrArg (· ∪ hO.medialSimplex) <| hα_uniq α'
      ⟨O.down_closed hσ' Finset.sdiff_subset (projFace_nonempty_iff.mp (hα'_proj ▸ hθ_ne)),
        hα'_proj⟩

/-- For any two faces `σ₁, σ₂ ∈ O.faces` containing `hO.medialSimplex`, `orangeProj` commutes with
intersection of convex hulls. -/
theorem image_orangeProj_convexHull_inter_of_medialSimplex_subset
    (halign : IsMedialAligned hO) {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin k))}
    (hσ₁ : σ₁ ∈ O.faces) (hσ₂ : σ₂ ∈ O.faces)
    (hτ₁ : hO.medialSimplex ⊆ σ₁) (hτ₂ : hO.medialSimplex ⊆ σ₂) :
    (orangeProj hO.le '' convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin k)))) ∩
      (orangeProj hO.le '' convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin k)))) =
      orangeProj hO.le '' convexHull ℝ ((σ₁ ∩ σ₂ : Finset _) : Set _) :=
  Subset.antisymm (fun _ ⟨⟨a₁, ha₁, h1⟩, ⟨_a₂, ha₂, h2⟩⟩ ↦ ⟨a₁, Finset.coe_inter σ₁ σ₂ ▸
    halign.mem_convexHull_inter_of_orangeProj_eq hσ₁ hσ₂ hτ₁ hτ₂ ha₁ ha₂ (h1.trans h2.symm), h1⟩)
    (subset_inter (image_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (image_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))

/-- For any two faces `σ₁, σ₂ ∈ O.faces` containing `hO.medialSimplex`, `projFace` commutes with
vertex-set intersection. -/
theorem projFace_inter_of_medialSimplex_subset
    (halign : IsMedialAligned hO) {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin k))}
    (hσ₁ : σ₁ ∈ O.faces) (hσ₂ : σ₂ ∈ O.faces)
    (hτ₁ : hO.medialSimplex ⊆ σ₁) (hτ₂ : hO.medialSimplex ⊆ σ₂) :
    projFace hO.le σ₁ ∩ projFace hO.le σ₂ = projFace hO.le (σ₁ ∩ σ₂) := by
  refine Finset.Subset.antisymm (fun y hy ↦ ?_) (Finset.subset_inter
    (projFace_mono Finset.inter_subset_left) (projFace_mono Finset.inter_subset_right))
  obtain ⟨x₁, hx₁, rfl⟩ := mem_projFace_iff.mp (Finset.mem_of_mem_inter_left hy)
  obtain ⟨x₂, hx₂, hx21⟩ := mem_projFace_iff.mp (Finset.mem_of_mem_inter_right hy)
  if hx₁τ : x₁ ∈ hO.medialSimplex then
    exact mem_projFace_iff.mpr ⟨x₁, Finset.mem_inter.mpr ⟨hx₁, hτ₂ hx₁τ⟩, rfl⟩
  else if hx₂τ : x₂ ∈ hO.medialSimplex then
    exact mem_projFace_iff.mpr ⟨x₂, Finset.mem_inter.mpr ⟨hτ₁ hx₂τ, hx₂⟩, hx21⟩
  else
    exact mem_projFace_iff.mpr ⟨x₁, Finset.mem_inter.mpr ⟨hx₁,
      halign.eq_of_mem_vertices_of_orangeProj_eq
        (O.down_closed hσ₁ (singleton_subset_iff.mpr hx₁) (singleton_nonempty x₁))
        (O.down_closed hσ₂ (singleton_subset_iff.mpr hx₂) (singleton_nonempty x₂))
        hx₁τ hx₂τ hx21.symm ▸ hx₂⟩, rfl⟩

/-- If `α, σ ∈ O.faces` and `α` is disjoint from `hO.medialSimplex`, then `orangeProj` commutes with
intersection of the convex hulls of `α` and `σ`. -/
theorem image_orangeProj_convexHull_inter_of_disjoint
    (halign : IsMedialAligned hO) {α σ : Finset (EuclideanSpace ℝ (Fin k))}
    (hα : α ∈ O.faces) (hσ : σ ∈ O.faces) (hdisj : Disjoint α hO.medialSimplex) :
    (orangeProj hO.le '' convexHull ℝ (α : Set (EuclideanSpace ℝ (Fin k)))) ∩
      (orangeProj hO.le '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin k)))) =
      orangeProj hO.le '' convexHull ℝ ((α ∩ σ : Finset _) : Set _) := by
  refine Subset.antisymm (fun b ⟨hbα, hbσ⟩ ↦ ?_) (subset_inter
    (Set.image_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
    (Set.image_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))
  have hb_inter : b ∈
      (orangeProj hO.le '' convexHull ℝ ((α ∪ hO.medialSimplex : Finset _) : Set _)) ∩
        (orangeProj hO.le '' convexHull ℝ ((σ ∪ hO.medialSimplex : Finset _) : Set _)) :=
    ⟨Set.image_mono (convexHull_mono (Finset.coe_subset.mpr subset_union_left)) hbα,
      Set.image_mono (convexHull_mono (Finset.coe_subset.mpr subset_union_left)) hbσ⟩
  rw [halign.image_orangeProj_convexHull_inter_of_medialSimplex_subset
    (hO.union_medialSimplex_mem_faces hα) (hO.union_medialSimplex_mem_faces hσ)
    subset_union_right subset_union_right,
    (Finset.inter_union_distrib_right α σ hO.medialSimplex).symm] at hb_inter
  rcases (α ∩ σ).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.empty_union, halign.image_orangeProj_convexHull_of_subset_medialSimplex
      hO.medialSimplex_nonempty Finset.Subset.rfl, Set.mem_singleton_iff] at hb_inter
    subst hb_inter; rw [← convexHull_projFace] at hbα
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr
      ((halign.zero_mem_projFace_iff hα).mp
        ((halign.zero_mem_convexHull_iff_mem ⟨α, hα, rfl⟩).mp hbα)) hdisj).elim
  · have hsub_sdiff : ((α ∩ σ) ∪ hO.medialSimplex) \ hO.medialSimplex = α ∩ σ :=
      Finset.union_sdiff_cancel_right (hdisj.mono_left Finset.inter_subset_left)
    have hinter_τ : (((α ∩ σ) ∪ hO.medialSimplex) ∩ hO.medialSimplex).Nonempty := by
      rw [Finset.inter_eq_right.mpr subset_union_right]; exact hO.medialSimplex_nonempty
    rw [halign.image_orangeProj_convexHull_of_inter_nonempty hinter_τ (by rwa [hsub_sdiff]),
      hsub_sdiff, mem_convexJoin] at hb_inter
    obtain ⟨b', hb', z, hz, u, _, _, _, _, hb_comb⟩ := hb_inter
    rw [Set.mem_singleton_iff] at hz; subst hz; simp only [smul_zero, add_zero] at hb_comb
    obtain ⟨x, hx, rfl⟩ := hbα
    obtain ⟨x', hx', rfl⟩ :=
      Set.image_mono (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hb'
    obtain ⟨c, _, hc₁, rfl⟩ := Finset.mem_convexHull'.mp hx
    obtain ⟨c', _, hc'₁, rfl⟩ := Finset.mem_convexHull'.mp hx'
    have hsdiff_α : α \ hO.medialSimplex = α := Finset.sdiff_eq_self_of_disjoint hdisj
    have hrel : ∑ p : (α \ hO.medialSimplex : Finset _),
        (c p.1 - u * c' p.1) • orangeProj hO.le p.1 = 0 := by
      rw [Finset.sum_coe_sort (α \ hO.medialSimplex)
        (fun p ↦ (c p - u * c' p) • orangeProj hO.le p), hsdiff_α]
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]; rw [← Finset.smul_sum]
      simp only [map_sum, map_smul] at hb_comb; rw [hb_comb, sub_self]
    have hcoeff : ∀ p ∈ α, c p = u * c' p := fun p hp ↦ sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (halign.linearIndependent_orangeProj_sdiff hα)
        (fun q ↦ c q.1 - u * c' q.1) hrel ⟨p, hsdiff_α.symm ▸ hp⟩)
    have hu1 : u = 1 := by
      have hsum_c : ∑ p ∈ α, c p = u * ∑ p ∈ α, c' p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hcoeff
      rw [hc₁, hc'₁, mul_one] at hsum_c; exact hsum_c.symm
    rwa [← hb_comb, hu1, one_smul]

/-- If `α, σ ∈ O.faces` and `α` is disjoint from `hO.medialSimplex`, then `projFace` commutes with
vertex-set intersection of `α` and `σ`. -/
theorem projFace_inter_of_disjoint
    (halign : IsMedialAligned hO) {α σ : Finset (EuclideanSpace ℝ (Fin k))}
    (hα : α ∈ O.faces) (hσ : σ ∈ O.faces) (hdisj : Disjoint α hO.medialSimplex) :
    projFace hO.le α ∩ projFace hO.le σ = projFace hO.le (α ∩ σ) := by
  refine Finset.Subset.antisymm (fun y hy ↦ ?_)
    (Finset.subset_inter (projFace_mono Finset.inter_subset_left)
      (projFace_mono Finset.inter_subset_right))
  obtain ⟨x₁, hx₁, rfl⟩ := mem_projFace_iff.mp (Finset.mem_of_mem_inter_left hy)
  obtain ⟨x₂, hx₂, hx21⟩ := mem_projFace_iff.mp (Finset.mem_of_mem_inter_right hy)
  have hx₁τ : x₁ ∉ hO.medialSimplex := Finset.disjoint_left.mp hdisj hx₁
  have hx₂τ : x₂ ∉ hO.medialSimplex := fun hx₂τ ↦ halign.zero_notMem_projFace_sdiff hα
    (mem_projFace_iff.mpr
      ⟨x₁, Finset.mem_sdiff.mpr ⟨hx₁, hx₁τ⟩, hx21.symm.trans (halign.orangeProj_eq_zero hx₂τ)⟩)
  have heq := halign.eq_of_mem_vertices_of_orangeProj_eq
    (O.down_closed hα (singleton_subset_iff.mpr hx₁) (singleton_nonempty x₁))
    (O.down_closed hσ (singleton_subset_iff.mpr hx₂) (singleton_nonempty x₂)) hx₁τ hx₂τ hx21.symm
  exact mem_projFace_iff.mpr ⟨x₁, Finset.mem_inter.mpr ⟨hx₁, heq ▸ hx₂⟩, rfl⟩

/-- For any two projected faces `ω₁, ω₂ ∈ projFace hO.le '' O.faces`, the intersection of their
convex hulls lies in `convexHull ℝ (ω₁ ∩ ω₂)`. -/
theorem convexHull_inter_subset_of_mem_image_projFace
    (halign : IsMedialAligned hO) {ω₁ ω₂ : Finset (EuclideanSpace ℝ (Fin i))}
    (hω₁ : ω₁ ∈ projFace hO.le '' O.faces) (hω₂ : ω₂ ∈ projFace hO.le '' O.faces) :
    convexHull ℝ (ω₁ : Set (EuclideanSpace ℝ (Fin i))) ∩
      convexHull ℝ (ω₂ : Set (EuclideanSpace ℝ (Fin i))) ⊆
      convexHull ℝ ((ω₁ : Set _) ∩ (ω₂ : Set _)) := by
  have hcase : ∀ {u₁ u₂ : Finset (EuclideanSpace ℝ (Fin i))}, u₁ ∈ projFace hO.le '' O.faces →
      u₂ ∈ projFace hO.le '' O.faces → (0 : EuclideanSpace ℝ (Fin i)) ∉ u₁ →
      convexHull ℝ (u₁ : Set (EuclideanSpace ℝ (Fin i))) ∩
        convexHull ℝ (u₂ : Set (EuclideanSpace ℝ (Fin i))) ⊆
        convexHull ℝ ((u₁ ∩ u₂ : Finset _) : Set _) := fun ⟨α₁, hα₁, h1⟩ ⟨σ₂, hσ₂, h2⟩ h0 ↦ by
    subst h1 h2
    have hdisj := halign.disjoint_medialSimplex_of_projFace_eq_of_zero_notMem hα₁ rfl h0
    rw [convexHull_projFace, convexHull_projFace,
      halign.image_orangeProj_convexHull_inter_of_disjoint hα₁ hσ₂ hdisj,
      ← convexHull_projFace, halign.projFace_inter_of_disjoint hα₁ hσ₂ hdisj]
  rw [← Finset.coe_inter]
  by_cases h0₁ : (0 : EuclideanSpace ℝ (Fin i)) ∈ ω₁
  · by_cases h0₂ : (0 : EuclideanSpace ℝ (Fin i)) ∈ ω₂
    · obtain ⟨σ₁, ⟨hσ₁, rfl, hτ₁⟩, -⟩ :=
        halign.existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset hω₁ h0₁
      obtain ⟨σ₂, ⟨hσ₂, rfl, hτ₂⟩, -⟩ :=
        halign.existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset hω₂ h0₂
      rw [convexHull_projFace, convexHull_projFace,
        halign.image_orangeProj_convexHull_inter_of_medialSimplex_subset hσ₁ hσ₂ hτ₁ hτ₂,
        ← convexHull_projFace, halign.projFace_inter_of_medialSimplex_subset hσ₁ hσ₂ hτ₁ hτ₂]
    · rw [Set.inter_comm, Finset.inter_comm]; exact hcase hω₂ hω₁ h0₂
  · exact hcase hω₁ hω₂ h0₁

/-- Whenever the convex hulls of two projected faces `ω₁, ω₂ ∈ projFace hO.le '' O.faces` intersect
nonemptily, their common vertex set `ω₁ ∩ ω₂` is also a projected face. -/
theorem inter_mem_image_projFace_of_nonempty
    (halign : IsMedialAligned hO) {ω₁ ω₂ : Finset (EuclideanSpace ℝ (Fin i))}
    (hω₁ : ω₁ ∈ projFace hO.le '' O.faces) (hω₂ : ω₂ ∈ projFace hO.le '' O.faces)
    (hne : (convexHull ℝ (ω₁ : Set (EuclideanSpace ℝ (Fin i))) ∩
      convexHull ℝ (ω₂ : Set (EuclideanSpace ℝ (Fin i)))).Nonempty) :
    ω₁ ∩ ω₂ ∈ projFace hO.le '' O.faces :=
  mem_image_projFace_of_subset hω₁ Finset.inter_subset_left <| Finset.coe_nonempty.mp <|
    Finset.coe_inter ω₁ ω₂ ▸ (convexHull_nonempty_iff (𝕜 := ℝ)).mp
      (hne.mono (halign.convexHull_inter_subset_of_mem_image_projFace hω₁ hω₂))

/-- The projected orange `π(O)` in `EuclideanSpace ℝ (Fin i)` whose faces are the vertex projections
`projFace hO.le σ` of the faces `σ ∈ O.faces`. -/
noncomputable def projectedOrange (halign : IsMedialAligned hO) :
    SimplicialComplex ℝ (EuclideanSpace ℝ (Fin i)) where
  faces := projFace hO.le '' O.faces
  isRelLowerSet_faces := fun {_} hω ↦
    ⟨(halign.affineIndependent_of_mem_image_projFace hω).1,
      fun {_} hsub hne ↦ mem_image_projFace_of_subset hω hsub hne⟩
  indep := fun {_} hω ↦ (halign.affineIndependent_of_mem_image_projFace hω).2
  inter_subset_convexHull := fun {_ _} hω₁ hω₂ ↦
    halign.convexHull_inter_subset_of_mem_image_projFace hω₁ hω₂

theorem faces_projectedOrange_def (halign : IsMedialAligned hO) :
    halign.projectedOrange.faces = projFace hO.le '' O.faces := by rfl

@[simp] theorem mem_projectedOrange_faces_iff (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} :
    ω ∈ halign.projectedOrange.faces ↔ ∃ σ ∈ O.faces, projFace hO.le σ = ω := by
  rw [faces_projectedOrange_def, Set.mem_image]

/-- Every face `σ ∈ O.faces` projects to a face of `halign.projectedOrange`. -/
theorem projFace_mem_projectedOrange_faces (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) :
    projFace hO.le σ ∈ halign.projectedOrange.faces :=
  halign.mem_projectedOrange_faces_iff.mpr ⟨σ, hσ, rfl⟩

/-- The underlying space of `halign.projectedOrange` is the `orangeProj` image of `O.space`. -/
@[simp] theorem space_projectedOrange (halign : IsMedialAligned hO) :
    halign.projectedOrange.space = orangeProj hO.le '' O.space := by
  ext y; simp only [mem_space_iff, mem_projectedOrange_faces_iff, Set.mem_image]
  refine ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, hy⟩ ↦ ?_, ?_⟩
  · rw [convexHull_projFace] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨σ, hσ, hx⟩, rfl⟩
  · rintro ⟨x, ⟨σ, hσ, hx⟩, rfl⟩
    exact ⟨projFace hO.le σ, ⟨σ, hσ, rfl⟩, convexHull_projFace hO.le σ ▸ Set.mem_image_of_mem _ hx⟩

private theorem card_projFace_of_medialSimplex_subset (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.faces) (hsub : hO.medialSimplex ⊆ σ) :
    (projFace hO.le σ).card = σ.card + 1 - (k - i + 1) := by
  have hinter_eq : σ ∩ hO.medialSimplex = hO.medialSimplex := Finset.inter_eq_right.mpr hsub
  rw [halign.card_projFace_of_inter_nonempty hσ
    (by rw [hinter_eq]; exact hO.medialSimplex_nonempty), hinter_eq, hO.card_medialSimplex]

private theorem card_projFace_of_mem_facets (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.facets) :
    (projFace hO.le σ).card = i + 1 := by
  rw [halign.card_projFace_of_medialSimplex_subset (O.facets_subset hσ)
    (hO.medialSimplex_subset_of_mem_facets hσ), hO.card_eq_of_mem_facets hσ]
  have := hO.le; omega

/-- `halign.projectedOrange` is pure of dimension `i`. -/
theorem isPure_projectedOrange (halign : IsMedialAligned hO) :
    halign.projectedOrange.toPreAbstractSimplicialComplex.IsPure i :=
  PreAbstractSimplicialComplex.isPure_iff.mpr fun _ hω ↦
    let ⟨_ρ, hρ, h⟩ := halign.mem_projectedOrange_faces_iff.mp hω
    let ⟨σ, hσ, hρσ⟩ := hO.exists_facet_superset hρ
    ⟨projFace hO.le σ, halign.projFace_mem_projectedOrange_faces (O.facets_subset hσ),
      h ▸ projFace_mono hρσ, halign.card_projFace_of_mem_facets hσ⟩

/-- The facets of `halign.projectedOrange` are precisely its faces of cardinality `i + 1`. -/
theorem mem_projectedOrange_facets_iff_card_eq (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} :
    ω ∈ halign.projectedOrange.facets ↔ ω ∈ halign.projectedOrange.faces ∧ ω.card = i + 1 := by
  rw [mem_facets]
  refine ⟨fun ⟨hω, hmax⟩ ↦ ⟨hω, ?_⟩, fun ⟨hω, hcard⟩ ↦ ⟨hω, fun t ht hwt ↦
    Finset.eq_of_subset_of_card_le hwt
      ((halign.isPure_projectedOrange.card_le ht).trans_eq hcard.symm)⟩⟩
  obtain ⟨τ, hτ, hωτ, hcard⟩ := halign.isPure_projectedOrange.exists_coface hω
  exact hmax τ hτ hωτ ▸ hcard

/-- Every facet `σ ∈ O.facets` projects to a facet of `halign.projectedOrange`. -/
theorem projFace_mem_projectedOrange_facets (halign : IsMedialAligned hO)
    {σ : Finset (EuclideanSpace ℝ (Fin k))} (hσ : σ ∈ O.facets) :
    projFace hO.le σ ∈ halign.projectedOrange.facets :=
  halign.mem_projectedOrange_facets_iff_card_eq.mpr
    ⟨halign.projFace_mem_projectedOrange_faces (O.facets_subset hσ),
      halign.card_projFace_of_mem_facets hσ⟩

/-- Every facet of `halign.projectedOrange` contains the origin `0`. -/
theorem zero_mem_of_mem_projectedOrange_facets (halign : IsMedialAligned hO)
    {ω : Finset (EuclideanSpace ℝ (Fin i))} (hω : ω ∈ halign.projectedOrange.facets) :
    (0 : EuclideanSpace ℝ (Fin i)) ∈ ω := by
  obtain ⟨hω_mem, hω_card⟩ := halign.mem_projectedOrange_facets_iff_card_eq.mp hω
  by_contra h0; obtain ⟨α, hα, rfl⟩ := halign.mem_projectedOrange_faces_iff.mp hω_mem
  have hdisj := halign.disjoint_medialSimplex_of_projFace_eq_of_zero_notMem hα rfl h0
  have hcard_α : α.card = i + 1 := by rwa [halign.card_projFace_of_disjoint hα hdisj] at hω_card
  have hle := hO.isPure.card_le (hO.union_medialSimplex_mem_faces hα)
  rw [Finset.card_union_of_disjoint hdisj, hcard_α, hO.card_medialSimplex] at hle
  have := hO.le; omega

/-- Explicit bijection between the facets of `O` and the facets of `halign.projectedOrange`,
sending each `σ ∈ O.facets` to `projFace hO.le σ`. -/
noncomputable def facetsEquiv (halign : IsMedialAligned hO) :
    O.facets ≃ halign.projectedOrange.facets where
  toFun σ := ⟨projFace hO.le σ.1, halign.projFace_mem_projectedOrange_facets σ.2⟩
  invFun ω :=
    let huniq := halign.existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset
      (halign.faces_projectedOrange_def ▸ halign.projectedOrange.facets_subset ω.2)
      (halign.zero_mem_of_mem_projectedOrange_facets ω.2)
    ⟨huniq.choose, by
      obtain ⟨hσ_mem, hσ_proj, hσ_sub⟩ := huniq.choose_spec.1
      rw [hO.mem_facets_iff_card_eq]; refine ⟨hσ_mem, ?_⟩
      have hcard_proj := halign.card_projFace_of_medialSimplex_subset hσ_mem hσ_sub
      rw [hσ_proj, (halign.mem_projectedOrange_facets_iff_card_eq.mp ω.2).2] at hcard_proj
      have : k - i + 1 ≤ huniq.choose.card := hO.card_medialSimplex ▸ Finset.card_le_card hσ_sub
      have := hO.le; omega⟩
  left_inv σ := Subtype.ext <| by
    have hω := halign.projFace_mem_projectedOrange_facets σ.2
    exact ((halign.existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset
      (halign.faces_projectedOrange_def ▸ halign.projectedOrange.facets_subset hω)
      (halign.zero_mem_of_mem_projectedOrange_facets hω)).choose_spec.2 σ.1
      ⟨O.facets_subset σ.2, rfl, hO.medialSimplex_subset_of_mem_facets σ.2⟩).symm
  right_inv ω := Subtype.ext <|
    (halign.existsUnique_mem_faces_projFace_eq_and_medialSimplex_subset
      (halign.faces_projectedOrange_def ▸ halign.projectedOrange.facets_subset ω.2)
      (halign.zero_mem_of_mem_projectedOrange_facets ω.2)).choose_spec.1.2.1

theorem coe_facetsEquiv_apply_def (halign : IsMedialAligned hO) (σ : O.facets) :
    ((halign.facetsEquiv σ : halign.projectedOrange.facets) :
      Finset (EuclideanSpace ℝ (Fin i))) = projFace hO.le σ.1 := by rfl

@[simp] theorem coe_facetsEquiv_apply (halign : IsMedialAligned hO) (σ : O.facets) :
    ((halign.facetsEquiv σ : halign.projectedOrange.facets) :
      Finset (EuclideanSpace ℝ (Fin i))) = projFace hO.le σ.1 := halign.coe_facetsEquiv_apply_def σ

@[simp, grind =] theorem projFace_facetsEquiv_symm (halign : IsMedialAligned hO)
    (ω : halign.projectedOrange.facets) :
    projFace hO.le (halign.facetsEquiv.symm ω).1 = ω.1 :=
  (halign.coe_facetsEquiv_apply (halign.facetsEquiv.symm ω)).symm.trans
    (congrArg Subtype.val (halign.facetsEquiv.apply_symm_apply ω))

/-- Every inverse image `(halign.facetsEquiv.symm ω).1` contains `hO.medialSimplex`. -/
theorem medialSimplex_subset_facetsEquiv_symm (halign : IsMedialAligned hO)
    (ω : halign.projectedOrange.facets) : hO.medialSimplex ⊆ (halign.facetsEquiv.symm ω).1 :=
  hO.medialSimplex_subset_of_mem_facets (halign.facetsEquiv.symm ω).2

/-- Two facets of `O` share a `(k - 1)`-dimensional ridge if and only if their projected facets in
`halign.projectedOrange` share an `(i - 1)`-dimensional ridge. -/
theorem card_projFace_inter_facets_eq_iff (halign : IsMedialAligned hO)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin k))} (hσ₁ : σ₁ ∈ O.facets) (hσ₂ : σ₂ ∈ O.facets) :
    (projFace hO.le σ₁ ∩ projFace hO.le σ₂).card = i ↔ (σ₁ ∩ σ₂).card = k := by
  have hτ₁ := hO.medialSimplex_subset_of_mem_facets hσ₁
  have hτ₂ := hO.medialSimplex_subset_of_mem_facets hσ₂
  have hτ12 : hO.medialSimplex ⊆ σ₁ ∩ σ₂ := Finset.subset_inter hτ₁ hτ₂
  rw [halign.projFace_inter_of_medialSimplex_subset (O.facets_subset hσ₁) (O.facets_subset hσ₂)
    hτ₁ hτ₂, halign.card_projFace_of_medialSimplex_subset
      (O.down_closed (O.facets_subset hσ₁) Finset.inter_subset_left
        (hO.medialSimplex_nonempty.mono hτ12)) hτ12]
  have : k - i + 1 ≤ (σ₁ ∩ σ₂).card := hO.card_medialSimplex ▸ Finset.card_le_card hτ12
  have := hO.le; omega

/-- The projected orange `halign.projectedOrange` is a geometric `(i, i)`-orange. -/
theorem isOrange_projectedOrange (halign : IsMedialAligned hO) :
    IsOrange halign.projectedOrange i i := by
  have hfin : halign.projectedOrange.faces.Finite :=
    halign.faces_projectedOrange_def ▸ hO.faces_finite.image (projFace hO.le)
  have hzero_face : ({0} : Finset (EuclideanSpace ℝ (Fin i))) ∈ halign.projectedOrange.faces :=
    halign.projFace_medialSimplex ▸
      halign.projFace_mem_projectedOrange_faces hO.medialSimplex_mem_faces
  refine isOrange_iff.mpr ⟨le_rfl, hfin, halign.isPure_projectedOrange,
    ⟨{0}, ⟨hzero_face, by simp, fun ω hω ↦
      Finset.singleton_subset_iff.mpr (halign.zero_mem_of_mem_projectedOrange_facets hω)⟩, ?_⟩⟩
  rintro τ' ⟨hτ'_mem, hτ'_card, hτ'_sub⟩
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : τ'.card = 1)
  by_contra hu_ne
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin i)) ∉ ({u} : Finset _) := by
    rw [Finset.mem_singleton]
    exact Ne.symm fun h ↦ hu_ne (congrArg (fun x : EuclideanSpace ℝ (Fin i) ↦ ({x} : Finset _)) h)
  obtain ⟨α, ⟨hα_mem, hα_proj⟩, -⟩ := halign.existsUnique_mem_faces_projFace_eq_of_zero_notMem
    (halign.faces_projectedOrange_def ▸ hτ'_mem) h0_notMem
  have hdisj := halign.disjoint_medialSimplex_of_projFace_eq_of_zero_notMem hα_mem hα_proj h0_notMem
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp <| by
    have := halign.card_projFace_of_disjoint hα_mem hdisj
    rw [hα_proj, Finset.card_singleton] at this; exact this.symm
  have hpτ : p ∉ hO.medialSimplex := Finset.disjoint_singleton_left.mp hdisj
  have hpu : orangeProj hO.le p = u := by simpa using hα_proj
  have hp_all : ∀ σ ∈ O.facets, p ∈ σ := fun σ hσ ↦ by
    obtain ⟨q, hqσ, hqu⟩ := mem_projFace_iff.mp
      (singleton_subset_iff.mp (hτ'_sub _ (halign.projFace_mem_projectedOrange_facets hσ)))
    have hqτ : q ∉ hO.medialSimplex := fun hqτ ↦
      h0_notMem (Finset.mem_singleton.mpr ((halign.orangeProj_eq_zero hqτ).symm.trans hqu))
    exact halign.eq_of_mem_vertices_of_orangeProj_eq hα_mem
      (O.down_closed (O.facets_subset hσ) (singleton_subset_iff.mpr hqσ) (singleton_nonempty q))
      hpτ hqτ (hpu.trans hqu.symm) ▸ hqσ
  obtain ⟨z₀, hz₀⟩ := hO.medialSimplex_nonempty; obtain ⟨σ₀, hσ₀⟩ := hO.facets_nonempty
  set τ₁ := insert p (hO.medialSimplex.erase z₀)
  have hτ₁_sub_all : ∀ σ ∈ O.facets, τ₁ ⊆ σ := fun σ hσ ↦ Finset.insert_subset_iff.mpr
    ⟨hp_all σ hσ, (Finset.erase_subset z₀ _).trans (hO.medialSimplex_subset_of_mem_facets hσ)⟩
  have hτ₁_card : τ₁.card = k - i + 1 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hpτ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hz₀, hO.card_medialSimplex]; omega
  exact hpτ (hO.eq_medialSimplex_of_subset_facets
    (O.down_closed (O.facets_subset hσ₀) (hτ₁_sub_all σ₀ hσ₀) (Finset.insert_nonempty _ _))
    hτ₁_card hτ₁_sub_all ▸ Finset.mem_insert_self p _)

@[simp, grind =] theorem medialSimplex_projectedOrange (halign : IsMedialAligned hO) :
    halign.isOrange_projectedOrange.medialSimplex = {0} :=
  (halign.isOrange_projectedOrange.eq_medialSimplex_of_subset_facets
    (halign.projFace_medialSimplex ▸
      halign.projFace_mem_projectedOrange_faces hO.medialSimplex_mem_faces) (by simp)
    fun _ hω ↦ Finset.singleton_subset_iff.mpr
      (halign.zero_mem_of_mem_projectedOrange_facets hω)).symm

/-- The projected orange `halign.projectedOrange` is the closed star of the origin vertex `{0}`. -/
theorem isClosedStarOf_projectedOrange (halign : IsMedialAligned hO) :
    IsClosedStarOf halign.projectedOrange {0} :=
  halign.medialSimplex_projectedOrange ▸
    halign.isOrange_projectedOrange.isClosedStarOf_medialSimplex

end IsMedialAligned

end Papers.arxiv_2307_09627
