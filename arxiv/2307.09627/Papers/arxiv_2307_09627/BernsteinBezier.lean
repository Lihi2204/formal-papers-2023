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

public import PaperLib.NumericalAnalysis.SimplexSpline.BernsteinDomainPoints
public import Papers.arxiv_2307_09627.LiftedOrange

import Mathlib.Data.Nat.Choose.Sum

/-!
# Domain-Point Decomposition and Minimal Determining Sets on Lifted Oranges

Formalizes Section 5 of
Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, and Beihui Yuan, *Multivariate polynomial
splines on generalized oranges* (`arXiv:2307.09627v1`), proved under standard Lean axioms.

Building on `IsMedialAligned.liftedOrange` and `IsMedialAligned.liftedSplineLayerEquiv` from
`LiftedOrange.lean`, we construct:
1. The scaled projected complexes `scaledProjectedOrange` ($\mathcal{C}_j = (j/d)\mathcal{C}$ for
   $0 < j \le d$, and $\mathcal{C}_0 = \{0\}$), together with affine scaling invariance of domain
   points, spline space dimensions, and minimal determining sets.
2. Medial domain points `medialDomainPoints` ($\mathcal{D}^\tau$) and indexed lattice points
   `medialDomainPoint`.
3. **Lemma 5.1**: `liftedOrange_domainPoints_eq_biUnion`, decomposing the
   degree-`d` domain points $\mathcal{D}'$ of $\mathcal{O}'$ into parallel shifted layers
   $\bigcup_{j=0}^d \{\mathcal{D}(\mathcal{C}_j) + \xi^\tau_{j, j_1, \dots, j_{k-i}}\}$.
4. **Theorem 5.2**: `isMinimalDeterminingSet_liftedMDS` and
   `finrank_splineSpace_eq_card_liftedMDS`, proving that any family of minimal determining sets
   $\mathcal{M}_j$ for $S^r_j(\mathcal{C}_j)$ ($0 \le j \le d$) lifts to a minimal determining set
   $\mathcal{M}'$ for $S^r_d(\mathcal{O}')$ whose cardinality equals both
   `∑ j, (k - i).multichoose (d - j) * (M j).card` and (for `i < k`)
   `∑ j, (d + k - j - i - 1).choose (k - i - 1) * (M j).card`.

## Main declarations

- `Papers.arxiv_2307_09627.scaleAffineEquiv`,
  `Papers.arxiv_2307_09627.IsMedialAligned.scaledProjectedOrange`: scaled projected complexes
  $\mathcal{C}_j = (j/d)\mathcal{C}$ and scaling affine equivalence.
- `Papers.arxiv_2307_09627.IsOrange.medialDomainPoints`,
  `Papers.arxiv_2307_09627.medialDomainPoint`: medial domain points $\mathcal{D}^\tau$.
- `Papers.arxiv_2307_09627.IsMedialAligned.liftedOrange_domainPoints_eq_biUnion`,
  `Papers.arxiv_2307_09627.IsMedialAligned.mem_liftedOrange_domainPoints_iff_facet`:
  Lemma 5.1 domain-point layer decomposition.
- `Papers.arxiv_2307_09627.IsMedialAligned.liftedMDS`,
  `Papers.arxiv_2307_09627.IsMedialAligned.isMinimalDeterminingSet_liftedMDS`,
  `Papers.arxiv_2307_09627.IsMedialAligned.finrank_splineSpace_eq_card_liftedMDS`,
  `Papers.arxiv_2307_09627.IsMedialAligned.exists_lifted_isMinimalDeterminingSet`:
  Theorem 5.2 minimal determining set construction and cardinality
  formulas (plus `isMinimalDeterminingSet_liftedOrange_zero` for degree `d = 0`).

## Source correspondence

- `\label{sec:BB}` (`arXiv:2307.09627v1`, `oranges.tex:607-638`) —
  `IsOrange.medialDomainPoints`, `medialDomainPoint`, `scaleAffineEquiv`,
  `IsMedialAligned.scaledProjectedOrange`
- `\label{detset}` (`arXiv:2307.09627v1`, Lemma 5.1, `oranges.tex:641-662`) —
  `IsMedialAligned.liftedOrange_domainPoints_eq_biUnion`,
  `IsMedialAligned.liftedOrange_domainPoints_eq_biUnion_univ`,
  `IsMedialAligned.mem_liftedOrange_domainPoints_iff_facet`
- `\label{mds}`, `\label{card}` (`arXiv:2307.09627v1`, Thm. 5.2, `oranges.tex:743-754`) —
  `IsMedialAligned.liftedMDS`, `IsMedialAligned.isMinimalDeterminingSet_liftedMDS`,
  `IsMedialAligned.card_liftedMDS_eq_sum_multichoose`,
  `IsMedialAligned.card_liftedMDS_eq_sum_choose`,
  `IsMedialAligned.finrank_splineSpace_eq_card_liftedMDS`,
  `IsMedialAligned.isMinimalDeterminingSet_liftedMDS_of_projected`,
  `IsMedialAligned.exists_lifted_isMinimalDeterminingSet`,
  `IsMedialAligned.isMinimalDeterminingSet_liftedOrange_zero`

## Formalization Notes

In Theorem 5.2 (`arXiv:2307.09627v1`, `oranges.tex:745`), the second sentence prints
"the dimension of $S^r_j(\mathcal{C}_j)$ can be computed by adding the corresponding cardinalities"
followed by Eq. `\label{card}`; the true left-hand side proved in `oranges.tex:749-754` is
$\dim S^r_d(\mathcal{O}')$, not $\dim S^r_j(\mathcal{C}_j)$. See `Examples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex SimplexSpline

/-! ### 1. Scaled Projected Oranges $\mathcal{C}_j = (j/d)\mathcal{C}$ -/

section ScaledProjectedOrange

/-- Invertible scaling `x ↦ (j / d) • x` on `EuclideanSpace ℝ (Fin i)` for `0 < d` and `0 < j`. -/
noncomputable def scaleAffineEquiv (i : ℕ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    EuclideanSpace ℝ (Fin i) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin i) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin i)) ((j : ℝ) / (d : ℝ))
    (div_ne_zero (Nat.cast_ne_zero.mpr hj.ne') (Nat.cast_ne_zero.mpr hd.ne'))).toAffineEquiv

theorem scaleAffineEquiv_def (i : ℕ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    scaleAffineEquiv i hd hj =
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin i)) ((j : ℝ) / (d : ℝ))
        (div_ne_zero (Nat.cast_ne_zero.mpr hj.ne')
          (Nat.cast_ne_zero.mpr hd.ne'))).toAffineEquiv := by
  rfl

@[simp, grind =] theorem scaleAffineEquiv_apply (i : ℕ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j)
    (x : EuclideanSpace ℝ (Fin i)) :
    scaleAffineEquiv i hd hj x = ((j : ℝ) / (d : ℝ)) • x := by rfl

@[simp, grind =] theorem scaleAffineEquiv_symm_apply (i : ℕ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j)
    (x : EuclideanSpace ℝ (Fin i)) :
    (scaleAffineEquiv i hd hj).symm x = (((j : ℝ) / (d : ℝ))⁻¹) • x := by rfl

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Scaled projected orange $\mathcal{C}_j := (j/d)\mathcal{C}$ (`0 < d`): for `j = 0`, the
singleton complex `{0}` in `ℝ^i`; for `0 < j`, `halign.projectedOrange` scaled by `j / d`. -/
noncomputable def scaledProjectedOrange (halign : IsMedialAligned hO) {d : ℕ} (hd : 0 < d)
    (j : ℕ) : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin i)) :=
  if hj : j = 0 then
    ofSimplex ({0} : Finset (EuclideanSpace ℝ (Fin i)))
      (affineIndependent_of_subsingleton ℝ _)
  else
    halign.projectedOrange.map (scaleAffineEquiv i hd (Nat.pos_of_ne_zero hj))
      (scaleAffineEquiv i hd (Nat.pos_of_ne_zero hj)).injective.injOn
      fun _ _ ↦ ⟨(scaleAffineEquiv i hd (Nat.pos_of_ne_zero hj)).toAffineMap, Set.eqOn_refl _ _⟩

theorem scaledProjectedOrange_zero (halign : IsMedialAligned hO) {d : ℕ} (hd : 0 < d) :
    halign.scaledProjectedOrange hd 0 =
      ofSimplex ({0} : Finset (EuclideanSpace ℝ (Fin i)))
        (affineIndependent_of_subsingleton ℝ _) := by
  simp [scaledProjectedOrange]

theorem scaledProjectedOrange_of_pos (halign : IsMedialAligned hO) {d j : ℕ} (hd : 0 < d)
    (hj : 0 < j) :
    halign.scaledProjectedOrange hd j =
      halign.projectedOrange.map (scaleAffineEquiv i hd hj)
        (scaleAffineEquiv i hd hj).injective.injOn
        fun _ _ ↦ ⟨(scaleAffineEquiv i hd hj).toAffineMap, Set.eqOn_refl _ _⟩ := by
  simp [scaledProjectedOrange, hj.ne']

/-- Every `halign.scaledProjectedOrange hd j` has finitely many faces. -/
theorem faces_finite_scaledProjectedOrange (halign : IsMedialAligned hO) {d : ℕ} (hd : 0 < d)
    (j : ℕ) : (halign.scaledProjectedOrange hd j).faces.Finite := by
  by_cases hj : j = 0
  · subst hj; rw [scaledProjectedOrange_zero, faces_ofSimplex]
    exact ({0} : Finset (EuclideanSpace ℝ (Fin i))).powerset.finite_toSet.subset
      fun _ hs ↦ Finset.mem_powerset.mpr hs.2
  · rw [scaledProjectedOrange_of_pos halign hd (Nat.pos_of_ne_zero hj)]
    exact halign.projectedOrange.finite_faces_map halign.isOrange_projectedOrange.faces_finite

/-- At `j = 0`, the unique facet of `scaledProjectedOrange halign hd 0` is `{0}`. -/
@[simp] theorem facets_scaledProjectedOrange_zero (halign : IsMedialAligned hO) {d : ℕ}
    (hd : 0 < d) :
    (halign.scaledProjectedOrange hd 0).facets = {{(0 : EuclideanSpace ℝ (Fin i))}} := by
  rw [scaledProjectedOrange_zero]; ext s
  simp only [mem_facets, mem_ofSimplex_faces_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hne, hsub⟩, _⟩ ↦ Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨hne, fun x hx ↦ Finset.mem_singleton.mp (hsub hx)⟩, fun h ↦ ?_⟩
  subst h; exact ⟨⟨Finset.singleton_nonempty 0, Finset.Subset.rfl⟩,
    fun _ ⟨hne, hsub⟩ hsub' ↦ Finset.eq_of_subset_of_card_le hsub'
      ((Finset.card_le_card hsub).trans (by simp))⟩

/-- At `j = 0`, the degree-`0` domain points of `scaledProjectedOrange halign hd 0` equal `{0}`. -/
theorem domainPoints_scaledProjectedOrange_zero (halign : IsMedialAligned hO) {d : ℕ}
    (hd : 0 < d) :
    (halign.scaledProjectedOrange hd 0).domainPoints
        (halign.faces_finite_scaledProjectedOrange hd 0) 0 =
      {(0 : EuclideanSpace ℝ (Fin i))} :=
  domainPoints_of_facets_eq_singleton_singleton
    (halign.faces_finite_scaledProjectedOrange hd 0)
    (halign.facets_scaledProjectedOrange_zero hd) 0

/-- At `j = 0`, `{0}` is a minimal determining set for
`(scaledProjectedOrange halign hd 0).splineSpace r 0`. -/
theorem isMinimalDeterminingSet_scaledProjectedOrange_zero (halign : IsMedialAligned hO)
    {d : ℕ} (hd : 0 < d) (r : ℕ) :
    (halign.scaledProjectedOrange hd 0).IsMinimalDeterminingSet
        (halign.faces_finite_scaledProjectedOrange hd 0) r 0
        {(0 : EuclideanSpace ℝ (Fin i))} :=
  isMinimalDeterminingSet_singleton_of_facets_eq_singleton
    (halign.faces_finite_scaledProjectedOrange hd 0)
    (halign.facets_scaledProjectedOrange_zero hd) r

/-- For `0 < j`, `domainPoints` of `scaledProjectedOrange halign hd j` equals the `(j / d)`-scaled
image of `halign.projectedOrange.domainPoints`. -/
theorem domainPoints_scaledProjectedOrange_of_pos (halign : IsMedialAligned hO) {d j : ℕ}
    (hd : 0 < d) (hj : 0 < j) :
    (halign.scaledProjectedOrange hd j).domainPoints
        (halign.faces_finite_scaledProjectedOrange hd j) j =
      (halign.projectedOrange.domainPoints halign.isOrange_projectedOrange.faces_finite j).image
        (fun x ↦ ((j : ℝ) / (d : ℝ)) • x) := by
  classical
  have h1 := halign.projectedOrange.domainPoints_image_affineEquiv
    halign.isOrange_projectedOrange.faces_finite (scaleAffineEquiv i hd hj) j
  ext x
  have heq := congrArg (x ∈ ·) h1
  simp only [Finset.mem_image, scaleAffineEquiv_apply] at heq
  simpa [scaledProjectedOrange_of_pos halign hd hj, Finset.mem_image] using heq

private lemma isMinimalDeterminingSet_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Δ₁ Δ₂ : SimplicialComplex ℝ E} (hΔ : Δ₁ = Δ₂)
    (hfin₁ : Δ₁.faces.Finite) (hfin₂ : Δ₂.faces.Finite) (r d : ℕ) (M : Finset E) :
    Δ₁.IsMinimalDeterminingSet hfin₁ r d M ↔ Δ₂.IsMinimalDeterminingSet hfin₂ r d M := by
  subst hΔ; rfl

/-- For `0 < j`, scaling `M` by `j / d` preserves and reflects `IsMinimalDeterminingSet` on
`(scaledProjectedOrange halign hd j).splineSpace r j`. -/
theorem isMinimalDeterminingSet_scaledProjectedOrange_iff_of_pos (halign : IsMedialAligned hO)
    {d j : ℕ} (hd : 0 < d) (hj : 0 < j) (r : ℕ) (M : Finset (EuclideanSpace ℝ (Fin i))) :
    (halign.scaledProjectedOrange hd j).IsMinimalDeterminingSet
        (halign.faces_finite_scaledProjectedOrange hd j) r j
        (M.image fun x ↦ ((j : ℝ) / (d : ℝ)) • x) ↔
      halign.projectedOrange.IsMinimalDeterminingSet
        halign.isOrange_projectedOrange.faces_finite r j M := by
  classical
  have himg : (M.image fun x ↦ ((j : ℝ) / (d : ℝ)) • x) = M.image (scaleAffineEquiv i hd hj) := by
    ext y; simp [Finset.mem_image]
  rw [himg, isMinimalDeterminingSet_congr (scaledProjectedOrange_of_pos halign hd hj)]
  exact halign.projectedOrange.isMinimalDeterminingSet_image_affineEquiv_iff
    halign.isOrange_projectedOrange.faces_finite (scaleAffineEquiv i hd hj) r j M

/-- Dimension invariance under scaling: `dim S^r_j(C_j) = dim S^r_j(C)` for all `j : ℕ`. -/
theorem finrank_splineSpace_scaledProjectedOrange (halign : IsMedialAligned hO) {d : ℕ}
    (hd : 0 < d) (r j : ℕ) :
    Module.finrank ℝ ((halign.scaledProjectedOrange hd j).splineSpace r j) =
      Module.finrank ℝ (halign.projectedOrange.splineSpace r j) := by
  by_cases hj : j = 0
  · subst hj
    have h0_scaled :
        Module.finrank ℝ ((halign.scaledProjectedOrange hd 0).splineSpace r 0) = 1 := by
      have hcard := (halign.isMinimalDeterminingSet_scaledProjectedOrange_zero hd r).card_eq_finrank
      simpa using hcard.symm
    have h0_proj : Module.finrank ℝ (halign.projectedOrange.splineSpace r 0) = 1 :=
      halign.projectedOrange.finrank_splineSpace_zero_of_common_point halign.isPure_projectedOrange
        halign.isOrange_projectedOrange.facets_nonempty (x₀ := 0)
        (Set.mem_iInter₂.mpr fun ω hω ↦ subset_convexHull ℝ _
          (halign.zero_mem_of_mem_projectedOrange_facets hω)) r
    exact h0_scaled.trans h0_proj.symm
  · have hjp : 0 < j := Nat.pos_of_ne_zero hj
    rw [scaledProjectedOrange_of_pos halign hd hjp]
    exact halign.projectedOrange.finrank_splineSpace_map (scaleAffineEquiv i hd hjp) r j

end IsMedialAligned

end ScaledProjectedOrange

/-! ### 2. Medial Domain Points $\mathcal{D}^\tau$ -/

section MedialDomainPoints

/-- Degree-`d` domain points $\mathcal{D}^\tau$ on the medial simplex `hO.medialSimplex`. -/
noncomputable def IsOrange.medialDomainPoints {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k i) (d : ℕ) :
    Finset (EuclideanSpace ℝ (Fin k)) :=
  faceDomainPoints hO.medialSimplex d

theorem IsOrange.medialDomainPoints_def {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k i) (d : ℕ) :
    hO.medialDomainPoints d = faceDomainPoints hO.medialSimplex d := by rfl

/-- Indexed medial domain point $\xi^\tau_\beta \in \mathbb{R}^k$ for `0 < d` and
`β : SimplexMultiIndex (k - i) d`. -/
noncomputable def medialDomainPoint {k i : ℕ} (hik : i ≤ k)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (β : SimplexMultiIndex (k - i) d) : EuclideanSpace ℝ (Fin k) :=
  embedMedial hik (Sτ.bernsteinDomainPoint hd β)

theorem medialDomainPoint_def {k i : ℕ} (hik : i ≤ k)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (β : SimplexMultiIndex (k - i) d) :
    medialDomainPoint hik Sτ hd β = embedMedial hik (Sτ.bernsteinDomainPoint hd β) := by rfl

theorem medialDomainPoint_injective {k i : ℕ} (hik : i ≤ k)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d) :
    Function.Injective (medialDomainPoint hik Sτ hd) :=
  (embedMedial_injective hik).comp (Sτ.bernsteinDomainPoint_injective hd)

@[simp, grind =] theorem orangeProj_medialDomainPoint {k i : ℕ} (hik : i ≤ k)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (β : SimplexMultiIndex (k - i) d) :
    orangeProj hik (medialDomainPoint hik Sτ hd β) = 0 :=
  orangeProj_embedMedial hik _

@[simp, grind =] theorem medialProj_medialDomainPoint {k i : ℕ} (hik : i ≤ k)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (β : SimplexMultiIndex (k - i) d) :
    medialProj hik (medialDomainPoint hik Sτ hd β) = Sτ.bernsteinDomainPoint hd β :=
  medialProj_embedMedial hik _

/-- For `Sτ` spanning `medialProj hO.le '' hO.medialSimplex`, `medialDomainPoint` maps
`SimplexMultiIndex (k - i) d` onto `hO.medialDomainPoints d`. -/
theorem IsMedialAligned.coe_medialDomainPoints_eq_range {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}
    (halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i))
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {d : ℕ} (hd : 0 < d) :
    (hO.medialDomainPoints d : Set (EuclideanSpace ℝ (Fin k))) =
      Set.range (medialDomainPoint hO.le Sτ hd) := by
  let Sτk := Sτ.map (embedMedial hO.le).toAffineMap (embedMedial_injective hO.le)
  have hSτk_range : Set.range Sτk.points = (hO.medialSimplex : Set _) := by
    change Set.range ((embedMedial hO.le) ∘ Sτ.points) = _
    rw [Set.range_comp, hSτ_range]
    ext z; simp only [Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun hz ↦ ⟨medialProj hO.le z, ⟨z, hz, rfl⟩, halign.embedMedial_medialProj hz⟩⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [halign.embedMedial_medialProj hw]
  rw [IsOrange.medialDomainPoints_def,
    coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd Sτk hSτk_range]
  ext z; simp only [Set.mem_range, medialDomainPoint_def, Sτk]
  simp_rw [Sτ.bernsteinDomainPoint_map (embedMedial hO.le).toAffineMap
    (embedMedial_injective hO.le) hd]
  rfl

theorem IsMedialAligned.medialDomainPoint_mem_medialDomainPoints {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}
    (halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i))
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {d : ℕ} (hd : 0 < d) (β : SimplexMultiIndex (k - i) d) :
    medialDomainPoint hO.le Sτ hd β ∈ hO.medialDomainPoints d :=
  Finset.mem_coe.mp ((halign.coe_medialDomainPoints_eq_range Sτ hSτ_range hd).symm ▸ ⟨β, rfl⟩)

end MedialDomainPoints

/-! ### 3. Domain-Point Layer Decomposition (Lemma 5.1) -/

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

private lemma scaledProjectedOrange_domainPoint_of_simplex {halign : IsMedialAligned hO}
    {d : ℕ} (hd : 0 < d) (ω : halign.projectedOrange.facets)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (_hSω0 : Sω.points 0 = 0)
    (hSω_range : Set.range Sω.points = (ω.1 : Set _)) (j : ℕ) (ℓ : SimplexMultiIndex i j) :
    (1 / (d : ℝ)) • ∑ a : Fin (i + 1), (ℓ.1 a : ℝ) • Sω.points a ∈
      (halign.scaledProjectedOrange hd j).domainPoints
        (halign.faces_finite_scaledProjectedOrange hd j) j := by
  by_cases hj : j = 0
  · subst hj
    have hzero : ∀ a : Fin (i + 1), ℓ.1 a = 0 := fun a ↦
      Nat.eq_zero_of_le_zero (ℓ.apply_le a)
    simp [hzero]
  · have hjp : 0 < j := Nat.pos_of_ne_zero hj
    rw [domainPoints_scaledProjectedOrange_of_pos halign hd hjp, Finset.mem_image]
    refine ⟨Sω.bernsteinDomainPoint hjp ℓ, ?_, ?_⟩
    · exact halign.projectedOrange.bernsteinDomainPoint_mem_domainPoints hjp
        (halign.projectedOrange.facets_subset ω.2) Sω hSω_range ℓ
    · rw [Affine.Simplex.bernsteinDomainPoint_def, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, smul_smul]; congr 1
      have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hjp.ne'
      field_simp [hjr]

private lemma joinSimplex_bernsteinDomainPoint_eq (hik : i ≤ k)
    (Sω : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin i)) i) (hSω0 : Sω.points 0 = 0)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    {d : ℕ} (hd : 0 < d) (β : SimplexMultiIndex (k - i) d)
    (ℓ : SimplexMultiIndex i (β.1 0)) :
    (joinSimplex hik Sω hSω0 Sτ hSτ0).bernsteinDomainPoint hd
        ((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩) =
      embedProj hik ((1 / (d : ℝ)) • ∑ a : Fin (i + 1), (ℓ.1 a : ℝ) • Sω.points a) +
        medialDomainPoint hik Sτ hd β := by
  rw [Affine.Simplex.bernsteinDomainPoint_def]
  have hsum : ∑ c : Fin (k + 1),
      ((((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 c : ℝ) / (d : ℝ)) •
        (joinSimplex hik Sω hSω0 Sτ hSτ0).points c =
      (1 / (d : ℝ)) • ∑ c : Fin (k + 1),
        (((joinMultiIndexEquiv i k d hik).symm ⟨β, ℓ⟩).1 c : ℝ) •
          (joinSimplex hik Sω hSω0 Sτ hSτ0).points c := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul, one_div]
  rw [hsum, sum_natCast_smul_joinSimplex_points hik Sω hSω0 Sτ hSτ0 β ℓ, smul_add,
    ← map_smul (embedProj hik)]
  congr 1
  rw [medialDomainPoint_def, ← map_smul (embedMedial hik), Affine.Simplex.bernsteinDomainPoint_def,
    Finset.smul_sum]
  exact congrArg (embedMedial hik) (Finset.sum_congr rfl fun b _ ↦ by
    rw [smul_smul, one_div, div_eq_inv_mul])

/-- Shifted degree-`j` projected domain-point layer at medial domain point `ξ^τ_β`. -/
noncomputable def liftedLayerDomainPoints (halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (β : SimplexMultiIndex (k - i) d) : Finset (EuclideanSpace ℝ (Fin k)) :=
  by
    classical
    exact ((halign.scaledProjectedOrange hd (β.1 0)).domainPoints
      (halign.faces_finite_scaledProjectedOrange hd (β.1 0)) (β.1 0)).image
      fun x ↦ embedProj hO.le x + medialDomainPoint hO.le Sτ hd β

theorem mem_liftedLayerDomainPoints_iff (halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (β : SimplexMultiIndex (k - i) d) {z : EuclideanSpace ℝ (Fin k)} :
    z ∈ halign.liftedLayerDomainPoints Sτ hd β ↔
      ∃ x ∈ (halign.scaledProjectedOrange hd (β.1 0)).domainPoints
          (halign.faces_finite_scaledProjectedOrange hd (β.1 0)) (β.1 0),
        embedProj hO.le x + medialDomainPoint hO.le Sτ hd β = z := by
  classical simp [liftedLayerDomainPoints]

/-- **Lemma 5.1**: for `0 < d`, the set of degree-`d` domain points of the
lifted standard `(k, i)`-orange `halign.liftedOrange h0` decomposes into parallel shifted layers
`⋃_{j=0}^d { 𝒟_j(𝒞_j) + ξ_{j, j_1, …, j_{k-i}} : ξ ∈ 𝒟^τ }`. -/
theorem liftedOrange_domainPoints_eq_biUnion (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {d : ℕ} (hd : 0 < d) :
    (halign.liftedOrange h0).domainPoints (halign.isOrange_liftedOrange h0).faces_finite d =
      (Finset.range (d + 1)).biUnion fun j ↦
        ((Finset.univ : Finset (SimplexMultiIndex (k - i) d)).filter
            fun β ↦ β.1 0 = j).biUnion
          fun β ↦ ((halign.scaledProjectedOrange hd j).domainPoints
              (halign.faces_finite_scaledProjectedOrange hd j) j).image
            fun x ↦ embedProj hO.le x + medialDomainPoint hO.le Sτ hd β := by
  classical
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Nat.lt_succ_iff]
  rw [mem_domainPoints_iff]
  refine ⟨fun ⟨σ, hσ, hzσ⟩ ↦ ?_, fun ⟨j, _, β, hj, x, hx, hzx⟩ ↦ ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := (halign.mem_liftedOrange_facets_iff h0).mp hσ
    obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
    have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
      (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
    have hz_range :
        z ∈ Set.range ((joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinDomainPoint hd) := by
      rw [← coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd _ hrange]; exact hzσ
    obtain ⟨γ, rfl⟩ := hz_range
    let p := joinMultiIndexEquiv i k d hO.le γ
    have hp : (joinMultiIndexEquiv i k d hO.le).symm ⟨p.1, p.2⟩ = γ :=
      (joinMultiIndexEquiv i k d hO.le).symm_apply_apply γ
    refine ⟨p.1.1 0, p.1.apply_le 0, p.1, rfl,
      (1 / (d : ℝ)) • ∑ a : Fin (i + 1), (p.2.1 a : ℝ) • Sω.points a,
      scaledProjectedOrange_domainPoint_of_simplex hd ⟨ω, hω⟩ Sω hSω0 hSω_range (p.1.1 0) p.2,
      ?_⟩
    rw [← joinSimplex_bernsteinDomainPoint_eq hO.le Sω hSω0 Sτ hSτ0 hd p.1 p.2, hp]
  · rw [← hj] at hx
    by_cases hβ0 : β.1 0 = 0
    · obtain ⟨ω, hω⟩ := halign.isOrange_projectedOrange.facets_nonempty
      obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
      rw [hβ0, domainPoints_scaledProjectedOrange_zero, Finset.mem_singleton] at hx
      subst hx
      let ℓ₀ : SimplexMultiIndex i (β.1 0) :=
        ⟨fun _ ↦ 0, by simp [hβ0]⟩
      have hℓ_sum0 : (1 / (d : ℝ)) • ∑ a : Fin (i + 1), (ℓ₀.1 a : ℝ) • Sω.points a = 0 := by
        simp [ℓ₀]
      have hz_pt : (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinDomainPoint hd
          ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ₀⟩) = z := by
        rw [joinSimplex_bernsteinDomainPoint_eq, hℓ_sum0, hzx]
      have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
        (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
      refine ⟨_, (halign.liftedFacet h0 ⟨ω, hω⟩).2, ?_⟩
      rw [← Finset.mem_coe, coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd
        (joinSimplex hO.le Sω hSω0 Sτ hSτ0) (by simpa using hrange)]
      exact hz_pt ▸ Set.mem_range_self _
    · have hβp : 0 < β.1 0 := Nat.pos_of_ne_zero hβ0
      rw [domainPoints_scaledProjectedOrange_of_pos halign hd hβp, Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨ω, hω, huω⟩ := mem_domainPoints_iff.mp hu
      obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
      have hu_range : u ∈ Set.range (Sω.bernsteinDomainPoint hβp) := by
        rw [← coe_faceDomainPoints_eq_range_bernsteinDomainPoint hβp Sω hSω_range]; exact huω
      obtain ⟨ℓ, hℓ⟩ := hu_range
      have hscale : ((β.1 0 : ℝ) / (d : ℝ)) • u =
          (1 / (d : ℝ)) • ∑ a : Fin (i + 1), (ℓ.1 a : ℝ) • Sω.points a := by
        rw [← hℓ, Affine.Simplex.bernsteinDomainPoint_def, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul, smul_smul]; congr 1
        have hbr : (β.1 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβp.ne'
        field_simp [hbr]
      have hz_pt : (joinSimplex hO.le Sω hSω0 Sτ hSτ0).bernsteinDomainPoint hd
          ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩) = z := by
        rw [joinSimplex_bernsteinDomainPoint_eq, ← hscale, hzx]
      have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
        (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
      refine ⟨_, (halign.liftedFacet h0 ⟨ω, hω⟩).2, ?_⟩
      rw [← Finset.mem_coe, coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd
        (joinSimplex hO.le Sω hSω0 Sτ hSτ0) (by simpa using hrange)]
      exact hz_pt ▸ Set.mem_range_self _

/-- Flat `SimplexMultiIndex (k - i) d` union form of Lemma 5.1. -/
theorem liftedOrange_domainPoints_eq_biUnion_univ (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {d : ℕ} (hd : 0 < d) :
    (halign.liftedOrange h0).domainPoints (halign.isOrange_liftedOrange h0).faces_finite d =
      (Finset.univ : Finset (SimplexMultiIndex (k - i) d)).biUnion
        (halign.liftedLayerDomainPoints Sτ hd) := by
  rw [halign.liftedOrange_domainPoints_eq_biUnion h0 Sτ hSτ0 hSτ_range hd]
  ext z; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.lt_succ_iff, mem_liftedLayerDomainPoints_iff, Finset.mem_image]
  exact ⟨fun ⟨j, _, β, hj, x, hx, hzx⟩ ↦ ⟨β, x, hj ▸ hx, hzx⟩,
    fun ⟨β, x, hx, hzx⟩ ↦ ⟨β.1 0, β.apply_le 0, β, rfl, x, hx, hzx⟩⟩

/-- Facet-by-facet form of Lemma 5.1: a point `z` lies in the degree-`d` domain
points of `halign.liftedOrange h0` iff `z = embedProj x + medialDomainPoint hO.le Sτ hd β` where
`β : SimplexMultiIndex (k - i) d` and `x` lies in the `(β.1 0 / d)`-scaled domain points of some
facet `ω ∈ halign.projectedOrange.facets`. -/
theorem mem_liftedOrange_domainPoints_iff_facet (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {d : ℕ} (hd : 0 < d) {z : EuclideanSpace ℝ (Fin k)} :
    z ∈ (halign.liftedOrange h0).domainPoints (halign.isOrange_liftedOrange h0).faces_finite d ↔
      ∃ (β : SimplexMultiIndex (k - i) d) (ω : halign.projectedOrange.facets),
        ∃ x ∈ if β.1 0 = 0 then {(0 : EuclideanSpace ℝ (Fin i))}
          else (faceDomainPoints ω.1 (β.1 0)).image (fun u ↦ ((β.1 0 : ℝ) / (d : ℝ)) • u),
        embedProj hO.le x + medialDomainPoint hO.le Sτ hd β = z := by
  rw [halign.liftedOrange_domainPoints_eq_biUnion_univ h0 Sτ hSτ0 hSτ_range hd,
    Finset.mem_biUnion]
  refine ⟨fun ⟨β, _, hzβ⟩ ↦ ?_, fun ⟨β, ω, x, hx, hzx⟩ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (halign.mem_liftedLayerDomainPoints_iff Sτ hd β).mp hzβ
    by_cases hβ0 : β.1 0 = 0
    · obtain ⟨ω, hω⟩ := halign.isOrange_projectedOrange.facets_nonempty
      rw [hβ0, domainPoints_scaledProjectedOrange_zero] at hx
      exact ⟨β, ⟨ω, hω⟩, x, by simp [hβ0, Finset.mem_singleton.mp hx], rfl⟩
    · have hβp : 0 < β.1 0 := Nat.pos_of_ne_zero hβ0
      rw [domainPoints_scaledProjectedOrange_of_pos halign hd hβp, Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨ω, hω, huω⟩ := mem_domainPoints_iff.mp hu
      refine ⟨β, ⟨ω, hω⟩, ((β.1 0 : ℝ) / (d : ℝ)) • u, ?_, rfl⟩
      simp only [hβ0, ↓reduceIte, Finset.mem_image]; exact ⟨u, huω, rfl⟩
  · refine ⟨β, Finset.mem_univ _, (halign.mem_liftedLayerDomainPoints_iff Sτ hd β).mpr ⟨x, ?_, hzx⟩⟩
    by_cases hβ0 : β.1 0 = 0
    · simp only [hβ0, ↓reduceIte, Finset.mem_singleton] at hx
      rw [hβ0, domainPoints_scaledProjectedOrange_zero, Finset.mem_singleton]; exact hx
    · have hβp : 0 < β.1 0 := Nat.pos_of_ne_zero hβ0
      simp only [hβ0, ↓reduceIte, Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [domainPoints_scaledProjectedOrange_of_pos halign hd hβp, Finset.mem_image]
      exact ⟨u, mem_domainPoints_iff.mpr ⟨ω.1, ω.2, hu⟩, rfl⟩

end IsMedialAligned

/-!
### 4. Minimal Determining Sets and Dimension Formulas (Theorem 5.2)
-/

section Theorem52MDS

private lemma card_fiber_simplexMultiIndex_zero' (m d j : ℕ) (hjd : j ≤ d) :
    Fintype.card {β : SimplexMultiIndex m d // β.1 0 = j} = m.multichoose (d - j) := by
  cases m with
  | zero =>
    by_cases h : j = d
    · subst h
      let _ : Unique {β : SimplexMultiIndex 0 j // β.1 0 = j} :=
        ⟨⟨⟨⟨fun _ ↦ j, by simp⟩, rfl⟩⟩, fun q ↦ Subtype.ext <| Subtype.ext <| funext fun a ↦
          by fin_cases a; exact q.2⟩
      rw [Fintype.card_unique, Nat.sub_self, Nat.multichoose_zero_right]
    · have _ : IsEmpty {β : SimplexMultiIndex 0 d // β.1 0 = j} :=
        ⟨fun q ↦ h <| by
          have hs := q.1.sum_eq; rw [Fin.sum_univ_one] at hs; exact q.2.symm.trans hs⟩
      obtain ⟨r₀, hr₀⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hjd h))
      rw [Fintype.card_eq_zero, hr₀, Nat.multichoose_zero_succ]
  | succ m' =>
    let e : {β : SimplexMultiIndex (m' + 1) d // β.1 0 = j} ≃ SimplexMultiIndex m' (d - j) :=
      { toFun := fun q ↦ ⟨fun t ↦ q.1.1 t.succ, by
          have hs := q.1.sum_eq; rw [Fin.sum_univ_succ, q.2] at hs; exact Nat.eq_sub_of_add_eq' hs⟩
        invFun := fun α ↦ ⟨⟨Fin.cons j α.1, by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simpa [α.sum_eq] using Nat.add_sub_of_le hjd⟩, rfl⟩
        left_inv := fun q ↦ Subtype.ext <| Subtype.ext <| funext (Fin.cases q.2.symm fun _ ↦ rfl)
        right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl }
    rw [Fintype.card_congr e, card_simplexMultiIndex, Nat.multichoose_eq,
      show m' + 1 + (d - j) - 1 = d - j + m' by omega, Nat.choose_symm_add]

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Lifted shifted set $\mathcal{M}' = \bigcup_{j=0}^d \{\mathcal{M}_j + \xi^\tau_{j,\dots}\}$
associated to layer subsets `M j ⊆ ℝ^i` (`0 ≤ j ≤ d`). -/
noncomputable def liftedMDS (_halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (M : ℕ → Finset (EuclideanSpace ℝ (Fin i))) : Finset (EuclideanSpace ℝ (Fin k)) :=
  by
    classical
    exact (Finset.univ : Finset (SimplexMultiIndex (k - i) d)).biUnion fun β ↦
      (M (β.1 0)).image fun x ↦ embedProj hO.le x + medialDomainPoint hO.le Sτ hd β

theorem liftedMDS_eq_biUnion_range (_halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (M : ℕ → Finset (EuclideanSpace ℝ (Fin i))) :
    _halign.liftedMDS Sτ hd M =
      by
        classical
        exact (Finset.range (d + 1)).biUnion fun j ↦
          ((Finset.univ : Finset (SimplexMultiIndex (k - i) d)).filter
              fun β ↦ β.1 0 = j).biUnion
            fun β ↦ (M j).image fun x ↦ embedProj hO.le x + medialDomainPoint hO.le Sτ hd β := by
  classical
  ext z; simp only [liftedMDS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
  exact ⟨fun ⟨β, x, hx, hzx⟩ ↦ ⟨β.1 0, β.apply_le 0, β, rfl, x, hx, hzx⟩,
    fun ⟨j, _, β, hj, x, hx, hzx⟩ ↦ ⟨β, x, hj ▸ hx, hzx⟩⟩

/-- Exact cardinality of `liftedMDS` (`\label{card}`, multichoose form for all `0 ≤ i ≤ k`):
`|\mathcal{M}'| = ∑ j, (k - i).multichoose (d - j) * |M j|`. -/
theorem card_liftedMDS_eq_sum_multichoose (halign : IsMedialAligned hO)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (M : ℕ → Finset (EuclideanSpace ℝ (Fin i))) :
    (halign.liftedMDS Sτ hd M).card =
      ∑ j ∈ Finset.range (d + 1), (k - i).multichoose (d - j) * (M j).card := by
  classical
  have hinj_pt : ∀ β, Function.Injective
      (fun x : EuclideanSpace ℝ (Fin i) ↦ embedProj hO.le x + medialDomainPoint hO.le Sτ hd β) :=
    fun β x₁ x₂ h ↦ by simpa using congrArg (orangeProj hO.le) h
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (SimplexMultiIndex (k - i) d))
      fun β ↦ (M (β.1 0)).image fun x ↦ embedProj hO.le x + medialDomainPoint hO.le Sτ hd β :=
    fun β₁ _ β₂ _ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨x₂, _, h12⟩ := Finset.mem_image.mp hz₂
      have hm := congrArg (medialProj hO.le) h12
      simp only [map_add, medialProj_embedProj, zero_add, medialProj_medialDomainPoint] at hm
      exact hne (Sτ.bernsteinDomainPoint_injective hd hm.symm)
  rw [liftedMDS, Finset.card_biUnion hdisj]
  simp_rw [Finset.card_image_of_injective _ (hinj_pt _)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun β _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (β.apply_le 0)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  let fib := (Finset.univ : Finset (SimplexMultiIndex (k - i) d)).filter fun β ↦ β.1 0 = j
  change ∑ β ∈ fib, (M (β.1 0)).card = _
  rw [Finset.sum_congr rfl fun β hβ ↦ by rw [(Finset.mem_filter.mp hβ).2], Finset.sum_const,
    smul_eq_mul, show fib.card = Fintype.card {β : SimplexMultiIndex (k - i) d // β.1 0 = j} from
      (Fintype.card_subtype _).symm,
    card_fiber_simplexMultiIndex_zero' (k - i) d j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Exact cardinality of `liftedMDS` (`\label{card}`, binomial form for `i < k`):
`|\mathcal{M}'| = ∑ j, (d + k - j - i - 1).choose (k - i - 1) * |M j|`. -/
theorem card_liftedMDS_eq_sum_choose (halign : IsMedialAligned hO) (hik : i < k)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) {d : ℕ} (hd : 0 < d)
    (M : ℕ → Finset (EuclideanSpace ℝ (Fin i))) :
    (halign.liftedMDS Sτ hd M).card =
      ∑ j ∈ Finset.range (d + 1), (d + k - j - i - 1).choose (k - i - 1) * (M j).card := by
  rw [halign.card_liftedMDS_eq_sum_multichoose Sτ hd M]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.multichoose_eq, show (k - i) + (d - j) - 1 = (d - j) + (k - i - 1) by omega,
    Nat.choose_symm_add, show (d - j) + (k - i - 1) = d + k - j - i - 1 by omega]

/-- **Theorem 5.2 (`\label{mds}`, MDS lifting)**: for `0 < d`, if `M j` is a minimal determining
set for `(halign.scaledProjectedOrange hd j).splineSpace r j` for every `0 ≤ j ≤ d`, then
`halign.liftedMDS Sτ hd M` is a minimal determining set for
`(halign.liftedOrange h0).splineSpace r d`. -/
theorem isMinimalDeterminingSet_liftedMDS (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {r d : ℕ} (hd : 0 < d) {M : ℕ → Finset (EuclideanSpace ℝ (Fin i))}
    (hM : ∀ j ≤ d, (halign.scaledProjectedOrange hd j).IsMinimalDeterminingSet
      (halign.faces_finite_scaledProjectedOrange hd j) r j (M j)) :
    (halign.liftedOrange h0).IsMinimalDeterminingSet
      (halign.isOrange_liftedOrange h0).faces_finite r d (halign.liftedMDS Sτ hd M) := by
  classical
  let hfin' := (halign.isOrange_liftedOrange h0).faces_finite
  have hsub : halign.liftedMDS Sτ hd M ⊆ (halign.liftedOrange h0).domainPoints hfin' d := by
    rw [halign.liftedOrange_domainPoints_eq_biUnion_univ h0 Sτ hSτ0 hSτ_range hd]
    intro z hz; rw [liftedMDS, Finset.mem_biUnion] at hz
    obtain ⟨β, _, hzβ⟩ := hz; rw [Finset.mem_image] at hzβ; obtain ⟨x, hx, rfl⟩ := hzβ
    refine Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _,
      (halign.mem_liftedLayerDomainPoints_iff Sτ hd β).mpr
        ⟨x, (isMinimalDeterminingSet_iff.mp (hM (β.1 0) (β.apply_le 0))).choose hx, rfl⟩⟩
  have hDet : (halign.liftedOrange h0).IsDeterminingSet hfin' r d (halign.liftedMDS Sτ hd M) := by
    refine isDeterminingSet_iff.mpr ⟨hsub, fun f hf ↦ ?_⟩
    apply (halign.liftedSplineLayerEquiv h0 Sτ hSτ0 hSτ_range r d).injective
    rw [map_zero]; funext β
    by_cases hj : β.1 0 = 0
    · have hM0 := hM 0 (Nat.zero_le d)
      have hm0_mem : (0 : EuclideanSpace ℝ (Fin i)) ∈ M 0 := by
        have hcard1 : (M 0).card = 1 := by
          rw [hM0.card_eq_finrank, halign.finrank_splineSpace_scaledProjectedOrange hd r 0]
          exact halign.projectedOrange.finrank_splineSpace_zero_of_common_point
            halign.isPure_projectedOrange halign.isOrange_projectedOrange.facets_nonempty (x₀ := 0)
            (Set.mem_iInter₂.mpr fun ω hω ↦ subset_convexHull ℝ _
              (halign.zero_mem_of_mem_projectedOrange_facets hω)) r
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hcard1 ▸ Nat.zero_lt_one)
        have hdom := (isMinimalDeterminingSet_iff.mp hM0).choose hx₀
        rw [domainPoints_scaledProjectedOrange_zero, Finset.mem_singleton] at hdom
        exact hdom ▸ hx₀
      have hz₀_mem : medialDomainPoint hO.le Sτ hd β ∈ halign.liftedMDS Sτ hd M :=
        Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_image.mpr
          ⟨0, by simpa [hj] using hm0_mem, by simp⟩⟩
      refine halign.projectedOrange.facetPolyLM_injective halign.isPure_projectedOrange
        finrank_euclideanSpace_fin r (β.1 0) ?_
      simp only [Pi.zero_apply, map_zero]; ext ω : 1
      obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ω
      rw [facetPolyLM_apply, Pi.zero_apply]
      refine Sω.ext_bernsteinCoeff finrank_euclideanSpace_fin fun ℓ ↦ ?_
      rw [map_zero]
      have hℓ0 : ℓ = ⟨fun _ ↦ 0, by simp [hj]⟩ :=
        Subtype.ext <| funext fun a ↦ Nat.eq_zero_of_le_zero (by simpa [hj] using ℓ.apply_le a)
      let J := joinSimplex hO.le Sω hSω0 Sτ hSτ0
      have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
        (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
      have hpt_eq : J.bernsteinDomainPoint hd ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩) =
          medialDomainPoint hO.le Sτ hd β := by
        rw [joinSimplex_bernsteinDomainPoint_eq hO.le Sω hSω0 Sτ hSτ0 hd β ℓ]
        simp [hℓ0]
      have hcoeff_eq :=
        (halign.liftedOrange h0).bernsteinSplineCoeff_bernsteinDomainPoint hfin'
          (halign.isOrange_liftedOrange h0).isPure finrank_euclideanSpace_fin hd f
          (halign.liftedFacet h0 ω) J (by simpa using hrange)
          ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩) (hpt_eq.symm ▸ hsub hz₀_mem)
      have hzero := hf ⟨medialDomainPoint hO.le Sτ hd β, hz₀_mem⟩
      rw [show (⟨J.bernsteinDomainPoint hd ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩),
          hpt_eq.symm ▸ hsub hz₀_mem⟩ : (halign.liftedOrange h0).domainPoints hfin' d) =
          ⟨medialDomainPoint hO.le Sτ hd β, hsub hz₀_mem⟩ from Subtype.ext hpt_eq] at hcoeff_eq
      rw [hzero] at hcoeff_eq
      rw [← halign.bernsteinCoeff_facetPoly_liftedSplineLayerEquiv_symm_idx h0 Sτ hSτ0 hSτ_range
        f ω Sω hSω0 hSω_range β ℓ]
      exact hcoeff_eq.symm
    · have hjp : 0 < β.1 0 := Nat.pos_of_ne_zero hj
      let Φ := scaleAffineEquiv i hd hjp
      have hMj_map : (halign.projectedOrange.map Φ Φ.injective.injOn
          fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩).IsMinimalDeterminingSet
            (halign.projectedOrange.finite_faces_map halign.isOrange_projectedOrange.faces_finite)
            r (β.1 0) (M (β.1 0)) :=
        (isMinimalDeterminingSet_congr (scaledProjectedOrange_of_pos halign hd hjp)
          _ _ _ _ _).mp (hM (β.1 0) (β.apply_le 0))
      obtain ⟨_, hMj_inj⟩ := isDeterminingSet_iff.mp hMj_map.isDeterminingSet
      let gβ := halign.liftedSplineLayerEquiv h0 Sτ hSτ0 hSτ_range r d f β
      let g' := (halign.projectedOrange.splineSpaceAffineEquiv Φ r (β.1 0)).symm gβ
      suffices hg' : g' = 0 from
        (halign.projectedOrange.splineSpaceAffineEquiv Φ r (β.1 0)).symm.injective
          (hg'.trans (map_zero _).symm)
      refine hMj_inj g' fun x ↦ ?_
      have hx_dom : x.1 ∈ (halign.projectedOrange.domainPoints
          halign.isOrange_projectedOrange.faces_finite (β.1 0)).image
            (fun y ↦ ((β.1 0 : ℝ) / (d : ℝ)) • y) := by
        rw [← domainPoints_scaledProjectedOrange_of_pos halign hd hjp]
        exact (isMinimalDeterminingSet_iff.mp (hM (β.1 0) (β.apply_le 0))).choose x.2
      obtain ⟨u, hu_dom, hux⟩ := Finset.mem_image.mp hx_dom
      obtain ⟨ω, hω, huω⟩ := mem_domainPoints_iff.mp hu_dom
      obtain ⟨Sω, hSω0, hSω_range⟩ := halign.exists_projectedFacet_simplex ⟨ω, hω⟩
      obtain ⟨ℓ, hℓ⟩ : u ∈ Set.range (Sω.bernsteinDomainPoint hjp) := by
        rw [← coe_faceDomainPoints_eq_range_bernsteinDomainPoint hjp Sω hSω_range]; exact huω
      have hz_mem : embedProj hO.le x.1 + medialDomainPoint hO.le Sτ hd β ∈
          halign.liftedMDS Sτ hd M :=
        Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      let J := joinSimplex hO.le Sω hSω0 Sτ hSτ0
      have hrange := range_joinSimplex_points hO.le Sω hSω0 Sτ hSτ0 hSω_range h0
        (fun _ hz ↦ halign.orangeProj_eq_zero hz) hSτ_range
      have hpt_eq : J.bernsteinDomainPoint hd ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩) =
          embedProj hO.le x.1 + medialDomainPoint hO.le Sτ hd β := by
        rw [joinSimplex_bernsteinDomainPoint_eq hO.le Sω hSω0 Sτ hSτ0 hd β ℓ]
        congr 1; rw [← hux, ← hℓ, Affine.Simplex.bernsteinDomainPoint_def, Finset.smul_sum,
          Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul, smul_smul]; congr 1
        have hbr : (β.1 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hjp.ne'
        field_simp [hbr]
      have h0_lift : (halign.liftedOrange h0).bernsteinSplineCoeff hfin' r d f
          ⟨J.bernsteinDomainPoint hd ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩),
            hpt_eq.symm ▸ hsub hz_mem⟩ = 0 := by
        rw [show (⟨J.bernsteinDomainPoint hd ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩),
            hpt_eq.symm ▸ hsub hz_mem⟩ : (halign.liftedOrange h0).domainPoints hfin' d) =
            ⟨_, hsub hz_mem⟩ from Subtype.ext hpt_eq]
        exact hf ⟨_, hz_mem⟩
      have h_proj_zero : halign.projectedOrange.bernsteinSplineCoeff
          halign.isOrange_projectedOrange.faces_finite r (β.1 0) gβ ⟨u, hu_dom⟩ = 0 := by
        have hcu := halign.projectedOrange.bernsteinSplineCoeff_bernsteinDomainPoint
          halign.isOrange_projectedOrange.faces_finite halign.isPure_projectedOrange
          finrank_euclideanSpace_fin hjp gβ ⟨ω, hω⟩ Sω hSω_range ℓ (hℓ.symm ▸ hu_dom)
        rw [show (⟨Sω.bernsteinDomainPoint hjp ℓ, hℓ.symm ▸ hu_dom⟩ :
            halign.projectedOrange.domainPoints halign.isOrange_projectedOrange.faces_finite
              (β.1 0)) = ⟨u, hu_dom⟩ from Subtype.ext hℓ] at hcu
        rw [hcu, ← halign.bernsteinCoeff_facetPoly_liftedSplineLayerEquiv_symm_idx h0 Sτ hSτ0
          hSτ_range f ⟨ω, hω⟩ Sω hSω0 hSω_range β ℓ,
          ← (halign.liftedOrange h0).bernsteinSplineCoeff_bernsteinDomainPoint hfin'
            (halign.isOrange_liftedOrange h0).isPure finrank_euclideanSpace_fin hd f
            (halign.liftedFacet h0 ⟨ω, hω⟩) J (by simpa using hrange)
            ((joinMultiIndexEquiv i k d hO.le).symm ⟨β, ℓ⟩) (hpt_eq.symm ▸ hsub hz_mem)]
        exact h0_lift
      have hcov := halign.projectedOrange.bernsteinSplineCoeff_splineSpaceAffineEquiv
        halign.isOrange_projectedOrange.faces_finite Φ r (β.1 0) g' ⟨u, hu_dom⟩
      rw [(halign.projectedOrange.splineSpaceAffineEquiv Φ r (β.1 0)).apply_symm_apply gβ,
        h_proj_zero] at hcov
      exact (congrArg (fun ξ ↦ (halign.projectedOrange.map Φ Φ.injective.injOn
        fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩).bernsteinSplineCoeff
          (halign.projectedOrange.finite_faces_map halign.isOrange_projectedOrange.faces_finite)
          r (β.1 0) g' ξ) (Subtype.ext (by simpa [Φ] using hux.symm))).trans hcov.symm
  have hcard : (halign.liftedMDS Sτ hd M).card =
      Module.finrank ℝ ((halign.liftedOrange h0).splineSpace r d) := by
    rw [halign.card_liftedMDS_eq_sum_multichoose Sτ hd M,
      ← halign.finrank_splineSpace_liftedOrange h0 r d,
      halign.finrank_splineSpace_eq_sum_multichoose r d]
    refine Finset.sum_congr rfl fun j hj ↦ congrArg ((k - i).multichoose (d - j) * ·) ?_
    rw [(hM j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).card_eq_finrank,
      halign.finrank_splineSpace_scaledProjectedOrange hd r j]
  exact isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank.mpr ⟨hDet, hcard⟩

/-- **Theorem 5.2**: dimension of `S^r_d(O')` (and `S^r_d(O)`) computed by
summing layer MDS cardinalities in multichoose form (`0 ≤ i ≤ k`). -/
theorem finrank_splineSpace_eq_card_liftedMDS (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {r d : ℕ} (hd : 0 < d) {M : ℕ → Finset (EuclideanSpace ℝ (Fin i))}
    (hM : ∀ j ≤ d, (halign.scaledProjectedOrange hd j).IsMinimalDeterminingSet
      (halign.faces_finite_scaledProjectedOrange hd j) r j (M j)) :
    Module.finrank ℝ ((halign.liftedOrange h0).splineSpace r d) =
      ∑ j ∈ Finset.range (d + 1), (k - i).multichoose (d - j) * (M j).card :=
  (halign.isMinimalDeterminingSet_liftedMDS h0 Sτ hSτ0 hSτ_range hd hM).card_eq_finrank.symm.trans
    (halign.card_liftedMDS_eq_sum_multichoose Sτ hd M)

/-- **Theorem 5.2 (`\label{card}`, binomial form for `i < k`)**: dimension of `S^r_d(O')` and
`S^r_d(O)` computed from layer MDS cardinalities `|M_j|`. -/
theorem finrank_splineSpace_eq_card_liftedMDS_choose (halign : IsMedialAligned hO) (hik : i < k)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {r d : ℕ} (hd : 0 < d) {M : ℕ → Finset (EuclideanSpace ℝ (Fin i))}
    (hM : ∀ j ≤ d, (halign.scaledProjectedOrange hd j).IsMinimalDeterminingSet
      (halign.faces_finite_scaledProjectedOrange hd j) r j (M j)) :
    Module.finrank ℝ ((halign.liftedOrange h0).splineSpace r d) =
        ∑ j ∈ Finset.range (d + 1), (d + k - j - i - 1).choose (k - i - 1) * (M j).card ∧
      Module.finrank ℝ (O.splineSpace r d) =
        ∑ j ∈ Finset.range (d + 1), (d + k - j - i - 1).choose (k - i - 1) * (M j).card := by
  have h1 : Module.finrank ℝ ((halign.liftedOrange h0).splineSpace r d) =
      ∑ j ∈ Finset.range (d + 1), (d + k - j - i - 1).choose (k - i - 1) * (M j).card :=
    (halign.isMinimalDeterminingSet_liftedMDS h0 Sτ hSτ0 hSτ_range hd hM).card_eq_finrank.symm.trans
      (halign.card_liftedMDS_eq_sum_choose hik Sτ hd M)
  exact ⟨h1, (halign.finrank_splineSpace_liftedOrange h0 r d).trans h1⟩

/-- Constructing a lifted MDS for `S^r_d(O')` from minimal determining sets `N j` on the unscaled
projected orange `halign.projectedOrange.splineSpace r j` via `(j / d)`-scaling (`j > 0`) and
`{0}` (`j = 0`), as described in the proof of Theorem 5.2 (`oranges.tex:749-751`). -/
theorem isMinimalDeterminingSet_liftedMDS_of_projected (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i)) (hSτ0 : Sτ.points 0 = 0)
    (hSτ_range : Set.range Sτ.points = medialProj hO.le '' (hO.medialSimplex : Set _))
    {r d : ℕ} (hd : 0 < d) {N : ℕ → Finset (EuclideanSpace ℝ (Fin i))}
    (hN : ∀ j ≤ d, halign.projectedOrange.IsMinimalDeterminingSet
      halign.isOrange_projectedOrange.faces_finite r j (N j)) :
    let M : ℕ → Finset (EuclideanSpace ℝ (Fin i)) := fun j ↦
      if j = 0 then {(0 : EuclideanSpace ℝ (Fin i))}
      else by classical exact (N j).image fun x ↦ ((j : ℝ) / (d : ℝ)) • x
    (halign.liftedOrange h0).IsMinimalDeterminingSet
      (halign.isOrange_liftedOrange h0).faces_finite r d (halign.liftedMDS Sτ hd M) := by
  intro M
  refine halign.isMinimalDeterminingSet_liftedMDS h0 Sτ hSτ0 hSτ_range hd fun j hj ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0; simpa [M] using halign.isMinimalDeterminingSet_scaledProjectedOrange_zero hd r
  · have hjp : 0 < j := Nat.pos_of_ne_zero hj0
    classical
    simpa [M, hj0] using (halign.isMinimalDeterminingSet_scaledProjectedOrange_iff_of_pos
      hd hjp r (N j)).mpr (hN j hj)

/-- Existence of a layered minimal determining set on `halign.liftedOrange h0` for `0 < d`. -/
theorem exists_lifted_isMinimalDeterminingSet (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex) (r : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (k - i))) (k - i))
      (M : ℕ → Finset (EuclideanSpace ℝ (Fin i))),
      (∀ j ≤ d, (halign.scaledProjectedOrange hd j).IsMinimalDeterminingSet
        (halign.faces_finite_scaledProjectedOrange hd j) r j (M j)) ∧
      (halign.liftedOrange h0).IsMinimalDeterminingSet
        (halign.isOrange_liftedOrange h0).faces_finite r d (halign.liftedMDS Sτ hd M) := by
  obtain ⟨Sτ, hSτ0, hSτ_range⟩ := halign.exists_medialSimplex_simplex h0
  let hex := fun j : ℕ ↦ (halign.scaledProjectedOrange hd j).exists_isMinimalDeterminingSet
    (halign.faces_finite_scaledProjectedOrange hd j) r j
  let M : ℕ → Finset (EuclideanSpace ℝ (Fin i)) := fun j ↦ (hex j).choose
  exact ⟨Sτ, M, fun j _ ↦ (hex j).choose_spec,
    halign.isMinimalDeterminingSet_liftedMDS h0 Sτ hSτ0 hSτ_range hd fun j _ ↦ (hex j).choose_spec⟩

/-- Degree-zero (`d = 0`) minimal determining set on `halign.liftedOrange h0`: the centroid of any
lifted facet `halign.liftedFacet h0 ω` forms a single-point MDS for `S^r_0(O')`. -/
theorem isMinimalDeterminingSet_liftedOrange_zero (halign : IsMedialAligned hO)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ hO.medialSimplex)
    (ω : halign.projectedOrange.facets) (r : ℕ) :
    let σ := halign.liftedFacet h0 ω
    let c := (σ.1.card : ℝ)⁻¹ • ∑ v ∈ σ.1, v
    (halign.liftedOrange h0).IsMinimalDeterminingSet
      (halign.isOrange_liftedOrange h0).faces_finite r 0 {c} := by
  intro σ c
  let Δ := halign.liftedOrange h0
  have hfin' := (halign.isOrange_liftedOrange h0).faces_finite
  have hσ_ne := Δ.nonempty_of_mem_faces (Δ.facets_subset σ.2)
  have hc_dom : c ∈ Δ.domainPoints hfin' 0 :=
    mem_domainPoints_iff.mpr ⟨σ.1, σ.2, (mem_faceDomainPoints_zero_iff hσ_ne).mpr rfl⟩
  have hsub : ({c} : Finset (EuclideanSpace ℝ (Fin k))) ⊆ Δ.domainPoints hfin' 0 :=
    Finset.singleton_subset_iff.mpr hc_dom
  have hzero_inter : (0 : EuclideanSpace ℝ (Fin k)) ∈
      ⋂ τ ∈ Δ.facets, convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin k))) :=
    Set.mem_iInter₂.mpr fun τ hτ ↦ subset_convexHull ℝ _
      ((halign.isOrange_liftedOrange h0).medialSimplex_subset_of_mem_facets hτ
        ((halign.medialSimplex_liftedOrange h0).symm ▸ h0))
  have hDet : Δ.IsDeterminingSet hfin' r 0 {c} := by
    refine isDeterminingSet_iff.mpr ⟨hsub, fun f hf ↦ ?_⟩
    have hc_mem : c ∈ Δ.space := Δ.domainPoints_subset_space hfin' 0 hc_dom
    have hfc0 : f.1 ⟨c, hc_mem⟩ = 0 := by simpa using hf ⟨c, Finset.mem_singleton_self c⟩
    have hconst : ∀ x y : Δ.space, f.1 x = f.1 y := fun x y ↦ by
      let e := Δ.splineSpaceZeroEquivOfCommonPoint (halign.isPure_liftedOrange h0)
        (halign.isOrange_liftedOrange h0).facets_nonempty hzero_inter r
      rw [← e.symm_apply_apply f]; simp [e]
    ext x; rw [hconst x ⟨c, hc_mem⟩, hfc0]; rfl
  have hcard : ({c} : Finset (EuclideanSpace ℝ (Fin k))).card =
      Module.finrank ℝ (Δ.splineSpace r 0) := by
    rw [Finset.card_singleton, Δ.finrank_splineSpace_zero_of_common_point
      (halign.isPure_liftedOrange h0) (halign.isOrange_liftedOrange h0).facets_nonempty
      hzero_inter r]
  exact isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank.mpr ⟨hDet, hcard⟩

end IsMedialAligned

end Theorem52MDS

end Papers.arxiv_2307_09627
