module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossLaplacian
public import Papers.arxiv_2305_05860.CrossHomology

import Mathlib.Tactic.Abel

/-!
# Harmonic Cross-Forms, Hodge Decomposition, and Cross-Homology Isomorphism

Harmonic cross-form subspaces `\mathcal{H}^{(1)}_{k,l} = \ker L^T_{k,l}` and
`\mathcal{H}^{(2)}_{k,l} = \ker L^B_{k,l}`, three-way orthogonal Hodge decompositions on
`WeightedCrossForm`, real cross-cohomology modules and their harmonic isomorphisms, weight-rescaled
chain duality between cross-forms and cross-chains, Lemma B.1 identifying harmonic cross-forms with
real cross-homology classes for all `(k, l)`, and weight independence of harmonic dimension
(`\dim \ker L^s_{k,l} = \beta^{(s)}_{k,l}`).

## Main declarations

- `Papers.arxiv_2305_05860.topHarmonicSpace`, `Papers.arxiv_2305_05860.botHarmonicSpace`,
  `Papers.arxiv_2305_05860.TopCrossCohomology`, `Papers.arxiv_2305_05860.BotCrossCohomology`.
- `Papers.arxiv_2305_05860.ker_topCoboundary_eq_sup`,
  `Papers.arxiv_2305_05860.sup_top_hodge_subspaces_eq_top`,
  `Papers.arxiv_2305_05860.existsUnique_top_hodge_decomposition`,
  `Papers.arxiv_2305_05860.topHarmonicCohomologyEquiv`,
  `Papers.arxiv_2305_05860.botHarmonicCohomologyEquiv`.
- `Papers.arxiv_2305_05860.topWeightScaleEquiv`,
  `Papers.arxiv_2305_05860.topHarmonicHomologyEquiv`,
  `Papers.arxiv_2305_05860.botHarmonicHomologyEquiv`,
  `Papers.arxiv_2305_05860.finrank_topHarmonicSpace_eq_bettiTop`,
  `Papers.arxiv_2305_05860.finrank_botHarmonicSpace_eq_bettiBot`,
  `Papers.arxiv_2305_05860.isInvertible_topCrossLaplacian_iff`,
  `Papers.arxiv_2305_05860.isInvertible_botCrossLaplacian_iff`,
  `Papers.arxiv_2305_05860.exists_ne_zero_inner_topCrossLaplacian_eq_zero_of_bettiTop_pos`,
  `Papers.arxiv_2305_05860.exists_ne_zero_inner_botCrossLaplacian_eq_zero_of_bettiBot_pos`.

## Source correspondence

- `hodge.tex:115-120`: harmonic cross-forms and homology isomorphisms.
- `SI_harmonic_cross_forms.tex:1-61`: orthogonal Hodge decomposition (Eqs. (14)–(15)), Lemma B.1
  (Eqs. (13), (16)), and equality of harmonic dimensions with cross-Betti numbers (Eq. (18)).

## Formalization Notes

- In `hodge.tex:77`, `L^T_{k,l}` is claimed to be positive definite; whenever
  `\beta^{(1)}_{k,l}(X; ℝ) > 0`, `L^T_{k,l}` has a nontrivial harmonic kernel and is only
  positive semidefinite (`exists_ne_zero_inner_topCrossLaplacian_eq_zero_of_bettiTop_pos`,
  `exists_ne_zero_inner_botCrossLaplacian_eq_zero_of_bettiBot_pos`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_05860

/-! ### 1. Harmonic cross-form subspaces and orthogonal Hodge decompositions -/

section HarmonicAndCohomology

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Space of top harmonic `(k, l)`-cross-forms `\mathcal{H}^{(1)}_{k,l} = \ker L^T_{k,l}`. -/
def topHarmonicSpace [LinearOrder V₁] (k l : ℤ) :
    Submodule ℝ (WeightedCrossForm X w hw k l) :=
  LinearMap.ker (topCrossLaplacian X w hw k l).toLinearMap

/-- Definitional equation for `topHarmonicSpace`. -/
theorem topHarmonicSpace_def [LinearOrder V₁] (k l : ℤ) :
    topHarmonicSpace X w hw k l = LinearMap.ker (topCrossLaplacian X w hw k l).toLinearMap :=
  rfl

/-- Membership in `topHarmonicSpace` is equivalent to annihilation by `topCrossLaplacian`. -/
@[simp, grind =]
theorem mem_topHarmonicSpace_iff [LinearOrder V₁] {k l : ℤ}
    {φ : WeightedCrossForm X w hw k l} :
    φ ∈ topHarmonicSpace X w hw k l ↔ topCrossLaplacian X w hw k l φ = 0 :=
  LinearMap.mem_ker

/-- Space of bottom harmonic `(k, l)`-cross-forms `\mathcal{H}^{(2)}_{k,l} = \ker L^B_{k,l}`. -/
def botHarmonicSpace [LinearOrder V₂] (k l : ℤ) :
    Submodule ℝ (WeightedCrossForm X w hw k l) :=
  LinearMap.ker (botCrossLaplacian X w hw k l).toLinearMap

/-- Definitional equation for `botHarmonicSpace`. -/
theorem botHarmonicSpace_def [LinearOrder V₂] (k l : ℤ) :
    botHarmonicSpace X w hw k l = LinearMap.ker (botCrossLaplacian X w hw k l).toLinearMap :=
  rfl

/-- Membership in `botHarmonicSpace` is equivalent to annihilation by `botCrossLaplacian`. -/
@[simp, grind =]
theorem mem_botHarmonicSpace_iff [LinearOrder V₂] {k l : ℤ}
    {φ : WeightedCrossForm X w hw k l} :
    φ ∈ botHarmonicSpace X w hw k l ↔ botCrossLaplacian X w hw k l φ = 0 :=
  LinearMap.mem_ker

/-- Layer swap identifies `botHarmonicSpace X` with `topHarmonicSpace X.swap`. -/
theorem swapFormEquiv_mem_botHarmonicSpace_iff [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    WeightedCrossForm.swapFormEquiv X w hw k l φ ∈
        topHarmonicSpace X.swap (WeightedCrossForm.swapWeight X w)
          (WeightedCrossForm.isPositiveWeight_swap X w hw) l k ↔
      φ ∈ botHarmonicSpace X w hw k l := by
  rw [mem_topHarmonicSpace_iff, mem_botHarmonicSpace_iff, ← swapFormEquiv_botCrossLaplacian,
    map_eq_zero_iff _ (WeightedCrossForm.swapFormEquiv X w hw k l).injective]

/-- Every incoming top coboundary lies in `\ker δ^{(1)}_{k,l}`. -/
theorem range_topInCoboundary_le_ker_topCoboundary [LinearOrder V₁] (k l : ℤ) :
    LinearMap.range (topInCoboundary X w hw k l).toLinearMap ≤
      LinearMap.ker (topCoboundary X w hw k l).toLinearMap := by
  rintro _ ⟨ψ, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, topCoboundary_comp_topInCoboundary, zero_apply]

/-- Every incoming bottom coboundary lies in `\ker δ^{(2)}_{k,l}`. -/
theorem range_botInCoboundary_le_ker_botCoboundary [LinearOrder V₂] (k l : ℤ) :
    LinearMap.range (botInCoboundary X w hw k l).toLinearMap ≤
      LinearMap.ker (botCoboundary X w hw k l).toLinearMap := by
  rintro _ ⟨ψ, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, botCoboundary_comp_botInCoboundary, zero_apply]

/-- Top harmonic cross-forms equal `\ker (δ^{(1)}_{k-1,l})^* ⊓ \ker δ^{(1)}_{k,l}`. -/
theorem topHarmonicSpace_eq_inf_ker [LinearOrder V₁] (k l : ℤ) :
    topHarmonicSpace X w hw k l =
      LinearMap.ker (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l)).toLinearMap ⊓
        LinearMap.ker (topCoboundary X w hw k l).toLinearMap :=
  ker_topCrossLaplacian X w hw k l

/-- Top harmonic cross-forms equal `(\mathrm{im}\,δ^{(1)}_{k-1,l})ᗮ ⊓ \ker δ^{(1)}_{k,l}`. -/
theorem topHarmonicSpace_eq_orthogonal_inf_ker [LinearOrder V₁] (k l : ℤ) :
    topHarmonicSpace X w hw k l =
      (LinearMap.range (topInCoboundary X w hw k l).toLinearMap)ᗮ ⊓
        LinearMap.ker (topCoboundary X w hw k l).toLinearMap := by
  rw [topHarmonicSpace_eq_inf_ker, ← ContinuousLinearMap.orthogonal_range]

/-- Bottom harmonic cross-forms equal `\ker (δ^{(2)}_{k,l-1})^* ⊓ \ker δ^{(2)}_{k,l}`. -/
theorem botHarmonicSpace_eq_inf_ker [LinearOrder V₂] (k l : ℤ) :
    botHarmonicSpace X w hw k l =
      LinearMap.ker (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l)).toLinearMap ⊓
        LinearMap.ker (botCoboundary X w hw k l).toLinearMap :=
  ker_botCrossLaplacian X w hw k l

/-- Bottom harmonic cross-forms equal `(\mathrm{im}\,δ^{(2)}_{k,l-1})ᗮ ⊓ \ker δ^{(2)}_{k,l}`. -/
theorem botHarmonicSpace_eq_orthogonal_inf_ker [LinearOrder V₂] (k l : ℤ) :
    botHarmonicSpace X w hw k l =
      (LinearMap.range (botInCoboundary X w hw k l).toLinearMap)ᗮ ⊓
        LinearMap.ker (botCoboundary X w hw k l).toLinearMap := by
  rw [botHarmonicSpace_eq_inf_ker, ← ContinuousLinearMap.orthogonal_range]

private theorem orthogonal_ker_topCoboundary [LinearOrder V₁] (k l : ℤ) :
    (LinearMap.ker (topCoboundary X w hw k l).toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap := by
  rw [ContinuousLinearMap.orthogonal_ker,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

private theorem orthogonal_ker_botCoboundary [LinearOrder V₂] (k l : ℤ) :
    (LinearMap.ker (botCoboundary X w hw k l).toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap := by
  rw [ContinuousLinearMap.orthogonal_ker,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

/-- Incoming top coboundaries are orthogonal to top harmonic cross-forms. -/
theorem isOrtho_range_topInCoboundary_topHarmonicSpace [LinearOrder V₁] (k l : ℤ) :
    LinearMap.range (topInCoboundary X w hw k l).toLinearMap ⟂
      topHarmonicSpace X w hw k l := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, topHarmonicSpace_eq_orthogonal_inf_ker]
  exact inf_le_left

/-- Top harmonic cross-forms are orthogonal to `\mathrm{im}\,(δ^{(1)}_{k,l})^*`. -/
theorem isOrtho_topHarmonicSpace_range_adjoint_topCoboundary [LinearOrder V₁] (k l : ℤ) :
    topHarmonicSpace X w hw k l ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_topCoboundary, Submodule.orthogonal_orthogonal,
    topHarmonicSpace_eq_orthogonal_inf_ker]
  exact inf_le_right

/-- Incoming top coboundaries are orthogonal to `\mathrm{im}\,(δ^{(1)}_{k,l})^*`. -/
theorem isOrtho_range_topInCoboundary_range_adjoint_topCoboundary [LinearOrder V₁] (k l : ℤ) :
    LinearMap.range (topInCoboundary X w hw k l).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_topCoboundary, Submodule.orthogonal_orthogonal]
  exact range_topInCoboundary_le_ker_topCoboundary X w hw k l

/-- Incoming top coboundaries and top harmonic cross-forms have trivial intersection. -/
theorem disjoint_range_topInCoboundary_topHarmonicSpace [LinearOrder V₁] (k l : ℤ) :
    Disjoint (LinearMap.range (topInCoboundary X w hw k l).toLinearMap)
      (topHarmonicSpace X w hw k l) :=
  (isOrtho_range_topInCoboundary_topHarmonicSpace X w hw k l).disjoint

/-- Top cocycle splitting:
`\ker δ^{(1)}_{k,l} = \mathrm{im}\,δ^{(1)}_{k-1,l} ⊔ \mathcal{H}^{(1)}_{k,l}`. -/
theorem ker_topCoboundary_eq_sup [LinearOrder V₁] (k l : ℤ) :
    LinearMap.ker (topCoboundary X w hw k l).toLinearMap =
      LinearMap.range (topInCoboundary X w hw k l).toLinearMap ⊔
        topHarmonicSpace X w hw k l := by
  rw [topHarmonicSpace_eq_orthogonal_inf_ker]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (range_topInCoboundary_le_ker_topCoboundary X w hw k l)).symm

/-- Three-way orthogonal Hodge decomposition of `C^{k,l}(X, w)` for the top cross-Laplacian. -/
theorem sup_top_hodge_subspaces_eq_top [LinearOrder V₁] (k l : ℤ) :
    LinearMap.range (topInCoboundary X w hw k l).toLinearMap ⊔
      topHarmonicSpace X w hw k l ⊔
      LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap =
      ⊤ := by
  rw [← ker_topCoboundary_eq_sup, ← orthogonal_ker_topCoboundary]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

private theorem existsUnique_three_way_orthogonal_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U H V : Submodule ℝ E) (hUH : U ⟂ H) (hUV : U ⟂ V)
    (hHV : H ⟂ V) (hsup : U ⊔ H ⊔ V = ⊤) (x : E) :
    ∃! uhv : U × H × V, x = (uhv.1 : E) + (uhv.2.1 : E) + (uhv.2.2 : E) := by
  have hUHV : (U ⊔ H) ⟂ V := Submodule.isOrtho_sup_left.mpr ⟨hUV, hHV⟩
  obtain ⟨uh, huh, v, hv, hx_eq⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := x))
  obtain ⟨u, hu, h, hh, huh_eq⟩ := Submodule.mem_sup.mp huh
  refine ⟨(⟨u, hu⟩, ⟨h, hh⟩, ⟨v, hv⟩), by dsimp only; rw [huh_eq, hx_eq], ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨h', hh'⟩, ⟨v', hv'⟩⟩ hsum'
  dsimp only at hsum'
  have hsub_UV : (u + h) - (u' + h') = v' - v := by
    have heq1 : (u + h) + v = (u' + h') + v' := by rw [huh_eq, hx_eq, hsum']
    calc (u + h) - (u' + h') = ((u + h) + v) - ((u' + h') + v) := by abel
      _ = v' - v := by rw [heq1]; abel
  have hzero_UV : (u + h) - (u' + h') = 0 := (Submodule.mem_bot ℝ).mp (hUHV.disjoint.le_bot
    ⟨Submodule.sub_mem _ (Submodule.add_mem_sup hu hh) (Submodule.add_mem_sup hu' hh'),
      hsub_UV ▸ Submodule.sub_mem _ hv' hv⟩)
  have hsub_UH : u - u' = h' - h := by
    calc u - u' = (u + h) - (u' + h) := by abel
      _ = h' - h := by rw [sub_eq_zero.mp hzero_UV]; abel
  have hzero_UH : u - u' = 0 := (Submodule.mem_bot ℝ).mp
    (hUH.disjoint.le_bot ⟨Submodule.sub_mem _ hu hu', hsub_UH ▸ Submodule.sub_mem _ hh' hh⟩)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero_UH).symm)
    (Prod.ext (Subtype.ext (sub_eq_zero.mp (hsub_UH.symm.trans hzero_UH)))
      (Subtype.ext (sub_eq_zero.mp (hsub_UV.symm.trans hzero_UV))))

private theorem starProjection_sub_mem_of_isOrtho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B H : Submodule ℝ E}
    [H.HasOrthogonalProjection] (hBH : B ⟂ H) {z : E} (hz : z ∈ B ⊔ H) :
    H.starProjection z - z ∈ B := by
  obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp hz
  have hb0 : H.starProjection b = 0 := LinearMap.mem_ker.mp
    ((Submodule.ker_starProjection H).symm ▸ (Submodule.isOrtho_iff_le.mp hBH hb))
  have hproj : H.starProjection z = h := by
    rw [← hbh, map_add, hb0, H.starProjection_eq_self_iff.mpr hh, zero_add]
  rw [hproj, show h - z = -b from by rw [← hbh]; abel]
  exact Submodule.neg_mem _ hb

/-- Unique three-way orthogonal Hodge decomposition of every `φ ∈ C^{k,l}(X, w)` for the top
cross-Laplacian. -/
theorem existsUnique_top_hodge_decomposition [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    ∃! uhv :
      LinearMap.range (topInCoboundary X w hw k l).toLinearMap × topHarmonicSpace X w hw k l ×
        LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap,
      φ = (uhv.1 : WeightedCrossForm X w hw k l) + (uhv.2.1 : WeightedCrossForm X w hw k l) +
        (uhv.2.2 : WeightedCrossForm X w hw k l) :=
  existsUnique_three_way_orthogonal_sum _ _ _
    (isOrtho_range_topInCoboundary_topHarmonicSpace X w hw k l)
    (isOrtho_range_topInCoboundary_range_adjoint_topCoboundary X w hw k l)
    (isOrtho_topHarmonicSpace_range_adjoint_topCoboundary X w hw k l)
    (sup_top_hodge_subspaces_eq_top X w hw k l) φ

/-- Incoming bottom coboundaries are orthogonal to bottom harmonic cross-forms. -/
theorem isOrtho_range_botInCoboundary_botHarmonicSpace [LinearOrder V₂] (k l : ℤ) :
    LinearMap.range (botInCoboundary X w hw k l).toLinearMap ⟂
      botHarmonicSpace X w hw k l := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, botHarmonicSpace_eq_orthogonal_inf_ker]
  exact inf_le_left

/-- Bottom harmonic cross-forms are orthogonal to `\mathrm{im}\,(δ^{(2)}_{k,l})^*`. -/
theorem isOrtho_botHarmonicSpace_range_adjoint_botCoboundary [LinearOrder V₂] (k l : ℤ) :
    botHarmonicSpace X w hw k l ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_botCoboundary, Submodule.orthogonal_orthogonal,
    botHarmonicSpace_eq_orthogonal_inf_ker]
  exact inf_le_right

/-- Incoming bottom coboundaries are orthogonal to `\mathrm{im}\,(δ^{(2)}_{k,l})^*`. -/
theorem isOrtho_range_botInCoboundary_range_adjoint_botCoboundary [LinearOrder V₂] (k l : ℤ) :
    LinearMap.range (botInCoboundary X w hw k l).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_botCoboundary, Submodule.orthogonal_orthogonal]
  exact range_botInCoboundary_le_ker_botCoboundary X w hw k l

/-- Bottom cocycle splitting:
`\ker δ^{(2)}_{k,l} = \mathrm{im}\,δ^{(2)}_{k,l-1} ⊔ \mathcal{H}^{(2)}_{k,l}`. -/
theorem ker_botCoboundary_eq_sup [LinearOrder V₂] (k l : ℤ) :
    LinearMap.ker (botCoboundary X w hw k l).toLinearMap =
      LinearMap.range (botInCoboundary X w hw k l).toLinearMap ⊔
        botHarmonicSpace X w hw k l := by
  rw [botHarmonicSpace_eq_orthogonal_inf_ker]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (range_botInCoboundary_le_ker_botCoboundary X w hw k l)).symm

/-- Three-way orthogonal Hodge decomposition of `C^{k,l}(X, w)` for the bottom cross-Laplacian. -/
theorem sup_bot_hodge_subspaces_eq_top [LinearOrder V₂] (k l : ℤ) :
    LinearMap.range (botInCoboundary X w hw k l).toLinearMap ⊔
      botHarmonicSpace X w hw k l ⊔
      LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap =
      ⊤ := by
  rw [← ker_botCoboundary_eq_sup, ← orthogonal_ker_botCoboundary]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Unique three-way orthogonal Hodge decomposition of every `φ ∈ C^{k,l}(X, w)` for the bottom
cross-Laplacian. -/
theorem existsUnique_bot_hodge_decomposition [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    ∃! uhv :
      LinearMap.range (botInCoboundary X w hw k l).toLinearMap × botHarmonicSpace X w hw k l ×
        LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap,
      φ = (uhv.1 : WeightedCrossForm X w hw k l) + (uhv.2.1 : WeightedCrossForm X w hw k l) +
        (uhv.2.2 : WeightedCrossForm X w hw k l) :=
  existsUnique_three_way_orthogonal_sum _ _ _
    (isOrtho_range_botInCoboundary_botHarmonicSpace X w hw k l)
    (isOrtho_range_botInCoboundary_range_adjoint_botCoboundary X w hw k l)
    (isOrtho_botHarmonicSpace_range_adjoint_botCoboundary X w hw k l)
    (sup_bot_hodge_subspaces_eq_top X w hw k l) φ

/-- Top `(k, l)`-cross-cohomology space `\ker δ^{(1)}_{k,l} / \mathrm{im}\,δ^{(1)}_{k-1,l}`. -/
abbrev TopCrossCohomology [LinearOrder V₁] (k l : ℤ) : Type _ :=
  LinearMap.ker (topCoboundary X w hw k l).toLinearMap ⧸
    (LinearMap.range (topInCoboundary X w hw k l).toLinearMap).comap
      (LinearMap.ker (topCoboundary X w hw k l).toLinearMap).subtype

/-- Bottom `(k, l)`-cross-cohomology space `\ker δ^{(2)}_{k,l} / \mathrm{im}\,δ^{(2)}_{k,l-1}`. -/
abbrev BotCrossCohomology [LinearOrder V₂] (k l : ℤ) : Type _ :=
  LinearMap.ker (botCoboundary X w hw k l).toLinearMap ⧸
    (LinearMap.range (botInCoboundary X w hw k l).toLinearMap).comap
      (LinearMap.ker (botCoboundary X w hw k l).toLinearMap).subtype

/-- Linear isomorphism `\mathcal{H}^{(1)}_{k,l} ≃ₗ[ℝ] H^{k,l}_{(1)}(X)` identifying top
harmonic cross-forms with top cross-cohomology (`SI_harmonic_cross_forms.tex:37, 54`). -/
def topHarmonicCohomologyEquiv [LinearOrder V₁] (k l : ℤ) :
    topHarmonicSpace X w hw k l ≃ₗ[ℝ] TopCrossCohomology X w hw k l where
  toFun h := Submodule.Quotient.mk ⟨h.1,
    ((topHarmonicSpace_eq_orthogonal_inf_ker X w hw k l).le h.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ((LinearMap.range (topInCoboundary X w hw k l).toLinearMap).comap
      (LinearMap.ker (topCoboundary X w hw k l).toLinearMap).subtype).liftQ
    (((topHarmonicSpace X w hw k l).starProjection.toLinearMap.comp
      (LinearMap.ker (topCoboundary X w hw k l).toLinearMap).subtype).codRestrict
      (topHarmonicSpace X w hw k l) fun _ ↦
        (topHarmonicSpace X w hw k l).starProjection_apply_mem _)
    (by
      intro z hz
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hz
      have hortho : z.1 ∈ (topHarmonicSpace X w hw k l)ᗮ := Submodule.isOrtho_iff_le.mp
        (isOrtho_range_topInCoboundary_topHarmonicSpace X w hw k l) hz
      rw [← Submodule.ker_starProjection] at hortho
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hortho)))
  left_inv h := Subtype.ext
    ((topHarmonicSpace X w hw k l).starProjection_eq_self_iff.mpr h.2)
  right_inv q := by
    let B := (LinearMap.range (topInCoboundary X w hw k l).toLinearMap).comap
      (LinearMap.ker (topCoboundary X w hw k l).toLinearMap).subtype
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective B q
    refine (Submodule.Quotient.eq _).mpr ((Submodule.mem_comap).mpr ?_)
    change (topHarmonicSpace X w hw k l).starProjection z - z ∈
      LinearMap.range (topInCoboundary X w hw k l).toLinearMap
    exact starProjection_sub_mem_of_isOrtho
      (isOrtho_range_topInCoboundary_topHarmonicSpace X w hw k l)
      ((ker_topCoboundary_eq_sup X w hw k l).le hz)

/-- Linear isomorphism `\mathcal{H}^{(2)}_{k,l} ≃ₗ[ℝ] H^{k,l}_{(2)}(X)` identifying bottom
harmonic cross-forms with bottom cross-cohomology. -/
def botHarmonicCohomologyEquiv [LinearOrder V₂] (k l : ℤ) :
    botHarmonicSpace X w hw k l ≃ₗ[ℝ] BotCrossCohomology X w hw k l where
  toFun h := Submodule.Quotient.mk ⟨h.1,
    ((botHarmonicSpace_eq_orthogonal_inf_ker X w hw k l).le h.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ((LinearMap.range (botInCoboundary X w hw k l).toLinearMap).comap
      (LinearMap.ker (botCoboundary X w hw k l).toLinearMap).subtype).liftQ
    (((botHarmonicSpace X w hw k l).starProjection.toLinearMap.comp
      (LinearMap.ker (botCoboundary X w hw k l).toLinearMap).subtype).codRestrict
      (botHarmonicSpace X w hw k l) fun _ ↦
        (botHarmonicSpace X w hw k l).starProjection_apply_mem _)
    (by
      intro z hz
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hz
      have hortho : z.1 ∈ (botHarmonicSpace X w hw k l)ᗮ := Submodule.isOrtho_iff_le.mp
        (isOrtho_range_botInCoboundary_botHarmonicSpace X w hw k l) hz
      rw [← Submodule.ker_starProjection] at hortho
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hortho)))
  left_inv h := Subtype.ext
    ((botHarmonicSpace X w hw k l).starProjection_eq_self_iff.mpr h.2)
  right_inv q := by
    let B := (LinearMap.range (botInCoboundary X w hw k l).toLinearMap).comap
      (LinearMap.ker (botCoboundary X w hw k l).toLinearMap).subtype
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective B q
    refine (Submodule.Quotient.eq _).mpr ((Submodule.mem_comap).mpr ?_)
    change (botHarmonicSpace X w hw k l).starProjection z - z ∈
      LinearMap.range (botInCoboundary X w hw k l).toLinearMap
    exact starProjection_sub_mem_of_isOrtho
      (isOrtho_range_botInCoboundary_botHarmonicSpace X w hw k l)
      ((ker_botCoboundary_eq_sup X w hw k l).le hz)

end HarmonicAndCohomology

/-! ### 2. Weight-rescaled duality and harmonic-to-homology isomorphism (Lemma B.1) -/

section WeightScaleAndHomology

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Diagonal weight-rescaling isomorphism `C^{k,l}(X, w) ≃ₗ[ℝ] C_{k,l}(X; ℝ)` given by
`φ ↦ (a ↦ w(a) φ(a))`, which intertwines adjoint cross-coboundaries with cross-boundaries. -/
def topWeightScaleEquiv (k l : ℤ) :
    WeightedCrossForm X w hw k l ≃ₗ[ℝ] CrossChain X ℝ k l where
  toFun φ := Finsupp.ofSupportFinite (fun a ↦ w a * φ a) (Set.toFinite _)
  invFun z := ⟨fun a ↦ (w a)⁻¹ * z a⟩
  left_inv φ := by ext a; simp [(hw a).ne']
  right_inv z := by ext a; simp [(hw a).ne']
  map_add' φ ψ := by ext a; simp [mul_add]
  map_smul' r φ := by ext a; simp [mul_left_comm]

/-- Coordinate evaluation of `topWeightScaleEquiv X w hw k l φ` at a cell `a`. -/
@[simp, grind =]
theorem topWeightScaleEquiv_apply {k l : ℤ} (φ : WeightedCrossForm X w hw k l)
    (a : X.Cell k l) :
    topWeightScaleEquiv X w hw k l φ a = w a * φ a :=
  rfl

/-- Coordinate evaluation of `(topWeightScaleEquiv X w hw k l).symm z` at a cell `a`. -/
@[simp, grind =]
theorem topWeightScaleEquiv_symm_apply {k l : ℤ} (z : CrossChain X ℝ k l) (a : X.Cell k l) :
    (topWeightScaleEquiv X w hw k l).symm z a = (w a)⁻¹ * z a :=
  rfl

/-- `topWeightScaleEquiv` intertwines `swapFormEquiv` with `swapChainEquiv`. -/
theorem swapChainEquiv_topWeightScaleEquiv {k l : ℤ} (φ : WeightedCrossForm X w hw k l) :
    swapChainEquiv X ℝ k l (topWeightScaleEquiv X w hw k l φ) =
      topWeightScaleEquiv X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (WeightedCrossForm.swapFormEquiv X w hw k l φ) := by
  ext b
  obtain ⟨a, rfl⟩ := (CrossBicomplex.Cell.swapEquiv X k l).surjective b
  have hconv : ((swapChainEquiv X ℝ k l) (topWeightScaleEquiv X w hw k l φ))
      (CrossBicomplex.Cell.swap a) = (topWeightScaleEquiv X w hw k l φ) a := by
    rw [← swapChainEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  change ((swapChainEquiv X ℝ k l) (topWeightScaleEquiv X w hw k l φ))
      (CrossBicomplex.Cell.swap a) = _
  rw [hconv, topWeightScaleEquiv_apply, topWeightScaleEquiv_apply]
  change _ = WeightedCrossForm.swapWeight X w (CrossBicomplex.Cell.swap a) *
    WeightedCrossForm.swapFormEquiv X w hw k l φ (CrossBicomplex.Cell.swap a)
  rw [WeightedCrossForm.swapWeight_swap, WeightedCrossForm.swapFormEquiv_apply_swap]

/-- `topWeightScaleEquiv` intertwines `(δ^{(1)}_{k-1,l})^*` with `∂^{(1)}_{k,l}`. -/
theorem topWeightScaleEquiv_adjoint_topInCoboundary [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    topWeightScaleEquiv X w hw (k - 1) l
        (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l) φ) =
      topBoundary X ℝ k l (topWeightScaleEquiv X w hw k l φ) := by
  classical
  let _ := Fintype.ofFinite (X.Cell k l)
  ext d
  rw [topWeightScaleEquiv_apply, adjoint_topInCoboundary_apply, Finset.mul_sum]
  have hrhs : topBoundary X ℝ k l (topWeightScaleEquiv X w hw k l φ) d =
      ∑ a : X.Cell k l, (w a * φ a) * topBoundaryCell X ℝ a d := by
    conv_lhs => rw [← (topWeightScaleEquiv X w hw k l φ).sum_single]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show Finsupp.single a (topWeightScaleEquiv X w hw k l φ a) =
          topWeightScaleEquiv X w hw k l φ a • Finsupp.single a 1 by simp,
        map_smul, topBoundary_single, one_smul, Finsupp.smul_apply, smul_eq_mul,
        topWeightScaleEquiv_apply]
    · intro a _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, map_zero, Finsupp.zero_apply]
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hwd : w d ≠ 0 := (hw d).ne'
  field_simp [hwd]

/-- `topWeightScaleEquiv` intertwines `(δ^{(1)}_{k,l})^*` with `∂^{(1)}_{k+1,l}`. -/
theorem topWeightScaleEquiv_adjoint_topCoboundary [LinearOrder V₁] {k l : ℤ}
    (ψ : WeightedCrossForm X w hw (k + 1) l) :
    topWeightScaleEquiv X w hw k l
        (ContinuousLinearMap.adjoint (topCoboundary X w hw k l) ψ) =
      topIncBoundary X ℝ k l (topWeightScaleEquiv X w hw (k + 1) l ψ) := by
  classical
  let _ := Fintype.ofFinite (X.Cell (k + 1) l)
  ext a
  rw [topWeightScaleEquiv_apply, adjoint_topCoboundary_apply, Finset.mul_sum]
  have hinc : topIncBoundary X ℝ k l (topWeightScaleEquiv X w hw (k + 1) l ψ) =
      castChain X ℝ (add_sub_cancel_right k 1) rfl
        (topBoundary X ℝ (k + 1) l (topWeightScaleEquiv X w hw (k + 1) l ψ)) := rfl
  rw [hinc]
  have hcast : ∀ z : CrossChain X ℝ (k + 1 - 1) l,
      castChain X ℝ (add_sub_cancel_right k 1) rfl z a =
        z (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single c r =>
      rw [castChain_single, Finsupp.single_apply, Finsupp.single_apply]
      have hiff : CrossBicomplex.Cell.cast (add_sub_cancel_right k 1) rfl c = a ↔
          c = CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a :=
        ((CrossBicomplex.Cell.castEquiv X (add_sub_cancel_right k 1)
          (rfl : l = l)).eq_symm_apply).symm
      simp [hiff]
  rw [hcast]
  have hsum : topBoundary X ℝ (k + 1) l (topWeightScaleEquiv X w hw (k + 1) l ψ)
        (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) =
      ∑ a' : X.Cell (k + 1) l,
        (w a' * ψ a') *
          topBoundaryCell X ℝ a'
            (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) := by
    conv_lhs => rw [← (topWeightScaleEquiv X w hw (k + 1) l ψ).sum_single]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [show Finsupp.single a' (topWeightScaleEquiv X w hw (k + 1) l ψ a') =
          topWeightScaleEquiv X w hw (k + 1) l ψ a' • Finsupp.single a' 1 by simp,
        map_smul, topBoundary_single, one_smul, Finsupp.smul_apply, smul_eq_mul,
        topWeightScaleEquiv_apply]
    · intro a' _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, map_zero, Finsupp.zero_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have hwa : w a ≠ 0 := (hw a).ne'
  field_simp [hwa]

/-- Under `topWeightScaleEquiv`, top cross-cycles correspond to `\ker (δ^{(1)}_{k-1,l})^*`. -/
theorem topWeightScaleEquiv_mem_ker_iff [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    topWeightScaleEquiv X w hw k l φ ∈ LinearMap.ker (topBoundary X ℝ k l) ↔
      φ ∈ LinearMap.ker (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l)).toLinearMap := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← topWeightScaleEquiv_adjoint_topInCoboundary,
    map_eq_zero_iff _ (topWeightScaleEquiv X w hw (k - 1) l).injective]

/-- Under `topWeightScaleEquiv`, top cross-boundaries correspond to
`\mathrm{im}\,(δ^{(1)}_{k,l})^*`. -/
theorem topWeightScaleEquiv_mem_range_iff [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    topWeightScaleEquiv X w hw k l φ ∈ LinearMap.range (topIncBoundary X ℝ k l) ↔
      φ ∈ LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(topWeightScaleEquiv X w hw (k + 1) l).symm z,
      (topWeightScaleEquiv X w hw k l).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe, topWeightScaleEquiv_adjoint_topCoboundary,
      LinearEquiv.apply_symm_apply, hz]
  · rintro ⟨ψ, rfl⟩
    exact ⟨topWeightScaleEquiv X w hw (k + 1) l ψ,
      (topWeightScaleEquiv_adjoint_topCoboundary X w hw ψ).symm⟩

/-- Every adjoint top coboundary lies in `\ker (δ^{(1)}_{k-1,l})^*`. -/
theorem range_adjoint_topCoboundary_le_ker_adjoint_topInCoboundary [LinearOrder V₁] (k l : ℤ) :
    LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap ≤
      LinearMap.ker (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l)).toLinearMap := by
  intro φ hφ
  rw [← topWeightScaleEquiv_mem_ker_iff]
  exact range_topIncBoundary_le_ker_topBoundary X ℝ k l
    ((topWeightScaleEquiv_mem_range_iff X w hw φ).mpr hφ)

/-- Splitting
`\ker (δ^{(1)}_{k-1,l})^* = \mathrm{im}\,(δ^{(1)}_{k,l})^* ⊔ \mathcal{H}^{(1)}_{k,l}`. -/
theorem ker_adjoint_topInCoboundary_eq_sup [LinearOrder V₁] (k l : ℤ) :
    LinearMap.ker (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l)).toLinearMap =
      LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap ⊔
        topHarmonicSpace X w hw k l := by
  have hker : LinearMap.ker (topCoboundary X w hw k l).toLinearMap =
      (LinearMap.range
        (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap)ᗮ := by
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
  rw [topHarmonicSpace_eq_orthogonal_inf_ker, hker, ← ContinuousLinearMap.orthogonal_range,
    inf_comm]
  have hle :
      LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap ≤
        (LinearMap.range (topInCoboundary X w hw k l).toLinearMap)ᗮ := by
    rw [ContinuousLinearMap.orthogonal_range]
    exact range_adjoint_topCoboundary_le_ker_adjoint_topInCoboundary X w hw k l
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle).symm

private theorem isOrtho_range_adjoint_topCoboundary_topHarmonicSpace [LinearOrder V₁] (k l : ℤ) :
    LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap ⟂
      topHarmonicSpace X w hw k l :=
  (isOrtho_topHarmonicSpace_range_adjoint_topCoboundary X w hw k l).symm

/-- Lemma B.1 (`SI_harmonic_cross_forms.tex:30`, `hodge.tex:118`): canonical real linear
isomorphism `\mathcal{H}^{(1)}_{k,l} ≃ₗ[ℝ] H^{(1)}_{k,l}(X; ℝ)` between top harmonic cross-forms
and top cross-homology classes for all `k, l : ℤ`. -/
def topHarmonicHomologyEquiv [LinearOrder V₁] (k l : ℤ) :
    topHarmonicSpace X w hw k l ≃ₗ[ℝ] TopCrossHomology X ℝ k l where
  toFun h := topHomologyMk X ℝ (topWeightScaleEquiv X w hw k l h.1)
    ((topWeightScaleEquiv_mem_ker_iff X w hw h.1).mpr
      ((topHarmonicSpace_eq_inf_ker X w hw k l).le h.2).1)
  map_add' _ _ := by
    rw [← topHomologyMk_add, topHomologyMk_def, topHomologyMk_def]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))
  map_smul' r _ := by
    rw [RingHom.id_apply, ← topHomologyMk_smul, topHomologyMk_def, topHomologyMk_def]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ r _))
  invFun := ((LinearMap.range (topIncBoundary X ℝ k l)).comap
      (LinearMap.ker (topBoundary X ℝ k l)).subtype).liftQ
    (((topHarmonicSpace X w hw k l).starProjection.toLinearMap.comp
      ((topWeightScaleEquiv X w hw k l).symm.toLinearMap.comp
        (LinearMap.ker (topBoundary X ℝ k l)).subtype)).codRestrict
      (topHarmonicSpace X w hw k l) fun _ ↦
        (topHarmonicSpace X w hw k l).starProjection_apply_mem _)
    (by
      intro z hz
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hz
      have hmem : (topWeightScaleEquiv X w hw k l).symm z.1 ∈
          LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap :=
        (topWeightScaleEquiv_mem_range_iff X w hw _).mp
          (by rw [LinearEquiv.apply_symm_apply]; exact hz)
      have hortho : (topWeightScaleEquiv X w hw k l).symm z.1 ∈
          (topHarmonicSpace X w hw k l)ᗮ :=
        Submodule.isOrtho_iff_le.mp
          (isOrtho_range_adjoint_topCoboundary_topHarmonicSpace X w hw k l) hmem
      rw [← Submodule.ker_starProjection] at hortho
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hortho)))
  left_inv h := Subtype.ext (by
    change (topHarmonicSpace X w hw k l).starProjection
        ((topWeightScaleEquiv X w hw k l).symm (topWeightScaleEquiv X w hw k l h.1)) = h.1
    rw [LinearEquiv.symm_apply_apply]
    exact (topHarmonicSpace X w hw k l).starProjection_eq_self_iff.mpr h.2)
  right_inv q := by
    rcases topHomologyMk_surjective X ℝ q with ⟨z, hz, rfl⟩
    refine (topHomologyMk_eq_iff X ℝ
      ((topWeightScaleEquiv_mem_ker_iff X w hw _).mpr
        ((topHarmonicSpace_eq_inf_ker X w hw k l).le
          ((topHarmonicSpace X w hw k l).starProjection_apply_mem _)).1) hz).mpr ?_
    have hx : (topWeightScaleEquiv X w hw k l).symm z ∈
        LinearMap.range (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).toLinearMap ⊔
          topHarmonicSpace X w hw k l := by
      rw [← ker_adjoint_topInCoboundary_eq_sup, ← topWeightScaleEquiv_mem_ker_iff,
        LinearEquiv.apply_symm_apply]
      exact hz
    have hsub := starProjection_sub_mem_of_isOrtho
      (isOrtho_range_adjoint_topCoboundary_topHarmonicSpace X w hw k l) hx
    rw [← topWeightScaleEquiv_mem_range_iff, map_sub, LinearEquiv.apply_symm_apply] at hsub
    exact hsub

/-- Forward evaluation of `topHarmonicHomologyEquiv` sends a harmonic form `h` to the top
homology class of `topWeightScaleEquiv X w hw k l h`. -/
@[simp, grind =]
theorem topHarmonicHomologyEquiv_apply [LinearOrder V₁] {k l : ℤ}
    (h : topHarmonicSpace X w hw k l) :
    topHarmonicHomologyEquiv X w hw k l h =
      topHomologyMk X ℝ (topWeightScaleEquiv X w hw k l h.1)
        ((topWeightScaleEquiv_mem_ker_iff X w hw h.1).mpr
          ((topHarmonicSpace_eq_inf_ker X w hw k l).le h.2).1) :=
  rfl

/-- Inverse evaluation of `topHarmonicHomologyEquiv` projects `(topWeightScaleEquiv).symm z`
orthogonally onto `topHarmonicSpace`. -/
@[simp, grind =]
theorem topHarmonicHomologyEquiv_symm_apply_mk [LinearOrder V₁] {k l : ℤ}
    (z : CrossChain X ℝ k l) (hz : z ∈ LinearMap.ker (topBoundary X ℝ k l)) :
    ((topHarmonicHomologyEquiv X w hw k l).symm (topHomologyMk X ℝ z hz) :
        WeightedCrossForm X w hw k l) =
      (topHarmonicSpace X w hw k l).starProjection
        ((topWeightScaleEquiv X w hw k l).symm z) :=
  rfl

/-- Under `topWeightScaleEquiv`, bottom cross-cycles correspond to `\ker (δ^{(2)}_{k,l-1})^*`. -/
theorem botWeightScaleEquiv_mem_ker_iff [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    topWeightScaleEquiv X w hw k l φ ∈ LinearMap.ker (botBoundary X ℝ k l) ↔
      φ ∈ LinearMap.ker (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l)).toLinearMap := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [← map_eq_zero_iff (swapChainEquiv X ℝ k (l - 1)) (swapChainEquiv X ℝ k (l - 1)).injective,
    swapChainEquiv_botBoundary, swapChainEquiv_topWeightScaleEquiv,
    ← LinearMap.mem_ker, topWeightScaleEquiv_mem_ker_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ← swapFormEquiv_adjoint_botInCoboundary,
    map_eq_zero_iff _ (WeightedCrossForm.swapFormEquiv X w hw k (l - 1)).injective]

/-- Under `topWeightScaleEquiv`, bottom cross-boundaries correspond to
`\mathrm{im}\,(δ^{(2)}_{k,l})^*`. -/
theorem botWeightScaleEquiv_mem_range_iff [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    topWeightScaleEquiv X w hw k l φ ∈ LinearMap.range (botIncBoundary X ℝ k l) ↔
      φ ∈ LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap := by
  have h1 : topWeightScaleEquiv X w hw k l φ ∈ LinearMap.range (botIncBoundary X ℝ k l) ↔
      swapChainEquiv X ℝ k l (topWeightScaleEquiv X w hw k l φ) ∈
        LinearMap.range (topIncBoundary X.swap ℝ l k) := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨swapChainEquiv X ℝ k (l + 1) z, by rw [← swapChainEquiv_botIncBoundary, hz]⟩
    · rintro ⟨u, hu⟩
      refine ⟨(swapChainEquiv X ℝ k (l + 1)).symm u, (swapChainEquiv X ℝ k l).injective ?_⟩
      rw [swapChainEquiv_botIncBoundary, LinearEquiv.apply_symm_apply, hu]
  rw [h1, swapChainEquiv_topWeightScaleEquiv, topWeightScaleEquiv_mem_range_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨(WeightedCrossForm.swapFormEquiv X w hw k (l + 1)).symm ψ,
      (WeightedCrossForm.swapFormEquiv X w hw k l).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe] at hψ
    rw [ContinuousLinearMap.coe_coe, swapFormEquiv_adjoint_botCoboundary,
      LinearIsometryEquiv.apply_symm_apply, hψ]
  · rintro ⟨ψ, hψ⟩
    refine ⟨WeightedCrossForm.swapFormEquiv X w hw k (l + 1) ψ, ?_⟩
    rw [ContinuousLinearMap.coe_coe] at hψ ⊢
    rw [← swapFormEquiv_adjoint_botCoboundary, hψ]

/-- Every adjoint bottom coboundary lies in `\ker (δ^{(2)}_{k,l-1})^*`. -/
theorem range_adjoint_botCoboundary_le_ker_adjoint_botInCoboundary [LinearOrder V₂] (k l : ℤ) :
    LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap ≤
      LinearMap.ker (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l)).toLinearMap := by
  intro φ hφ
  rw [← botWeightScaleEquiv_mem_ker_iff]
  exact range_botIncBoundary_le_ker_botBoundary X ℝ k l
    ((botWeightScaleEquiv_mem_range_iff X w hw φ).mpr hφ)

/-- Splitting
`\ker (δ^{(2)}_{k,l-1})^* = \mathrm{im}\,(δ^{(2)}_{k,l})^* ⊔ \mathcal{H}^{(2)}_{k,l}`. -/
theorem ker_adjoint_botInCoboundary_eq_sup [LinearOrder V₂] (k l : ℤ) :
    LinearMap.ker (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l)).toLinearMap =
      LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap ⊔
        botHarmonicSpace X w hw k l := by
  have hker : LinearMap.ker (botCoboundary X w hw k l).toLinearMap =
      (LinearMap.range
        (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap)ᗮ := by
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
  rw [botHarmonicSpace_eq_orthogonal_inf_ker, hker, ← ContinuousLinearMap.orthogonal_range,
    inf_comm]
  have hle :
      LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap ≤
        (LinearMap.range (botInCoboundary X w hw k l).toLinearMap)ᗮ := by
    rw [ContinuousLinearMap.orthogonal_range]
    exact range_adjoint_botCoboundary_le_ker_adjoint_botInCoboundary X w hw k l
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle).symm

private theorem isOrtho_range_adjoint_botCoboundary_botHarmonicSpace [LinearOrder V₂] (k l : ℤ) :
    LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap ⟂
      botHarmonicSpace X w hw k l :=
  (isOrtho_botHarmonicSpace_range_adjoint_botCoboundary X w hw k l).symm

/-- Lemma B.1 (`SI_harmonic_cross_forms.tex:30`, `hodge.tex:118`): canonical real linear
isomorphism `\mathcal{H}^{(2)}_{k,l} ≃ₗ[ℝ] H^{(2)}_{k,l}(X; ℝ)` between bottom harmonic
cross-forms and bottom cross-homology classes for all `k, l : ℤ`. -/
def botHarmonicHomologyEquiv [LinearOrder V₂] (k l : ℤ) :
    botHarmonicSpace X w hw k l ≃ₗ[ℝ] BotCrossHomology X ℝ k l where
  toFun h := botHomologyMk X ℝ (topWeightScaleEquiv X w hw k l h.1)
    ((botWeightScaleEquiv_mem_ker_iff X w hw h.1).mpr
      ((botHarmonicSpace_eq_inf_ker X w hw k l).le h.2).1)
  map_add' _ _ := by
    rw [← botHomologyMk_add, botHomologyMk_def, botHomologyMk_def]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))
  map_smul' r _ := by
    rw [RingHom.id_apply, ← botHomologyMk_smul, botHomologyMk_def, botHomologyMk_def]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ r _))
  invFun := ((LinearMap.range (botIncBoundary X ℝ k l)).comap
      (LinearMap.ker (botBoundary X ℝ k l)).subtype).liftQ
    (((botHarmonicSpace X w hw k l).starProjection.toLinearMap.comp
      ((topWeightScaleEquiv X w hw k l).symm.toLinearMap.comp
        (LinearMap.ker (botBoundary X ℝ k l)).subtype)).codRestrict
      (botHarmonicSpace X w hw k l) fun _ ↦
        (botHarmonicSpace X w hw k l).starProjection_apply_mem _)
    (by
      intro z hz
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hz
      have hmem : (topWeightScaleEquiv X w hw k l).symm z.1 ∈
          LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap :=
        (botWeightScaleEquiv_mem_range_iff X w hw _).mp
          (by rw [LinearEquiv.apply_symm_apply]; exact hz)
      have hortho : (topWeightScaleEquiv X w hw k l).symm z.1 ∈
          (botHarmonicSpace X w hw k l)ᗮ :=
        Submodule.isOrtho_iff_le.mp
          (isOrtho_range_adjoint_botCoboundary_botHarmonicSpace X w hw k l) hmem
      rw [← Submodule.ker_starProjection] at hortho
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hortho)))
  left_inv h := Subtype.ext (by
    change (botHarmonicSpace X w hw k l).starProjection
        ((topWeightScaleEquiv X w hw k l).symm (topWeightScaleEquiv X w hw k l h.1)) = h.1
    rw [LinearEquiv.symm_apply_apply]
    exact (botHarmonicSpace X w hw k l).starProjection_eq_self_iff.mpr h.2)
  right_inv q := by
    rcases botHomologyMk_surjective X ℝ q with ⟨z, hz, rfl⟩
    refine (botHomologyMk_eq_iff X ℝ
      ((botWeightScaleEquiv_mem_ker_iff X w hw _).mpr
        ((botHarmonicSpace_eq_inf_ker X w hw k l).le
          ((botHarmonicSpace X w hw k l).starProjection_apply_mem _)).1) hz).mpr ?_
    have hx : (topWeightScaleEquiv X w hw k l).symm z ∈
        LinearMap.range (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).toLinearMap ⊔
          botHarmonicSpace X w hw k l := by
      rw [← ker_adjoint_botInCoboundary_eq_sup, ← botWeightScaleEquiv_mem_ker_iff,
        LinearEquiv.apply_symm_apply]
      exact hz
    have hsub := starProjection_sub_mem_of_isOrtho
      (isOrtho_range_adjoint_botCoboundary_botHarmonicSpace X w hw k l) hx
    rw [← botWeightScaleEquiv_mem_range_iff, map_sub, LinearEquiv.apply_symm_apply] at hsub
    exact hsub

/-- Forward evaluation of `botHarmonicHomologyEquiv` sends a harmonic form `h` to the bottom
homology class of `topWeightScaleEquiv X w hw k l h`. -/
@[simp, grind =]
theorem botHarmonicHomologyEquiv_apply [LinearOrder V₂] {k l : ℤ}
    (h : botHarmonicSpace X w hw k l) :
    botHarmonicHomologyEquiv X w hw k l h =
      botHomologyMk X ℝ (topWeightScaleEquiv X w hw k l h.1)
        ((botWeightScaleEquiv_mem_ker_iff X w hw h.1).mpr
          ((botHarmonicSpace_eq_inf_ker X w hw k l).le h.2).1) :=
  rfl

/-- Inverse evaluation of `botHarmonicHomologyEquiv` projects `(topWeightScaleEquiv).symm z`
orthogonally onto `botHarmonicSpace`. -/
@[simp, grind =]
theorem botHarmonicHomologyEquiv_symm_apply_mk [LinearOrder V₂] {k l : ℤ}
    (z : CrossChain X ℝ k l) (hz : z ∈ LinearMap.ker (botBoundary X ℝ k l)) :
    ((botHarmonicHomologyEquiv X w hw k l).symm (botHomologyMk X ℝ z hz) :
        WeightedCrossForm X w hw k l) =
      (botHarmonicSpace X w hw k l).starProjection
        ((topWeightScaleEquiv X w hw k l).symm z) :=
  rfl

/-- Eq. (18) (`SI_harmonic_cross_forms.tex:60`): for every positive weight `w` and all `k, l : ℤ`,
`\dim \ker L^T_{k,l} = \beta^{(1)}_{k,l}(X; ℝ)`. -/
theorem finrank_topHarmonicSpace_eq_bettiTop [LinearOrder V₁] (k l : ℤ) :
    Module.finrank ℝ (topHarmonicSpace X w hw k l) = bettiTop X ℝ k l :=
  (topHarmonicHomologyEquiv X w hw k l).finrank_eq

/-- Eq. (18) (`SI_harmonic_cross_forms.tex:60`): for every positive weight `w` and all `k, l : ℤ`,
`\dim \ker L^B_{k,l} = \beta^{(2)}_{k,l}(X; ℝ)`. -/
theorem finrank_botHarmonicSpace_eq_bettiBot [LinearOrder V₂] (k l : ℤ) :
    Module.finrank ℝ (botHarmonicSpace X w hw k l) = bettiBot X ℝ k l :=
  (botHarmonicHomologyEquiv X w hw k l).finrank_eq

/-- The top `(k, l)`-cross-Laplacian is invertible iff `\beta^{(1)}_{k,l}(X; ℝ) = 0`. -/
theorem isInvertible_topCrossLaplacian_iff [LinearOrder V₁] (k l : ℤ) :
    (topCrossLaplacian X w hw k l).IsInvertible ↔ bettiTop X ℝ k l = 0 := by
  rw [ContinuousLinearMap.isInvertible_iff_bijective, Function.Bijective,
    ← ContinuousLinearMap.coe_coe, ← LinearMap.injective_iff_surjective, and_self,
    ← LinearMap.ker_eq_bot, ← topHarmonicSpace_def, ← Submodule.finrank_eq_zero,
    finrank_topHarmonicSpace_eq_bettiTop]

/-- The bottom `(k, l)`-cross-Laplacian is invertible iff `\beta^{(2)}_{k,l}(X; ℝ) = 0`. -/
theorem isInvertible_botCrossLaplacian_iff [LinearOrder V₂] (k l : ℤ) :
    (botCrossLaplacian X w hw k l).IsInvertible ↔ bettiBot X ℝ k l = 0 := by
  rw [ContinuousLinearMap.isInvertible_iff_bijective, Function.Bijective,
    ← ContinuousLinearMap.coe_coe, ← LinearMap.injective_iff_surjective, and_self,
    ← LinearMap.ker_eq_bot, ← botHarmonicSpace_def, ← Submodule.finrank_eq_zero,
    finrank_botHarmonicSpace_eq_bettiBot]

/-- Whenever `\beta^{(1)}_{k,l}(X; ℝ) > 0`, `L^T_{k,l}` has a nonzero kernel element `φ` with
`⟪L^T_{k,l} φ, φ⟫ = 0`, so `L^T_{k,l}` is only positive semidefinite and not positive definite
(`hodge.tex:77`). -/
theorem exists_ne_zero_inner_topCrossLaplacian_eq_zero_of_bettiTop_pos [LinearOrder V₁]
    {k l : ℤ} (hpos : 0 < bettiTop X ℝ k l) :
    ∃ φ : WeightedCrossForm X w hw k l,
      φ ≠ 0 ∧ ⟪topCrossLaplacian X w hw k l φ, φ⟫_ℝ = 0 := by
  rw [← finrank_topHarmonicSpace_eq_bettiTop X w hw k l, Module.finrank_pos_iff] at hpos
  obtain ⟨⟨φ, hφ⟩, hne⟩ := exists_ne (0 : topHarmonicSpace X w hw k l)
  have hφ0 : φ ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hker : topCrossLaplacian X w hw k l φ = 0 :=
    LinearMap.mem_ker.mp ((topHarmonicSpace_def X w hw k l).le hφ)
  exact ⟨φ, hφ0, by rw [hker, inner_zero_left]⟩

/-- Whenever `\beta^{(2)}_{k,l}(X; ℝ) > 0`, `L^B_{k,l}` has a nonzero kernel element `φ` with
`⟪L^B_{k,l} φ, φ⟫ = 0`, so `L^B_{k,l}` is only positive semidefinite and not positive definite. -/
theorem exists_ne_zero_inner_botCrossLaplacian_eq_zero_of_bettiBot_pos [LinearOrder V₂]
    {k l : ℤ} (hpos : 0 < bettiBot X ℝ k l) :
    ∃ φ : WeightedCrossForm X w hw k l,
      φ ≠ 0 ∧ ⟪botCrossLaplacian X w hw k l φ, φ⟫_ℝ = 0 := by
  rw [← finrank_botHarmonicSpace_eq_bettiBot X w hw k l, Module.finrank_pos_iff] at hpos
  obtain ⟨⟨φ, hφ⟩, hne⟩ := exists_ne (0 : botHarmonicSpace X w hw k l)
  have hφ0 : φ ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hker : botCrossLaplacian X w hw k l φ = 0 :=
    LinearMap.mem_ker.mp ((botHarmonicSpace_def X w hw k l).le hφ)
  exact ⟨φ, hφ0, by rw [hker, inner_zero_left]⟩

end WeightScaleAndHomology

end Papers.arxiv_2305_05860

end

end
