module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2307_07900.Facets

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases

/-!
# Facet Crossing Signs, Up/Down Partitions, and Crossing Contribution

This module formalizes in Lean under standard Lean axioms Section 5.3 of Joseph Doolittle and Alex
McDonough, *Fragmenting any Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`):

1. **Orientation sign `wsgn` and determinant sign `tsgn`**: coordinate-free ray-entry definition of
   `wsgn` for any `f : FacetIndex r k`, independence of the choice of relative-interior point and
   explicit coordinate-sign formula `(s = 0 ↔ 0 < c_j)`, determinant sign `tsgn`, and active-tile
   membership characterizations.
2. **Up and down facet partitions**: finite sets `facetGroupTauUp` ($\mathbf{F}^\uparrow(\mathbf{z},
   \tau)$), `facetGroupTauDown` ($\mathbf{F}^\downarrow(\mathbf{z}, \tau)$), `facetGroupGammaUp`
   ($\overline{\mathbf{F}}^\uparrow(\mathbf{z}, \gamma)$), and `facetGroupGammaDown`
   ($\overline{\mathbf{F}}^\downarrow(\mathbf{z}, \gamma)$), together with their disjoint-union
   identities.
3. **Single-point facet crossing contribution**: when the closed line segment
   $[\mathbf{p}, \mathbf{p} + \varepsilon \mathbf{w}]$ meets the union of all tile facets in a
   single interior point $\mathbf{q}$ that avoids every facet relative boundary
   (`intrinsicFrontier`), the net jump $f(\mathbf{p} + \varepsilon \mathbf{w}) - f(\mathbf{p})$ of
   `signedTileCount` equals $\sum_{F \ni \mathbf{q}} \mathrm{wsgn}(F) \cdot \mathrm{tsgn}(F)$.

## Main declarations

* `Papers.arxiv_2307_07900.wsgn`, `wsgn_eq_one_iff_of_mem_intrinsicInterior`,
  `wsgn_eq_one_iff_coord`, `wsgn_tildeFacet_eq_one_iff_coord`, `wsgn_eq_one_or_neg_one`
* `Papers.arxiv_2307_07900.tsgn`, `tsgn_eq_one_iff`, `tsgn_eq_neg_one_iff_of_det_ne_zero`,
  `wsgn_mul_tsgn_eq_one_or_neg_one`
* `Papers.arxiv_2307_07900.facetGroupTauUp`, `facetGroupTauDown`,
  `disjoint_facetGroupTauUp_facetGroupTauDown`, `facetGroupTauUp_union_facetGroupTauDown`
* `Papers.arxiv_2307_07900.facetGroupGammaUp`, `facetGroupGammaDown`,
  `disjoint_facetGroupGammaUp_facetGroupGammaDown`, `facetGroupGammaUp_union_facetGroupGammaDown`
* `Papers.arxiv_2307_07900.signedTileCount_add_smul_sub_eq_sum_wsgn_mul_tsgn`

## Source correspondence

* Section 5.3 -> `wsgn`, `tsgn`, `signedTileCount_add_smul_sub_eq_sum_wsgn_mul_tsgn`,
  `facetGroupTauUp`, `facetGroupTauDown`, `facetGroupGammaUp`, `facetGroupGammaDown`

## Formalization Notes

* In `\label{def:wsgn}`, the shift subtracting the tile translation for
  $F = \widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, s) =
  \mathcal{F}(\mathbf{z} \mp s\mathbf{e}_j, \sigma, j, s)$ is $\mathbf{p} - M(\mathbf{z} -
  s\mathbf{e}_j)$ when $j \in \sigma$ (as written for $\sigma = \tau \cup \{j\}$) and
  $\mathbf{p} - M(\mathbf{z} + s\mathbf{e}_j)$ when $j \notin \sigma$ (the $\overline{\mathbf{F}}$
  case), i.e. uniformly $\mathbf{p} - M\mathbf{f}_z$ where $\mathbf{f}_z$ is the tile translation
  vector of $F$; similarly, in the paragraph immediately following `\label{def:tsgn}`, the tile
  associated to $\widetilde{\mathcal{F}}(\mathbf{z}, \tau \cup \{j\}, j, s)$ is
  $\mathcal{T}(\mathbf{z} - s\mathbf{e}_j, \tau \cup \{j\})$ rather than
  $\mathcal{T}(\mathbf{z} + s\mathbf{e}_j, \tau \cup \{j\})$.
* In `\label{lem:contrib}`, requiring the segment
  $[\mathbf{p}, \mathbf{p} + \varepsilon \mathbf{w}]$ to meet the union of all facets of tiles in
  $\mathbf{T}(M)$ in a single interior point $\mathbf{q}$ also requires that $\mathbf{q}$ not lie
  on the relative boundary (`intrinsicFrontier`) of any facet: a segment can otherwise graze an
  active tile along a lower-dimensional face of a facet without entering or exiting the tile, or
  cross into a tile through a corner shared only by a single half-open facet. Adding disjointness of
  the segment from `intrinsicFrontier ℝ (facetSet M w f)` makes the crossing jump formula hold
  unconditionally; this hypothesis is already satisfied whenever `\label{lem:contrib}` is invoked in
  `\label{thm:1pointconstant}`.
-/

@[expose] public section

open Function Matrix Set

namespace Papers.arxiv_2307_07900

private theorem mulVec_nonsing_inv' {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec' {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

/-! ### 1. Orientation Sign `wsgn` and Determinant Sign `tsgn` -/

/-- Orientation sign $\mathrm{wsgn}(F) \in \{-1, 1\}$ of a facet $F = \mathcal{F}(\mathbf{z},
\sigma, j, s)$: equals `1` when there exists a point $\mathbf{p}$ in the relative interior of $F$
such that $\mathbf{p} - M\mathbf{z} + \varepsilon \mathbf{w} \in \Pi(S_\sigma(M))$ for all
sufficiently small $\varepsilon > 0$, and `-1` otherwise. -/
noncomputable def wsgn {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) : ℤ :=
  @ite _
    (∃ p ∈ intrinsicInterior ℝ (facetSet M w f),
      ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε < δ →
        (p - M *ᵥ intVec f.z) + ε • w ∈ halfOpenParallelepiped (fragmentMatrix M f.σ) w)
    (Classical.propDecidable _) 1 (-1)

theorem wsgn_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) :
    wsgn M w f =
      @ite _
        (∃ p ∈ intrinsicInterior ℝ (facetSet M w f),
          ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε < δ →
            (p - M *ᵥ intVec f.z) + ε • w ∈ halfOpenParallelepiped (fragmentMatrix M f.σ) w)
        (Classical.propDecidable _) 1 (-1) := rfl

theorem wsgn_eq_one_or_neg_one {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) :
    wsgn M w f = 1 ∨ wsgn M w f = -1 := by
  rw [wsgn_def]; split_ifs <;> simp

private theorem coord_ray_mem_halfOpenCoordBox_iff {d : ℕ} {c x : Fin d → ℝ}
    (hc : ∀ i, c i ≠ 0) {j : Fin d} {s : Fin 2}
    (hxj : x j = (s.val : ℝ)) (hxi : ∀ i ≠ j, 0 < x i ∧ x i < 1) :
    (∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε < δ → x + ε • c ∈ halfOpenCoordBox c) ↔
      (s = 0 ∧ 0 < c j) ∨ (s = 1 ∧ c j < 0) := by
  constructor
  · rintro ⟨δ, hδ, hmem⟩
    obtain ⟨ε, hε0, hεδ⟩ := exists_between hδ
    have hj_box := (mem_halfOpenCoordBox_iff c (x + ε • c)).mp (hmem ε hε0 hεδ) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxj] at hj_box
    fin_cases s
    · left; refine ⟨rfl, ?_⟩
      rcases lt_or_gt_of_ne (hc j) with hneg | hpos
      · have h := (hj_box.1 hneg).1
        have : ε * c j < 0 := mul_neg_of_pos_of_neg hε0 hneg
        norm_num at h; linarith
      · exact hpos
    · right; refine ⟨rfl, ?_⟩
      rcases lt_or_gt_of_ne (hc j) with hneg | hpos
      · exact hneg
      · have h := (hj_box.2 hpos).2
        have : 0 < ε * c j := mul_pos hε0 hpos
        norm_num at h; linarith
  · intro hcond
    let bound : Fin d → ℝ := fun i ↦
      if i = j then 1 / |c j|
      else min (x i) (1 - x i) / |c i|
    have hb_pos : ∀ i, 0 < bound i := fun i ↦ by
      dsimp only [bound]
      by_cases hij : i = j
      · rw [ite_eq_left hij]; exact div_pos one_pos (abs_pos.mpr (hc j))
      · rw [ite_eq_right hij]
        have h1 : 0 < min (x i) (1 - x i) :=
          lt_min (hxi i hij).1 (sub_pos.mpr (hxi i hij).2)
        exact div_pos h1 (abs_pos.mpr (hc i))
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ > (0 : ℝ), ∀ i, δ ≤ bound i := by
      by_cases hd : Nonempty (Fin d)
      · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ bound
          ⟨Classical.arbitrary (Fin d), Finset.mem_univ _⟩
        exact ⟨bound i₀, hb_pos i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      · exact ⟨1, one_pos, fun i ↦ False.elim (hd ⟨i⟩)⟩
    refine ⟨δ, hδ_pos, fun ε hε0 hεδ ↦ ?_⟩
    rw [mem_halfOpenCoordBox_iff]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hε_bound : ε * |c i| < 1 := by
        have hlt : ε < 1 / |c i| := by
          have := lt_of_lt_of_le hεδ (hδ_le i)
          simpa [bound] using this
        exact (lt_div_iff₀ (abs_pos.mpr (hc i))).mp hlt
      rcases hcond with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
      · rw [hxj]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]
        have hprod_pos : 0 < ε * c i := mul_pos hε0 hpos
        have hprod_lt : ε * c i < 1 := by rwa [abs_of_pos hpos] at hε_bound
        exact ⟨fun hlt ↦ absurd hpos (not_lt_of_gt hlt), fun _ ↦ ⟨le_of_lt hprod_pos, hprod_lt⟩⟩
      · rw [hxj]; simp only [Fin.val_one, Nat.cast_one]
        have hprod_neg : ε * c i < 0 := mul_neg_of_pos_of_neg hε0 hneg
        have hprod_gt : -1 < ε * c i := by
          rw [abs_of_neg hneg, mul_neg] at hε_bound; linarith
        exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun hgt ↦ absurd hneg (not_lt_of_gt hgt)⟩
    · have hlt : ε < min (x i) (1 - x i) / |c i| := by
        have := lt_of_lt_of_le hεδ (hδ_le i)
        simpa [bound, hij] using this
      have hε_abs : |ε * c i| < min (x i) (1 - x i) := by
        rw [abs_mul, abs_of_pos hε0]
        exact (lt_div_iff₀ (abs_pos.mpr (hc i))).mp hlt
      have h1 := lt_of_le_of_lt (neg_le_abs _) (lt_of_lt_of_le hε_abs (min_le_left _ _))
      have h2 := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hε_abs (min_le_right _ _))
      exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Explicit coordinate characterization of `wsgn M w f = 1` for a nondegenerate facet: `wsgn = 1`
holds if and only if either `f.s = 0` and `(S_σ(M)⁻¹ w)_{f.j} > 0`, or `f.s = 1` and
`(S_σ(M)⁻¹ w)_{f.j} < 0`. -/
theorem wsgn_eq_one_iff_coord {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    wsgn M w f = 1 ↔
      (f.s = 0 ∧ 0 < ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j) ∨
        (f.s = 1 ∧ ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j < 0) := by
  classical
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M f.σ) hσ w).mp
    (hw.fragmentMatrix f.σ)
  rw [wsgn_def]
  constructor
  · intro h_ite
    have hex : ∃ p ∈ intrinsicInterior ℝ (facetSet M w f),
        ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε < δ →
          (p - M *ᵥ intVec f.z) + ε • w ∈ halfOpenParallelepiped (fragmentMatrix M f.σ) w := by
      by_contra hne; rw [ite_eq_right hne] at h_ite; norm_num at h_ite
    obtain ⟨p, hp, δ, hδ, hray⟩ := hex
    rw [intrinsicInterior_facetSet hw hσ] at hp
    obtain ⟨x, ⟨hxj, hxi⟩, rfl⟩ := hp
    refine (coord_ray_mem_halfOpenCoordBox_iff hc hxj hxi).mp ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
    have hmem := hray ε hε0 hεδ
    rw [halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix f.σ) hσ] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    change fragmentMatrix M f.σ *ᵥ y = _ at hy_eq
    have h_rhs : fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z - M *ᵥ intVec f.z + ε • w =
        fragmentMatrix M f.σ *ᵥ (x + ε • ((fragmentMatrix M f.σ)⁻¹ *ᵥ w)) := by
      rw [add_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_nonsing_inv' (fragmentMatrix M f.σ) w hσ]
    rw [h_rhs] at hy_eq
    have hyx : y = x + ε • ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) := by
      rw [← nonsing_inv_mulVec' (fragmentMatrix M f.σ) y hσ, hy_eq,
        nonsing_inv_mulVec' (fragmentMatrix M f.σ) _ hσ]
    rwa [← hyx]
  · intro hcond
    have hex : ∃ p ∈ intrinsicInterior ℝ (facetSet M w f),
        ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε < δ →
          (p - M *ᵥ intVec f.z) + ε • w ∈ halfOpenParallelepiped (fragmentMatrix M f.σ) w := by
      obtain ⟨p, hp⟩ := nonempty_intrinsicInterior_facetSet hw (f := f) hσ
      refine ⟨p, hp, ?_⟩
      rw [intrinsicInterior_facetSet hw hσ] at hp
      obtain ⟨x, ⟨hxj, hxi⟩, rfl⟩ := hp
      obtain ⟨δ, hδ, hbox⟩ := (coord_ray_mem_halfOpenCoordBox_iff hc hxj hxi).mpr hcond
      refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
      rw [halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix f.σ) hσ]
      refine ⟨x + ε • ((fragmentMatrix M f.σ)⁻¹ *ᵥ w), hbox ε hε0 hεδ, ?_⟩
      dsimp only
      rw [add_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_nonsing_inv' (fragmentMatrix M f.σ) w hσ]
    exact ite_eq_left hex

/-- Independence of `wsgn` from the choice of point `p ∈ intrinsicInterior ℝ (facetSet M w f)`. -/
theorem wsgn_eq_one_iff_of_mem_intrinsicInterior {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det)
    {p : Fin (r + k) → ℝ} (hp : p ∈ intrinsicInterior ℝ (facetSet M w f)) :
    wsgn M w f = 1 ↔
      ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε < δ →
        (p - M *ᵥ intVec f.z) + ε • w ∈ halfOpenParallelepiped (fragmentMatrix M f.σ) w := by
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M f.σ) hσ w).mp
    (hw.fragmentMatrix f.σ)
  rw [wsgn_eq_one_iff_coord hw hσ]
  rw [intrinsicInterior_facetSet hw hσ] at hp
  obtain ⟨x, ⟨hxj, hxi⟩, rfl⟩ := hp
  rw [← coord_ray_mem_halfOpenCoordBox_iff hc hxj hxi]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun ε ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix f.σ) hσ]
  constructor
  · intro hbox
    refine ⟨x + ε • ((fragmentMatrix M f.σ)⁻¹ *ᵥ w), hbox, ?_⟩
    dsimp only
    rw [add_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_smul,
      mulVec_nonsing_inv' (fragmentMatrix M f.σ) w hσ]
  · rintro ⟨y, hy, hy_eq⟩
    change fragmentMatrix M f.σ *ᵥ y = _ at hy_eq
    have h_rhs : fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z - M *ᵥ intVec f.z + ε • w =
        fragmentMatrix M f.σ *ᵥ (x + ε • ((fragmentMatrix M f.σ)⁻¹ *ᵥ w)) := by
      rw [add_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_nonsing_inv' (fragmentMatrix M f.σ) w hσ]
    rw [h_rhs] at hy_eq
    have hyx : y = x + ε • ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) := by
      rw [← nonsing_inv_mulVec' (fragmentMatrix M f.σ) y hσ, hy_eq,
        nonsing_inv_mulVec' (fragmentMatrix M f.σ) _ hσ]
    rwa [← hyx]

/-- Specialization of `wsgn_eq_one_iff_coord` to `tildeFacet z σ j s`: `wsgn` depends only on `σ`,
`j`, and `s` (independent of `z`). -/
theorem wsgn_tildeFacet_eq_one_iff_coord {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (j : Fin (r + k)) (s : Fin 2)
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    wsgn M w (tildeFacet z σ j s) = 1 ↔
      (s = 0 ∧ 0 < ((fragmentMatrix M σ)⁻¹ *ᵥ w) j) ∨
        (s = 1 ∧ ((fragmentMatrix M σ)⁻¹ *ᵥ w) j < 0) :=
  wsgn_eq_one_iff_coord hw (f := tildeFacet z σ j s) hσ

/-- Opposite facets `(z, σ, j, 0)` and `(z, σ, j, 1)` (as well as their `tildeFacet` counterparts)
have opposite orientation signs. -/
theorem wsgn_tildeFacet_one_eq_neg {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (j : Fin (r + k))
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    wsgn M w (tildeFacet z σ j 1) = -wsgn M w (tildeFacet z σ j 0) := by
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M σ) hσ w).mp
    (hw.fragmentMatrix σ) j
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 : wsgn M w (tildeFacet z σ j 1) = 1 :=
      (wsgn_tildeFacet_eq_one_iff_coord hw z j 1 hσ).mpr (Or.inr ⟨rfl, hneg⟩)
    have h0_ne : wsgn M w (tildeFacet z σ j 0) ≠ 1 := by
      intro heq
      rcases (wsgn_tildeFacet_eq_one_iff_coord hw z j 0 hσ).mp heq with ⟨_, hp⟩ | ⟨hs, _⟩
      · exact not_lt_of_gt hneg hp
      · exact Fin.zero_ne_one hs
    have h0 : wsgn M w (tildeFacet z σ j 0) = -1 :=
      (wsgn_eq_one_or_neg_one M w _).resolve_left h0_ne
    rw [h1, h0]; norm_num
  · have h0 : wsgn M w (tildeFacet z σ j 0) = 1 :=
      (wsgn_tildeFacet_eq_one_iff_coord hw z j 0 hσ).mpr (Or.inl ⟨rfl, hpos⟩)
    have h1_ne : wsgn M w (tildeFacet z σ j 1) ≠ 1 := by
      intro heq
      rcases (wsgn_tildeFacet_eq_one_iff_coord hw z j 1 hσ).mp heq with ⟨hs, _⟩ | ⟨_, hn⟩
      · exact Fin.zero_ne_one hs.symm
      · exact not_lt_of_gt hpos hn
    have h1 : wsgn M w (tildeFacet z σ j 1) = -1 :=
      (wsgn_eq_one_or_neg_one M w _).resolve_left h1_ne
    rw [h1, h0]

/-- Determinant sign $\mathrm{tsgn}(F) \in \{-1, 1\}$ of a facet $F = \mathcal{F}(\mathbf{z},
\sigma, j, s)$: equals `1` if $\det(S_\sigma(M)) > 0$ and `-1` otherwise. -/
noncomputable def tsgn {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (f : FacetIndex r k) : ℤ :=
  @ite _ (0 < (fragmentMatrix M f.σ).det) (Classical.propDecidable _) 1 (-1)

theorem tsgn_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (f : FacetIndex r k) :
    tsgn M f =
      @ite _ (0 < (fragmentMatrix M f.σ).det) (Classical.propDecidable _) 1 (-1) := rfl

theorem tsgn_eq_one_or_neg_one {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (f : FacetIndex r k) :
    tsgn M f = 1 ∨ tsgn M f = -1 := by
  rw [tsgn_def]; split_ifs <;> simp

@[simp] theorem tsgn_eq_one_iff {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (f : FacetIndex r k) :
    tsgn M f = 1 ↔ 0 < (fragmentMatrix M f.σ).det := by
  rw [tsgn_def]; split_ifs with h <;> simp [h]

theorem tsgn_eq_neg_one_iff_of_det_ne_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {f : FacetIndex r k}
    (hdet : (fragmentMatrix M f.σ).det ≠ 0) :
    tsgn M f = -1 ↔ (fragmentMatrix M f.σ).det < 0 := by
  rw [tsgn_def]; split_ifs with h
  · simp [not_lt_of_gt h]
  · simp [lt_of_le_of_ne (not_lt.mp h) hdet]

theorem wsgn_mul_tsgn_eq_one_or_neg_one {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) :
    wsgn M w f * tsgn M f = 1 ∨ wsgn M w f * tsgn M f = -1 := by
  rcases wsgn_eq_one_or_neg_one M w f with hw | hw <;>
    rcases tsgn_eq_one_or_neg_one M f with ht | ht <;> simp [hw, ht]

theorem wsgn_mul_tsgn_ne_zero {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) :
    wsgn M w f * tsgn M f ≠ 0 := by
  rcases wsgn_mul_tsgn_eq_one_or_neg_one M w f with h | h <;> omega

/-! ### 2. Up and Down Facet Group Partitions -/

/-- Upward-contributing subset $\mathbf{F}^\uparrow(\mathbf{z}, \tau)$ of
$\mathbf{F}(\mathbf{z}, \tau)$, consisting of facets with $\mathrm{wsgn}(F)\mathrm{tsgn}(F) > 0$. -/
noncomputable def facetGroupTauUp {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    Finset (FacetIndex r k) := by
  classical
  exact (facetGroupTau hr z τ).filter fun f ↦ 0 < wsgn M w f * tsgn M f

/-- Downward-contributing subset $\mathbf{F}^\downarrow(\mathbf{z}, \tau)$ of
$\mathbf{F}(\mathbf{z}, \tau)$, consisting of facets with $\mathrm{wsgn}(F)\mathrm{tsgn}(F) < 0$. -/
noncomputable def facetGroupTauDown {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    Finset (FacetIndex r k) := by
  classical
  exact (facetGroupTau hr z τ).filter fun f ↦ wsgn M w f * tsgn M f < 0

@[simp] theorem mem_facetGroupTauUp_iff {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (f : FacetIndex r k) :
    f ∈ facetGroupTauUp hr M w z τ ↔
      f ∈ facetGroupTau hr z τ ∧ 0 < wsgn M w f * tsgn M f := by
  classical simp [facetGroupTauUp]

@[simp] theorem mem_facetGroupTauDown_iff {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (f : FacetIndex r k) :
    f ∈ facetGroupTauDown hr M w z τ ↔
      f ∈ facetGroupTau hr z τ ∧ wsgn M w f * tsgn M f < 0 := by
  classical simp [facetGroupTauDown]

theorem disjoint_facetGroupTauUp_facetGroupTauDown {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    Disjoint (facetGroupTauUp hr M w z τ) (facetGroupTauDown hr M w z τ) := by
  rw [Finset.disjoint_left]
  intro f hup hdown
  have h1 := (mem_facetGroupTauUp_iff hr M w z τ f).mp hup |>.2
  have h2 := (mem_facetGroupTauDown_iff hr M w z τ f).mp hdown |>.2
  omega

theorem facetGroupTauUp_union_facetGroupTauDown {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    facetGroupTauUp hr M w z τ ∪ facetGroupTauDown hr M w z τ = facetGroupTau hr z τ := by
  ext f
  simp only [Finset.mem_union, mem_facetGroupTauUp_iff, mem_facetGroupTauDown_iff]
  have hnz := wsgn_mul_tsgn_ne_zero M w f
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hf ↦ (lt_or_gt_of_ne hnz).elim (fun hn ↦ Or.inr ⟨hf, hn⟩) (fun hp ↦ Or.inl ⟨hf, hp⟩)⟩

/-- Upward-contributing subset $\overline{\mathbf{F}}^\uparrow(\mathbf{z}, \gamma)$ of
$\overline{\mathbf{F}}(\mathbf{z}, \gamma)$. -/
noncomputable def facetGroupGammaUp {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    Finset (FacetIndex r k) := by
  classical
  exact (facetGroupGamma z γ).filter fun f ↦ 0 < wsgn M w f * tsgn M f

/-- Downward-contributing subset $\overline{\mathbf{F}}^\downarrow(\mathbf{z}, \gamma)$ of
$\overline{\mathbf{F}}(\mathbf{z}, \gamma)$. -/
noncomputable def facetGroupGammaDown {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    Finset (FacetIndex r k) := by
  classical
  exact (facetGroupGamma z γ).filter fun f ↦ wsgn M w f * tsgn M f < 0

@[simp] theorem mem_facetGroupGammaUp_iff {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (f : FacetIndex r k) :
    f ∈ facetGroupGammaUp M w z γ ↔
      f ∈ facetGroupGamma z γ ∧ 0 < wsgn M w f * tsgn M f := by
  classical simp [facetGroupGammaUp]

@[simp] theorem mem_facetGroupGammaDown_iff {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (f : FacetIndex r k) :
    f ∈ facetGroupGammaDown M w z γ ↔
      f ∈ facetGroupGamma z γ ∧ wsgn M w f * tsgn M f < 0 := by
  classical simp [facetGroupGammaDown]

theorem disjoint_facetGroupGammaUp_facetGroupGammaDown {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    Disjoint (facetGroupGammaUp M w z γ) (facetGroupGammaDown M w z γ) := by
  rw [Finset.disjoint_left]
  intro f hup hdown
  have h1 := (mem_facetGroupGammaUp_iff M w z γ f).mp hup |>.2
  have h2 := (mem_facetGroupGammaDown_iff M w z γ f).mp hdown |>.2
  omega

theorem facetGroupGammaUp_union_facetGroupGammaDown {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    facetGroupGammaUp M w z γ ∪ facetGroupGammaDown M w z γ = facetGroupGamma z γ := by
  ext f
  simp only [Finset.mem_union, mem_facetGroupGammaUp_iff, mem_facetGroupGammaDown_iff]
  have hnz := wsgn_mul_tsgn_ne_zero M w f
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hf ↦ (lt_or_gt_of_ne hnz).elim (fun hn ↦ Or.inr ⟨hf, hn⟩) (fun hp ↦ Or.inl ⟨hf, hp⟩)⟩

/-! ### 3. Single-Point Facet Crossing Contribution -/

private theorem mem_segment_add_smul_iff {d : ℕ} (p w : Fin d → ℝ) {ε : ℝ}
    (x : Fin d → ℝ) :
    x ∈ segment ℝ p (p + ε • w) ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = p + (t * ε) • w := by
  rw [segment_eq_image]; constructor
  · rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
    ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
    ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem mem_openSegment_add_smul_iff {d : ℕ} (p w : Fin d → ℝ) {ε : ℝ}
    (x : Fin d → ℝ) :
    x ∈ openSegment ℝ p (p + ε • w) ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = p + (t * ε) • w := by
  rw [openSegment_eq_image]; constructor
  · rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
    ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
    ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem closure_facetSet_subset_union_facetSet_intrinsicFrontier {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    {f : FacetIndex r k} :
    closure (facetSet M w f) ⊆ facetSet M w f ∪ intrinsicFrontier ℝ (facetSet M w f) := by
  intro p hp
  by_cases hmem : p ∈ facetSet M w f
  · exact Or.inl hmem
  · right
    rw [← closure_sdiff_intrinsicInterior (s := facetSet M w f) (𝕜 := ℝ)]
    exact ⟨hp, fun hint ↦ hmem (intrinsicInterior_subset hint)⟩

private theorem exists_mem_frontier_on_segment {d : ℕ} {T : Set (Fin d → ℝ)}
    {p₁ p₂ : Fin d → ℝ}
    (h1 : p₁ ∈ T) (h2 : p₂ ∉ T) :
    ∃ u ∈ segment ℝ p₁ p₂, u ∈ frontier T := by
  let γ : ℝ → Fin d → ℝ := fun t ↦ (1 - t) • p₁ + t • p₂
  have hcont : Continuous γ := by fun_prop
  have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
  let U₁ : Set ℝ := γ ⁻¹' interior T
  let U₂ : Set ℝ := γ ⁻¹' (closure T)ᶜ
  have hU₁ : IsOpen U₁ := isOpen_interior.preimage hcont
  have hU₂ : IsOpen U₂ := isClosed_closure.isOpen_compl.preimage hcont
  by_contra hnone
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    by_cases ht_int : γ t ∈ interior T
    · exact Or.inl ht_int
    · right; intro ht_cl
      apply hnone
      refine ⟨γ t, ?_, ht_cl, ht_int⟩
      rw [segment_eq_image]; exact ⟨t, ht, rfl⟩
  by_cases h0_in : (0 : ℝ) ∈ U₁
  · have h1_in : (1 : ℝ) ∈ U₂ := by
      rcases hsub ⟨zero_le_one, le_rfl⟩ with h1_int | h1_compl
      · exfalso; apply h2; have := interior_subset h1_int
        simpa [γ] using this
      · exact h1_compl
    have hinter := hconn U₁ U₂ hU₁ hU₂ hsub
      ⟨0, ⟨le_rfl, zero_le_one⟩, h0_in⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, h1_in⟩
    obtain ⟨t, -, ht₁, ht₂⟩ := hinter
    exact ht₂ (subset_closure (interior_subset ht₁))
  · have h0_out : (0 : ℝ) ∈ U₂ := (hsub ⟨le_rfl, zero_le_one⟩).resolve_left h0_in
    exact h0_out (subset_closure (by simpa [γ] using h1))

private theorem tile_supportInd_jump_eq_sum_wsgn {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    {p q : Fin (r + k) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hq_open : q ∈ openSegment ℝ p (p + ε • w))
    (hinter_sub : ∀ j s, segment ℝ p (p + ε • w) ∩ facetSet M w ⟨z, σ, j, s⟩ ⊆ {q})
    (hfront_disj : ∀ j s,
      Disjoint (segment ℝ p (p + ε • w)) (intrinsicFrontier ℝ (facetSet M w ⟨z, σ, j, s⟩)))
    (S_hit : Finset (Fin (r + k) × Fin 2))
    (hS_hit : ∀ js, js ∈ S_hit ↔ q ∈ facetSet M w ⟨z, σ, js.1, js.2⟩) :
    supportInd (tile M w z σ) (p + ε • w) - supportInd (tile M w z σ) p =
      ∑ js ∈ S_hit, wsgn M w ⟨z, σ, js.1, js.2⟩ := by
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M σ) hσ w).mp
    (hw.fragmentMatrix σ)
  obtain ⟨t₀, ht₀, hq_eq⟩ := (mem_openSegment_add_smul_iff p w q).mp hq_open
  have hseg_frontier_sub : segment ℝ p (p + ε • w) ∩ frontier (tile M w z σ) ⊆ {q} := by
    rintro u ⟨hu_seg, hu_fr⟩
    rw [frontier_tile hw z hσ] at hu_fr
    simp only [Set.mem_iUnion] at hu_fr
    obtain ⟨j, s, hu_cl⟩ := hu_fr
    rcases closure_facetSet_subset_union_facetSet_intrinsicFrontier hu_cl with hu_f | hu_if
    · exact hinter_sub j s ⟨hu_seg, hu_f⟩
    · exact False.elim (Set.disjoint_left.mp (hfront_disj j s) hu_seg hu_if)
  have hseg_param : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      q + ((t - t₀) * ε) • w ∈ segment ℝ p (p + ε • w) := fun t ht ↦ by
    rw [mem_segment_add_smul_iff]
    refine ⟨t, ht, ?_⟩
    rw [hq_eq]; ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  by_cases hhit : ∃ js : Fin (r + k) × Fin 2, q ∈ facetSet M w ⟨z, σ, js.1, js.2⟩
  · obtain ⟨⟨j₀, s₀⟩, hjs₀⟩ := hhit
    have hq_int : q ∈ intrinsicInterior ℝ (facetSet M w ⟨z, σ, j₀, s₀⟩) := by
      rw [mem_intrinsicInterior_facetSet_iff_notMem_intrinsicFrontier hjs₀]
      exact Set.disjoint_left.mp (hfront_disj j₀ s₀) (openSegment_subset_segment ℝ _ _ hq_open)
    have hfilter_eq : S_hit = {(j₀, s₀)} := by
      ext ⟨j₁, s₁⟩
      rw [hS_hit, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hjs₁
        rw [intrinsicInterior_facetSet hw hσ] at hq_int
        obtain ⟨x₀, ⟨hx₀j, hx₀i⟩, hqx₀⟩ := hq_int
        rw [facetSet_of_isUnit_det w hσ] at hjs₁
        obtain ⟨x₁, hx₁, hqx₁⟩ := hjs₁
        have hx_eq : x₁ = x₀ := by
          have hmul : fragmentMatrix M σ *ᵥ x₁ = fragmentMatrix M σ *ᵥ x₀ :=
            add_right_cancel (hqx₁.trans hqx₀.symm)
          rw [← nonsing_inv_mulVec' (fragmentMatrix M σ) x₁ hσ, hmul,
            nonsing_inv_mulVec' (fragmentMatrix M σ) x₀ hσ]
        subst hx_eq
        by_cases hj : j₁ = j₀
        · subst hj
          have hs_val : (s₁.val : ℝ) = (s₀.val : ℝ) := hx₁.1.symm.trans hx₀j
          exact ⟨rfl, Fin.ext (by exact_mod_cast hs_val)⟩
        · exfalso
          have hbounds := hx₀i j₁ hj
          rw [hx₁.1] at hbounds
          fin_cases s₁ <;> norm_num at hbounds
      · rintro ⟨rfl, rfl⟩; exact hjs₀
    rw [hfilter_eq, Finset.sum_singleton]
    rw [intrinsicInterior_facetSet hw hσ] at hq_int
    obtain ⟨x₀, ⟨hx₀j, hx₀i⟩, hqx₀⟩ := hq_int
    change fragmentMatrix M σ *ᵥ x₀ + M *ᵥ intVec z = q at hqx₀
    let c := (fragmentMatrix M σ)⁻¹ *ᵥ w
    have hpt_mem_tile : ∀ δ : ℝ,
        q + δ • w ∈ tile M w z σ ↔ x₀ + δ • c ∈ halfOpenCoordBox c := fun δ ↦ by
      rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hσ,
        Set.mem_image]
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
        change fragmentMatrix M σ *ᵥ y + M *ᵥ intVec z = q + δ • w at heq
        have hlhs : q + δ • w = fragmentMatrix M σ *ᵥ (x₀ + δ • c) + M *ᵥ intVec z := by
          rw [← hqx₀, Matrix.mulVec_add, Matrix.mulVec_smul,
            mulVec_nonsing_inv' (fragmentMatrix M σ) w hσ]
          abel
        rw [hlhs] at heq
        have hyx : y = x₀ + δ • c := by
          have hmul := add_right_cancel heq
          rw [← nonsing_inv_mulVec' (fragmentMatrix M σ) y hσ, hmul,
            nonsing_inv_mulVec' (fragmentMatrix M σ) _ hσ]
        rwa [← hyx]
      · intro hy
        refine ⟨fragmentMatrix M σ *ᵥ (x₀ + δ • c), ⟨x₀ + δ • c, hy, rfl⟩, ?_⟩
        rw [← hqx₀, Matrix.mulVec_add, Matrix.mulVec_smul,
          mulVec_nonsing_inv' (fragmentMatrix M σ) w hσ]
        abel
    let bnd : Fin (r + k) → ℝ := fun i ↦
      if i = j₀ then 1 / (2 * |c j₀|)
      else min (x₀ i) (1 - x₀ i) / (2 * |c i|)
    have hbnd_pos : ∀ i, 0 < bnd i := fun i ↦ by
      dsimp only [bnd]
      by_cases hij : i = j₀
      · rw [ite_eq_left hij]; exact div_pos one_pos (mul_pos two_pos (abs_pos.mpr (hc j₀)))
      · rw [ite_eq_right hij]
        exact div_pos (lt_min (hx₀i i hij).1 (sub_pos.mpr (hx₀i i hij).2))
          (mul_pos two_pos (abs_pos.mpr (hc i)))
    obtain ⟨r_b, hr_b_pos, hr_b_le⟩ : ∃ r_b > (0 : ℝ), ∀ i, r_b ≤ bnd i := by
      obtain ⟨i_m, -, hi_m⟩ := Finset.exists_min_image Finset.univ bnd
        ⟨j₀, Finset.mem_univ j₀⟩
      exact ⟨bnd i_m, hbnd_pos i_m, fun i ↦ hi_m i (Finset.mem_univ i)⟩
    let δ₀ : ℝ := min r_b (min (t₀ * ε / 2) ((1 - t₀) * ε / 2))
    have ht₀_pos : 0 < t₀ := ht₀.1
    have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    have hδ₀_pos : 0 < δ₀ := lt_min hr_b_pos
      (lt_min (div_pos (mul_pos ht₀_pos hε) two_pos) (div_pos (mul_pos h1t₀_pos hε) two_pos))
    have hδ₀_le_b : ∀ i, δ₀ ≤ bnd i := fun i ↦ le_trans (min_le_left _ _) (hr_b_le i)
    have hδ₀_lt_left : δ₀ < t₀ * ε :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        (half_lt_self (mul_pos ht₀_pos hε))
    have hδ₀_lt_right : δ₀ < (1 - t₀) * ε :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
        (half_lt_self (mul_pos h1t₀_pos hε))
    have hsmall_coord : ∀ (η : ℝ), |η| ≤ δ₀ → ∀ i ≠ j₀,
        0 < x₀ i + η * c i ∧ x₀ i + η * c i < 1 := fun η hη i hij ↦ by
      have hle : |η| ≤ min (x₀ i) (1 - x₀ i) / (2 * |c i|) := by
        have := le_trans hη (hδ₀_le_b i)
        simpa [bnd, hij] using this
      have hprod : |η * c i| < min (x₀ i) (1 - x₀ i) := by
        rw [abs_mul]
        have h2 : |η| * (2 * |c i|) ≤ min (x₀ i) (1 - x₀ i) :=
          (le_div_iff₀ (mul_pos two_pos (abs_pos.mpr (hc i)))).mp hle
        have hpos_min : 0 < min (x₀ i) (1 - x₀ i) :=
          lt_min (hx₀i i hij).1 (sub_pos.mpr (hx₀i i hij).2)
        nlinarith [abs_pos.mpr (hc i), abs_nonneg η]
      have h1 := lt_of_le_of_lt (neg_le_abs _) (lt_of_lt_of_le hprod (min_le_left _ _))
      have h2 := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hprod (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have hsmall_j₀ : ∀ (η : ℝ), |η| ≤ δ₀ → |η * c j₀| ≤ 1 / 2 := fun η hη ↦ by
      have hle : |η| ≤ 1 / (2 * |c j₀|) := by
        have := le_trans hη (hδ₀_le_b j₀); simpa [bnd] using this
      rw [abs_mul]
      have h2 := (le_div_iff₀ (mul_pos two_pos (abs_pos.mpr (hc j₀)))).mp hle
      nlinarith
    have hright_iff : p + ε • w ∈ tile M w z σ ↔ q + δ₀ • w ∈ tile M w z σ := by
      have hsub_seg : segment ℝ (q + δ₀ • w) (p + ε • w) ⊆
          segment ℝ p (p + ε • w) \ {q} := by
        intro u hu
        rw [segment_eq_image] at hu
        obtain ⟨α, hα, rfl⟩ := hu
        let t_α := (1 - α) * (t₀ + δ₀ / ε) + α * 1
        have ht_gt : t₀ < t_α := by
          have hd : 0 < δ₀ / ε := div_pos hδ₀_pos hε
          have hlt1 : t₀ + δ₀ / ε < 1 := by
            have := (div_lt_iff₀ hε).mpr hδ₀_lt_right
            linarith
          nlinarith [hα.1, hα.2]
        have ht_le1 : t_α ≤ 1 := by
          have hlt1 : t₀ + δ₀ / ε < 1 := by
            have := (div_lt_iff₀ hε).mpr hδ₀_lt_right
            linarith
          nlinarith [hα.1, hα.2]
        have hu_eq : (1 - α) • (q + δ₀ • w) + α • (p + ε • w) =
            q + ((t_α - t₀) * ε) • w := by
          rw [hq_eq]; ext i
          simp only [t_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hε]; ring
        dsimp only; rw [hu_eq]
        refine ⟨hseg_param t_α ⟨le_of_lt (lt_trans ht₀_pos ht_gt), ht_le1⟩, ?_⟩
        intro heq
        have hmul0 : ((t_α - t₀) * ε) • w = 0 :=
          add_left_cancel ((Set.mem_singleton_iff.mp heq).trans (add_zero q).symm)
        have hw_ne : w ≠ 0 := fun hw0 ↦ hc j₀ (by simp [hw0])
        have hnum0 : (t_α - t₀) * ε = 0 := (smul_eq_zero.mp hmul0).resolve_right hw_ne
        nlinarith [ht_gt, hε]
      constructor
      · intro hpε; by_contra hqδ
        obtain ⟨u, hu_seg, hu_fr⟩ := exists_mem_frontier_on_segment hpε hqδ
        rw [segment_symm] at hu_seg
        have ⟨hu_full, hu_ne⟩ := hsub_seg hu_seg
        exact hu_ne (hseg_frontier_sub ⟨hu_full, hu_fr⟩)
      · intro hqδ; by_contra hpε
        obtain ⟨u, hu_seg, hu_fr⟩ := exists_mem_frontier_on_segment hqδ hpε
        have ⟨hu_full, hu_ne⟩ := hsub_seg hu_seg
        exact hu_ne (hseg_frontier_sub ⟨hu_full, hu_fr⟩)
    have hleft_iff : p ∈ tile M w z σ ↔ q + (-δ₀) • w ∈ tile M w z σ := by
      have hsub_seg : segment ℝ p (q + (-δ₀) • w) ⊆
          segment ℝ p (p + ε • w) \ {q} := by
        intro u hu
        rw [segment_eq_image] at hu
        obtain ⟨α, hα, rfl⟩ := hu
        let t_α := α * (t₀ - δ₀ / ε)
        have ht_ge0 : 0 ≤ t_α := by
          have hgt0 : 0 < t₀ - δ₀ / ε := by
            have := (div_lt_iff₀ hε).mpr hδ₀_lt_left
            linarith
          exact mul_nonneg hα.1 (le_of_lt hgt0)
        have ht_lt : t_α < t₀ := by
          have hd : 0 < δ₀ / ε := div_pos hδ₀_pos hε
          have hgt0 : 0 < t₀ - δ₀ / ε := by
            have := (div_lt_iff₀ hε).mpr hδ₀_lt_left
            linarith
          nlinarith [hα.1, hα.2]
        have hu_eq : (1 - α) • p + α • (q + (-δ₀) • w) =
            q + ((t_α - t₀) * ε) • w := by
          rw [hq_eq]; ext i
          simp only [t_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hε]; ring
        dsimp only; rw [hu_eq]
        refine ⟨hseg_param t_α ⟨ht_ge0, le_of_lt (lt_trans ht_lt ht₀.2)⟩, ?_⟩
        intro heq
        have hmul0 : ((t_α - t₀) * ε) • w = 0 :=
          add_left_cancel ((Set.mem_singleton_iff.mp heq).trans (add_zero q).symm)
        have hw_ne : w ≠ 0 := fun hw0 ↦ hc j₀ (by simp [hw0])
        have hnum0 : (t_α - t₀) * ε = 0 := (smul_eq_zero.mp hmul0).resolve_right hw_ne
        nlinarith [ht_lt, hε]
      constructor
      · intro hp_in; by_contra hqδ
        obtain ⟨u, hu_seg, hu_fr⟩ := exists_mem_frontier_on_segment hp_in hqδ
        have ⟨hu_full, hu_ne⟩ := hsub_seg hu_seg
        exact hu_ne (hseg_frontier_sub ⟨hu_full, hu_fr⟩)
      · intro hqδ; by_contra hp_in
        obtain ⟨u, hu_seg, hu_fr⟩ := exists_mem_frontier_on_segment hqδ hp_in
        rw [segment_symm] at hu_seg
        have ⟨hu_full, hu_ne⟩ := hsub_seg hu_seg
        exact hu_ne (hseg_frontier_sub ⟨hu_full, hu_fr⟩)
    have hwsgn_iff := wsgn_eq_one_iff_coord hw (f := ⟨z, σ, j₀, s₀⟩) hσ
    change wsgn M w ⟨z, σ, j₀, s₀⟩ = 1 ↔ (s₀ = 0 ∧ 0 < c j₀) ∨ (s₀ = 1 ∧ c j₀ < 0) at hwsgn_iff
    change x₀ j₀ = (s₀.val : ℝ) at hx₀j
    have hpos_abs : |δ₀| ≤ δ₀ := by rw [abs_of_pos hδ₀_pos]
    have hneg_abs : |-δ₀| ≤ δ₀ := by rw [abs_neg, abs_of_pos hδ₀_pos]
    rcases wsgn_eq_one_or_neg_one M w ⟨z, σ, j₀, s₀⟩ with hwsgn1 | hwsgn_neg1
    · rw [hwsgn1]
      have hcond := hwsgn_iff.mp hwsgn1
      have h_in_right : x₀ + δ₀ • c ∈ halfOpenCoordBox c := by
        intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j₀
        · subst hij
          have hj_half := hsmall_j₀ δ₀ hpos_abs
          rcases hcond with ⟨rfl, hcj⟩ | ⟨rfl, hcj⟩
          · rw [hx₀j]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]
            have h1 : 0 < δ₀ * c i := mul_pos hδ₀_pos hcj
            have h2 : δ₀ * c i < 1 := by linarith [le_abs_self (δ₀ * c i)]
            exact ⟨fun hn ↦ absurd hcj (not_lt_of_gt hn), fun _ ↦ ⟨le_of_lt h1, h2⟩⟩
          · rw [hx₀j]; simp only [Fin.val_one, Nat.cast_one]
            have h1 : δ₀ * c i < 0 := mul_neg_of_pos_of_neg hδ₀_pos hcj
            have h2 : -1 / 2 ≤ δ₀ * c i := by linarith [neg_le_abs (δ₀ * c i)]
            exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun hp ↦ absurd hcj (not_lt_of_gt hp)⟩
        · have hb := hsmall_coord δ₀ hpos_abs i hij
          exact ⟨fun _ ↦ ⟨hb.1, le_of_lt hb.2⟩, fun _ ↦ ⟨le_of_lt hb.1, hb.2⟩⟩
      have h_out_left : x₀ + (-δ₀) • c ∉ halfOpenCoordBox c := by
        intro hmem; have hj_box := hmem j₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj_box
        rcases hcond with ⟨rfl, hcj⟩ | ⟨rfl, hcj⟩
        · rw [hx₀j] at hj_box; simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hj_box
          have hlt : (-δ₀) * c j₀ < 0 := by nlinarith
          linarith [(hj_box.2 hcj).1]
        · rw [hx₀j] at hj_box; simp only [Fin.val_one, Nat.cast_one] at hj_box
          have hgt : 0 < (-δ₀) * c j₀ := by nlinarith
          linarith [(hj_box.1 hcj).2]
      have hpε_in : p + ε • w ∈ tile M w z σ :=
        hright_iff.mpr ((hpt_mem_tile δ₀).mpr h_in_right)
      have hp_out : p ∉ tile M w z σ :=
        mt hleft_iff.mp (mt (hpt_mem_tile (-δ₀)).mp h_out_left)
      rw [supportInd_of_mem hpε_in, supportInd_of_notMem hp_out]; norm_num
    · rw [hwsgn_neg1]
      have hnot_cond : ¬ ((s₀ = 0 ∧ 0 < c j₀) ∨ (s₀ = 1 ∧ c j₀ < 0)) :=
        mt hwsgn_iff.mpr (by rw [hwsgn_neg1]; norm_num)
      have hcond' : (s₀ = 0 ∧ c j₀ < 0) ∨ (s₀ = 1 ∧ 0 < c j₀) := by
        fin_cases s₀
        · left; exact ⟨rfl, (lt_or_gt_of_ne (hc j₀)).resolve_right
            fun hp ↦ hnot_cond (Or.inl ⟨rfl, hp⟩)⟩
        · right; exact ⟨rfl, (lt_or_gt_of_ne (hc j₀)).resolve_left
            fun hn ↦ hnot_cond (Or.inr ⟨rfl, hn⟩)⟩
      have h_out_right : x₀ + δ₀ • c ∉ halfOpenCoordBox c := by
        intro hmem; have hj_box := hmem j₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj_box
        rcases hcond' with ⟨rfl, hcj⟩ | ⟨rfl, hcj⟩
        · rw [hx₀j] at hj_box; simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hj_box
          have hlt : δ₀ * c j₀ < 0 := mul_neg_of_pos_of_neg hδ₀_pos hcj
          linarith [(hj_box.1 hcj).1]
        · rw [hx₀j] at hj_box; simp only [Fin.val_one, Nat.cast_one] at hj_box
          have hgt : 0 < δ₀ * c j₀ := mul_pos hδ₀_pos hcj
          linarith [(hj_box.2 hcj).2]
      have h_in_left : x₀ + (-δ₀) • c ∈ halfOpenCoordBox c := by
        intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j₀
        · subst hij
          have hj_half := hsmall_j₀ (-δ₀) hneg_abs
          rcases hcond' with ⟨rfl, hcj⟩ | ⟨rfl, hcj⟩
          · rw [hx₀j]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]
            have h1 : 0 < (-δ₀) * c i := by nlinarith
            have h2 : (-δ₀) * c i ≤ 1 := by linarith [le_abs_self ((-δ₀) * c i)]
            exact ⟨fun _ ↦ ⟨h1, h2⟩, fun hp ↦ absurd hcj (not_lt_of_gt hp)⟩
          · rw [hx₀j]; simp only [Fin.val_one, Nat.cast_one]
            have h1 : (-δ₀) * c i < 0 := by nlinarith
            have h2 : -1 / 2 ≤ (-δ₀) * c i := by linarith [neg_le_abs ((-δ₀) * c i)]
            exact ⟨fun hn ↦ absurd hcj (not_lt_of_gt hn), fun _ ↦ ⟨by linarith, by linarith⟩⟩
        · have hb := hsmall_coord (-δ₀) hneg_abs i hij
          exact ⟨fun _ ↦ ⟨hb.1, le_of_lt hb.2⟩, fun _ ↦ ⟨le_of_lt hb.1, hb.2⟩⟩
      have hpε_out : p + ε • w ∉ tile M w z σ :=
        mt hright_iff.mp (mt (hpt_mem_tile δ₀).mp h_out_right)
      have hp_in : p ∈ tile M w z σ :=
        hleft_iff.mpr ((hpt_mem_tile (-δ₀)).mpr h_in_left)
      rw [supportInd_of_notMem hpε_out, supportInd_of_mem hp_in]; norm_num
  · push Not at hhit
    have hdisj_fr : Disjoint (segment ℝ p (p + ε • w)) (frontier (tile M w z σ)) := by
      rw [Set.disjoint_left]
      intro u hu_seg hu_fr
      have huq : u = q := hseg_frontier_sub ⟨hu_seg, hu_fr⟩
      subst huq
      rw [frontier_tile hw z hσ] at hu_fr
      simp only [Set.mem_iUnion] at hu_fr
      obtain ⟨j, s, hcl⟩ := hu_fr
      rcases closure_facetSet_subset_union_facetSet_intrinsicFrontier hcl with hf | hif
      · exact hhit (j, s) hf
      · exact Set.disjoint_left.mp (hfront_disj j s) hu_seg hif
    have hiff_mem : p + ε • w ∈ tile M w z σ ↔ p ∈ tile M w z σ := by
      constructor
      · intro hpε; by_contra hp
        obtain ⟨u, hu_seg, hu_fr⟩ := exists_mem_frontier_on_segment hpε hp
        rw [segment_symm] at hu_seg
        exact Set.disjoint_left.mp hdisj_fr hu_seg hu_fr
      · intro hp; by_contra hpε
        obtain ⟨u, hu_seg, hu_fr⟩ := exists_mem_frontier_on_segment hp hpε
        exact Set.disjoint_left.mp hdisj_fr hu_seg hu_fr
    have hsum_zero : (∑ js ∈ S_hit, wsgn M w ⟨z, σ, js.1, js.2⟩) = 0 :=
      Finset.sum_eq_zero fun js hjs ↦ False.elim (hhit js ((hS_hit js).mp hjs))
    rw [hsum_zero]
    by_cases hp : p ∈ tile M w z σ
    · rw [supportInd_of_mem (hiff_mem.mpr hp), supportInd_of_mem hp, sub_self]
    · rw [supportInd_of_notMem (mt hiff_mem.mp hp), supportInd_of_notMem hp, sub_self]

/-- Single-point facet crossing jump formula: if `M` is invertible, `w` is a generic orientation
direction for `M`, and the closed line segment `[p, p + ε • w]` (`ε > 0`) meets the union of all
tile facets in a single point `q` lying in `openSegment ℝ p (p + ε • w)` while avoiding every facet
relative boundary `intrinsicFrontier ℝ (facetSet M w f)`, then the net change in `signedTileCount`
across the segment is the sum of `wsgn M w f * tsgn M f` over all facets containing `q`. -/
theorem signedTileCount_add_smul_sub_eq_sum_wsgn_mul_tsgn {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    {p q : Fin (r + k) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hq_open : q ∈ openSegment ℝ p (p + ε • w))
    (hinter : segment ℝ p (p + ε • w) ∩ (⋃ f : FacetIndex r k, facetSet M w f) = {q})
    (hfront : ∀ f : FacetIndex r k,
      Disjoint (segment ℝ p (p + ε • w)) (intrinsicFrontier ℝ (facetSet M w f))) :
    signedTileCount M w (p + ε • w) - signedTileCount M w p =
      ∑ f ∈ (finite_facetSet_containing hM hw q).toFinset, wsgn M w f * tsgn M f := by
  classical
  have hinter_sub : ∀ f : FacetIndex r k, segment ℝ p (p + ε • w) ∩ facetSet M w f ⊆ {q} := by
    intro f u ⟨hu_seg, hu_f⟩
    rw [← hinter]
    exact ⟨hu_seg, Set.mem_iUnion.mpr ⟨f, hu_f⟩⟩
  let K : Set (Fin (r + k) → ℝ) := {p, p + ε • w, q}
  have hK_bdd : Bornology.IsBounded K :=
    ((Bornology.isBounded_singleton (x := q)).insert (p + ε • w)).insert p
  let F_q := (finite_facetSet_containing hM hw q).toFinset
  let P_p := (finite_posTile_inter_of_isBounded w hM hK_bdd).toFinset
  let N_p := (finite_negTile_inter_of_isBounded w hM hK_bdd).toFinset
  have hpos_diff :
      (∑' idx : PosTileIndex M, supportInd (posTile M w idx) (p + ε • w)) -
        (∑' idx : PosTileIndex M, supportInd (posTile M w idx) p) =
      ∑ idx ∈ P_p,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p) := by
    have hpε_out : ∀ idx ∉ P_p, p + ε • w ∉ posTile M w idx := fun idx hnot hpε ↦
      hnot ((finite_posTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p + ε • w, hpε, Or.inr (Or.inl rfl)⟩)
    have hp_out : ∀ idx ∉ P_p, p ∉ posTile M w idx := fun idx hnot hp_in ↦
      hnot ((finite_posTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p, hp_in, Or.inl rfl⟩)
    rw [tsum_eq_sum fun idx h ↦ supportInd_of_notMem (hpε_out idx h),
      tsum_eq_sum fun idx h ↦ supportInd_of_notMem (hp_out idx h), ← Finset.sum_sub_distrib]
    rfl
  have hneg_diff :
      (∑' idx : NegTileIndex M, supportInd (negTile M w idx) (p + ε • w)) -
        (∑' idx : NegTileIndex M, supportInd (negTile M w idx) p) =
      ∑ idx ∈ N_p,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p) := by
    have hpε_out : ∀ idx ∉ N_p, p + ε • w ∉ negTile M w idx := fun idx hnot hpε ↦
      hnot ((finite_negTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p + ε • w, hpε, Or.inr (Or.inl rfl)⟩)
    have hp_out : ∀ idx ∉ N_p, p ∉ negTile M w idx := fun idx hnot hp_in ↦
      hnot ((finite_negTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p, hp_in, Or.inl rfl⟩)
    rw [tsum_eq_sum fun idx h ↦ supportInd_of_notMem (hpε_out idx h),
      tsum_eq_sum fun idx h ↦ supportInd_of_notMem (hp_out idx h), ← Finset.sum_sub_distrib]
    rfl
  have hstc_diff : signedTileCount M w (p + ε • w) - signedTileCount M w p =
      (∑ idx ∈ P_p,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p)) -
      (∑ idx ∈ N_p,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p)) := by
    rw [signedTileCount_def, signedTileCount_def]
    linarith [hpos_diff, hneg_diff]
  rw [hstc_diff]
  let Z : Finset (Fin (r + k) → ℤ) :=
    P_p.image Prod.fst ∪ N_p.image Prod.fst ∪ F_q.image FacetIndex.z
  let S_pos_Z : Finset (PosTileIndex M) := Z ×ˢ Finset.univ
  let S_neg_Z : Finset (NegTileIndex M) := Z ×ˢ Finset.univ
  have hP_sub : P_p ⊆ S_pos_Z := fun idx hidx ↦
    Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hidx)), Finset.mem_univ _⟩
  have hN_sub : N_p ⊆ S_neg_Z := fun idx hidx ↦
    Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hidx)), Finset.mem_univ _⟩
  have hP_ext :
      (∑ idx ∈ P_p,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p)) =
      ∑ idx ∈ S_pos_Z,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p) := by
    refine Finset.sum_subset hP_sub fun idx _ hnot ↦ ?_
    have hpε : p + ε • w ∉ tile M w idx.1 idx.2.val := fun hin ↦
      hnot ((finite_posTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p + ε • w, hin, Or.inr (Or.inl rfl)⟩)
    have hp_in : p ∉ tile M w idx.1 idx.2.val := fun hin ↦
      hnot ((finite_posTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p, hin, Or.inl rfl⟩)
    rw [supportInd_of_notMem hpε, supportInd_of_notMem hp_in, sub_self]
  have hN_ext :
      (∑ idx ∈ N_p,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p)) =
      ∑ idx ∈ S_neg_Z,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p) := by
    refine Finset.sum_subset hN_sub fun idx _ hnot ↦ ?_
    have hpε : p + ε • w ∉ tile M w idx.1 idx.2.val := fun hin ↦
      hnot ((finite_negTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p + ε • w, hin, Or.inr (Or.inl rfl)⟩)
    have hp_in : p ∉ tile M w idx.1 idx.2.val := fun hin ↦
      hnot ((finite_negTile_inter_of_isBounded w hM hK_bdd).mem_toFinset.mpr
        ⟨p, hin, Or.inl rfl⟩)
    rw [supportInd_of_notMem hpε, supportInd_of_notMem hp_in, sub_self]
  rw [hP_ext, hN_ext]
  let mkEmb : (Fin (r + k) → ℤ) → Set.powersetCard (Fin (r + k)) r →
      (Fin (r + k) × Fin 2) ↪ FacetIndex r k := fun z σ ↦
    ⟨fun js ↦ ⟨z, σ, js.1, js.2⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (congrArg FacetIndex.j h) (congrArg FacetIndex.s h)⟩
  have hpos_facets :
      (∑ idx ∈ S_pos_Z,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p)) =
      ∑ f ∈ F_q with 0 < (fragmentMatrix M f.σ).det, wsgn M w f * tsgn M f := by
    let B_pos : PosTileIndex M → Finset (FacetIndex r k) := fun idx ↦
      ((Finset.univ : Finset (Fin (r + k) × Fin 2)).map (mkEmb idx.1 idx.2.val)).filter
        fun f ↦ q ∈ facetSet M w f
    have h1 : ∀ idx ∈ S_pos_Z,
        supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p =
        ∑ f ∈ B_pos idx, wsgn M w f * tsgn M f := by
      intro idx _
      have hunit : IsUnit (fragmentMatrix M idx.2.val).det := Ne.isUnit (ne_of_gt idx.2.prop)
      rw [tile_supportInd_jump_eq_sum_wsgn hw idx.1 hunit hε hq_open
        (fun j s ↦ hinter_sub ⟨idx.1, idx.2.val, j, s⟩)
        (fun j s ↦ hfront ⟨idx.1, idx.2.val, j, s⟩)
        (Finset.univ.filter fun js : Fin (r + k) × Fin 2 ↦
          q ∈ facetSet M w ⟨idx.1, idx.2.val, js.1, js.2⟩)
        (fun js ↦ by simp)]
      dsimp only [B_pos]; rw [Finset.filter_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun js _ ↦ ?_
      have htsgn : tsgn M ⟨idx.1, idx.2.val, js.1, js.2⟩ = 1 :=
        (tsgn_eq_one_iff M _).mpr idx.2.prop
      change wsgn M w ⟨idx.1, idx.2.val, js.1, js.2⟩ =
        wsgn M w ⟨idx.1, idx.2.val, js.1, js.2⟩ * tsgn M ⟨idx.1, idx.2.val, js.1, js.2⟩
      rw [htsgn, mul_one]
    have hdisj_B : (S_pos_Z : Set (PosTileIndex M)).PairwiseDisjoint B_pos := by
      intro idx₁ _ idx₂ _ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
      simp only [B_pos, mkEmb, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        at hf₁ hf₂
      obtain ⟨⟨⟨j₁, s₁⟩, rfl⟩, _⟩ := hf₁
      obtain ⟨⟨⟨j₂, s₂⟩, heq⟩, _⟩ := hf₂
      exact hne (Prod.ext (congrArg FacetIndex.z heq).symm
        (Subtype.ext (congrArg FacetIndex.σ heq).symm))
    rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion hdisj_B]
    congr 1; ext f
    simp only [B_pos, mkEmb, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map,
      Finset.mem_univ, true_and, F_q, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, ⟨σ, hdet⟩⟩, _, ⟨⟨j, s⟩, rfl⟩, hq_f⟩; exact ⟨hq_f, hdet⟩
    · rintro ⟨hq_f, hdet⟩
      have hf_mem : f ∈ F_q := (finite_facetSet_containing hM hw q).mem_toFinset.mpr hq_f
      have hz_Z : f.z ∈ Z := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf_mem)
      exact ⟨(f.z, ⟨f.σ, hdet⟩), Finset.mem_product.mpr ⟨hz_Z, Finset.mem_univ _⟩,
        ⟨(f.j, f.s), rfl⟩, hq_f⟩
  have hneg_facets :
      (∑ idx ∈ S_neg_Z,
        (supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p)) =
      -(∑ f ∈ F_q with (fragmentMatrix M f.σ).det < 0, wsgn M w f * tsgn M f) := by
    let B_neg : NegTileIndex M → Finset (FacetIndex r k) := fun idx ↦
      ((Finset.univ : Finset (Fin (r + k) × Fin 2)).map (mkEmb idx.1 idx.2.val)).filter
        fun f ↦ q ∈ facetSet M w f
    have h1 : ∀ idx ∈ S_neg_Z,
        supportInd (tile M w idx.1 idx.2.val) (p + ε • w) -
          supportInd (tile M w idx.1 idx.2.val) p =
        -(∑ f ∈ B_neg idx, wsgn M w f * tsgn M f) := by
      intro idx _
      have hunit : IsUnit (fragmentMatrix M idx.2.val).det := Ne.isUnit (ne_of_lt idx.2.prop)
      rw [tile_supportInd_jump_eq_sum_wsgn hw idx.1 hunit hε hq_open
        (fun j s ↦ hinter_sub ⟨idx.1, idx.2.val, j, s⟩)
        (fun j s ↦ hfront ⟨idx.1, idx.2.val, j, s⟩)
        (Finset.univ.filter fun js : Fin (r + k) × Fin 2 ↦
          q ∈ facetSet M w ⟨idx.1, idx.2.val, js.1, js.2⟩)
        (fun js ↦ by simp)]
      dsimp only [B_neg]; rw [Finset.filter_map, Finset.sum_map, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun js _ ↦ ?_
      have htsgn : tsgn M ⟨idx.1, idx.2.val, js.1, js.2⟩ = -1 :=
        (tsgn_eq_neg_one_iff_of_det_ne_zero (ne_of_lt idx.2.prop)).mpr idx.2.prop
      change wsgn M w ⟨idx.1, idx.2.val, js.1, js.2⟩ =
        -(wsgn M w ⟨idx.1, idx.2.val, js.1, js.2⟩ * tsgn M ⟨idx.1, idx.2.val, js.1, js.2⟩)
      rw [htsgn]; ring
    have hdisj_B : (S_neg_Z : Set (NegTileIndex M)).PairwiseDisjoint B_neg := by
      intro idx₁ _ idx₂ _ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
      simp only [B_neg, mkEmb, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        at hf₁ hf₂
      obtain ⟨⟨⟨j₁, s₁⟩, rfl⟩, _⟩ := hf₁
      obtain ⟨⟨⟨j₂, s₂⟩, heq⟩, _⟩ := hf₂
      exact hne (Prod.ext (congrArg FacetIndex.z heq).symm
        (Subtype.ext (congrArg FacetIndex.σ heq).symm))
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ← Finset.sum_biUnion hdisj_B]
    congr 2; ext f
    simp only [B_neg, mkEmb, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map,
      Finset.mem_univ, true_and, F_q, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, ⟨σ, hdet⟩⟩, _, ⟨⟨j, s⟩, rfl⟩, hq_f⟩; exact ⟨hq_f, hdet⟩
    · rintro ⟨hq_f, hdet⟩
      have hf_mem : f ∈ F_q := (finite_facetSet_containing hM hw q).mem_toFinset.mpr hq_f
      have hz_Z : f.z ∈ Z := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf_mem)
      exact ⟨(f.z, ⟨f.σ, hdet⟩), Finset.mem_product.mpr ⟨hz_Z, Finset.mem_univ _⟩,
        ⟨(f.j, f.s), rfl⟩, hq_f⟩
  rw [hpos_facets, hneg_facets, sub_neg_eq_add]
  have hdisj_pn : Disjoint
      (F_q.filter fun f ↦ 0 < (fragmentMatrix M f.σ).det)
      (F_q.filter fun f ↦ (fragmentMatrix M f.σ).det < 0) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  rw [← Finset.sum_union hdisj_pn]
  congr 1; ext f
  simp only [Finset.mem_union, Finset.mem_filter, F_q, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hq_f, _⟩ | ⟨hq_f, _⟩) <;> exact hq_f
  · intro hq_f
    have hunit : IsUnit (fragmentMatrix M f.σ).det := by
      by_contra hnot
      rw [facetSet_of_not_isUnit_det w hnot] at hq_f
      exact hq_f
    rcases lt_or_gt_of_ne hunit.ne_zero with hneg | hpos
    · exact Or.inr ⟨hq_f, hneg⟩
    · exact Or.inl ⟨hq_f, hpos⟩

end Papers.arxiv_2307_07900
