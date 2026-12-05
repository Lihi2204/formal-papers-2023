module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hamza El-Kebir, Richard Berlin, Joseph Bentsman, and Melkior Ornik, "Viability under Degraded
Control Authority", arXiv:2310.15132 (v1), https://arxiv.org/abs/2310.15132v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Geometry.Convex.StarBody
public import TauCeti.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Star-Shaped Minkowski Gauge Functions and Control Authority Degradation Models

This module formalizes the foundational objects and assumptions for real-time identification of
control authority degradation maps (CDMs) in `arXiv:2310.15132v1` under standard Lean axioms:

- **Star-shaped sets and Minkowski gauge functions (MGFs)**: radial segment union representation
  `starSegmentUnion`, `IsStarShapedWithMGF`, canonical radial gauge `starMGF`, existence and
  uniqueness of MGFs on the unit sphere `existsUnique_starMGF`, and a counterexample
  `closedBall_mgf_not_unique` showing that MGF uniqueness fails when parametrized over the
  closed unit ball instead of the unit sphere.
- **Lipschitz MGFs and radial envelopes**: `HasLipRadialMGF`, outer and inner sample radial bounds
  (`outerRadialBound`, `innerRadialBound`), and sample-generated outer/inner approximation sets
  (`outerApproxSet`, `innerApproxSet`).
- **Control-affine dynamics, Moore–Penrose left-invertibility, and CDMs**:
  `ControlAffineDynamics`, `IsLeftInvertibleControlOp`, `leftInverseOp` via
  `ContinuousLinearMap.moorePenrose`, finite-dimensional closed-range and full-column-rank
  equivalence `finDim_closedRange_and_rank_of_injective`, partial and conditional CDMs
  (`pCdmInternal`, `pCdmExternal`, `nModeCdm`), `NModeAffineCdm`, and the closed-thickening
  characterization of Hausdorff distance `hausdorffDist_eq_thickening_sInf`.

## Main declarations

- `Papers.arxiv_2310_15132.starSegmentUnion`,
  `Papers.arxiv_2310_15132.IsStarShapedWithMGF`,
  `Papers.arxiv_2310_15132.starMGF`,
  `Papers.arxiv_2310_15132.existsUnique_starMGF`,
  `Papers.arxiv_2310_15132.closedBall_mgf_not_unique`
- `Papers.arxiv_2310_15132.HasLipRadialMGF`,
  `Papers.arxiv_2310_15132.outerRadialBound`,
  `Papers.arxiv_2310_15132.innerRadialBound`,
  `Papers.arxiv_2310_15132.outerApproxSet`,
  `Papers.arxiv_2310_15132.innerApproxSet`
- `Papers.arxiv_2310_15132.ControlAffineDynamics`,
  `Papers.arxiv_2310_15132.IsLeftInvertibleControlOp`,
  `Papers.arxiv_2310_15132.leftInverseOp`,
  `Papers.arxiv_2310_15132.recoverDegradedInput`,
  `Papers.arxiv_2310_15132.finDim_closedRange_and_rank_of_injective`
- `Papers.arxiv_2310_15132.pCdmInternal`,
  `Papers.arxiv_2310_15132.pCdmExternal`,
  `Papers.arxiv_2310_15132.nModeCdm`,
  `Papers.arxiv_2310_15132.NModeAffineCdm`,
  `Papers.arxiv_2310_15132.hausdorffDist_eq_thickening_sInf`

## Source correspondence

- Equation `eq:Hausdorff characterization` (`root.tex:317-320` in `arXiv:2310.15132v1`):
  `hausdorffDist_eq_thickening_sInf`
- Definition 2.1 (`root.tex:473-479`): `IsStarShapedWithMGF`, `starMGF`, `existsUnique_starMGF`,
  `closedBall_mgf_not_unique`
- Equations `eq:nom sys` and `eq:degraded sys` (`root.tex:484-490`): `ControlAffineDynamics`,
  `ControlAffineDynamics.nominalVel`, `ControlAffineDynamics.degradedVel`
- Assumption 1 (`assump:inf-dim affine control degradation`, `root.tex:577-584`) and Remark 1
  (`remark:fin-dim affine control degradation`, `root.tex:586-592`): `IsLeftInvertibleControlOp`,
  `leftInverseOp`, `recoverDegradedInput`, `finDim_closedRange_and_rank_of_injective`
- Partial and conditional CDMs (`root.tex:595-601`, Assumption 2 `assump:N-mode c-CDM`
  `root.tex:605-613`): `pCdmInternal`, `pCdmExternal`, `nModeCdm`, `NModeAffineCdm`
- Assumption 3 (`assump:lip MGF`, `root.tex:617-623`): `HasLipRadialMGF`, `outerRadialBound`,
  `innerRadialBound`, `outerApproxSet`, `innerApproxSet`

## Formalization Notes

- Definition 2.1 (`root.tex:473-479` in `arXiv:2310.15132v1`) writes `\mathcal{B}_1` (defined as
  the closed unit ball) as the domain of the unique MGF `\varrho`. Uniqueness holds on the unit
  sphere `Metric.sphere 0 1` (`existsUnique_starMGF`) and fails on `Metric.closedBall 0 1`
  (`closedBall_mgf_not_unique`). See `README.md#formalization-notes`.
-/

public section

open Metric Set Filter Function
open scoped Pointwise

namespace Papers.arxiv_2310_15132

/-! ### Star-shaped sets and Minkowski gauge functions -/

section StarShaped

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Union of closed radial segments `[ς, ς + ϱ l • l]` as `l` ranges over `S`. -/
def starSegmentUnion (ς : E) (ϱ : E → ℝ) (S : Set E) : Set E :=
  ⋃ l ∈ S, segment ℝ ς (ς + ϱ l • l)

/-- Definitional unfolding of `starSegmentUnion`. -/
theorem starSegmentUnion_def (ς : E) (ϱ : E → ℝ) (S : Set E) :
    starSegmentUnion ς ϱ S = ⋃ l ∈ S, segment ℝ ς (ς + ϱ l • l) := by
  rfl

/-- Membership characterization for `starSegmentUnion`. -/
@[simp]
theorem mem_starSegmentUnion_iff {ς : E} {ϱ : E → ℝ} {S : Set E} {x : E} :
    x ∈ starSegmentUnion ς ϱ S ↔ ∃ l ∈ S, x ∈ segment ℝ ς (ς + ϱ l • l) := by
  simp [starSegmentUnion_def]

/-- A closed compact subset `K ⊆ E` is star-shaped with center `ς ∈ K` and unit-sphere
Minkowski gauge function `ϱ : E → ℝ` when `ϱ ≥ 0` on `Metric.sphere 0 1` and `K` is the union of
the radial segments `[ς, ς + ϱ l • l]` over `l ∈ Metric.sphere 0 1`. -/
@[expose]
def IsStarShapedWithMGF (K : Set E) (ς : E) (ϱ : E → ℝ) : Prop :=
  IsClosed K ∧ IsCompact K ∧ ς ∈ K ∧
    (∀ l ∈ sphere (0 : E) 1, 0 ≤ ϱ l) ∧
    K = starSegmentUnion ς ϱ (sphere (0 : E) 1)

/-- Definitional unfolding of `IsStarShapedWithMGF`. -/
theorem isStarShapedWithMGF_def (K : Set E) (ς : E) (ϱ : E → ℝ) :
    IsStarShapedWithMGF K ς ϱ ↔
      IsClosed K ∧ IsCompact K ∧ ς ∈ K ∧
        (∀ l ∈ sphere (0 : E) 1, 0 ≤ ϱ l) ∧
        K = starSegmentUnion ς ϱ (sphere (0 : E) 1) := by
  rfl

/-- Every set satisfying `IsStarShapedWithMGF K ς ϱ` is compact. -/
theorem IsStarShapedWithMGF.isCompact {K : Set E} {ς : E} {ϱ : E → ℝ}
    (hK : IsStarShapedWithMGF K ς ϱ) : IsCompact K :=
  hK.2.1

/-- Every set satisfying `IsStarShapedWithMGF K ς ϱ` contains its star center `ς`. -/
theorem IsStarShapedWithMGF.center_mem {K : Set E} {ς : E} {ϱ : E → ℝ}
    (hK : IsStarShapedWithMGF K ς ϱ) : ς ∈ K :=
  hK.2.2.1

/-- The MGF in `IsStarShapedWithMGF K ς ϱ` is nonnegative on the unit sphere. -/
theorem IsStarShapedWithMGF.nonneg {K : Set E} {ς : E} {ϱ : E → ℝ}
    (hK : IsStarShapedWithMGF K ς ϱ) {l : E} (hl : l ∈ sphere (0 : E) 1) : 0 ≤ ϱ l :=
  hK.2.2.2.1 l hl

/-- Every set satisfying `IsStarShapedWithMGF K ς ϱ` is star-convex at `ς`. -/
theorem IsStarShapedWithMGF.starConvex {K : Set E} {ς : E} {ϱ : E → ℝ}
    (hK : IsStarShapedWithMGF K ς ϱ) : StarConvex ℝ ς K := by
  rw [hK.2.2.2.2]
  intro x hx a b ha hb hab
  rw [mem_starSegmentUnion_iff] at hx ⊢
  obtain ⟨l, hl, hseg⟩ := hx
  exact ⟨l, hl, (convex_segment ς (ς + ϱ l • l)) (left_mem_segment ℝ ς _) hseg ha hb hab⟩

/-- Canonical Minkowski gauge function of `K` centered at `ς`: the radial function
`Convex.radialFun ((-ς) +ᵥ K)` of the translated set `(-ς) +ᵥ K`. -/
noncomputable def starMGF (K : Set E) (ς : E) (l : E) : ℝ :=
  Convex.radialFun ((-ς) +ᵥ K) l

/-- Definitional unfolding of `starMGF`. -/
theorem starMGF_def (K : Set E) (ς l : E) :
    starMGF K ς l = Convex.radialFun ((-ς) +ᵥ K) l := by
  rfl

/-- `starMGF` is everywhere nonnegative. -/
theorem starMGF_nonneg (K : Set E) (ς l : E) : 0 ≤ starMGF K ς l :=
  Convex.radialFun_nonneg _ l

/-- For a compact set `K` containing `ς` and `l ≠ 0`, `ς + starMGF K ς l • l ∈ K`. -/
theorem starMGF_smul_mem {K : Set E} {ς : E} (hK : IsCompact K) (hς : ς ∈ K)
    {l : E} (hl : l ≠ 0) :
    ς + starMGF K ς l • l ∈ K := by
  have hcomp : IsCompact ((-ς) +ᵥ K) := hK.vadd (-ς)
  have h0 : (0 : E) ∈ (-ς) +ᵥ K := ⟨ς, hς, neg_add_cancel ς⟩
  obtain ⟨y, hyK, hy⟩ := Convex.radialFun_smul_mem hcomp h0 hl
  change -ς + y = starMGF K ς l • l at hy
  have hy' : y = ς + starMGF K ς l • l := eq_add_of_neg_add_eq hy
  rwa [← hy']

/-- Ray membership equivalence for compact star-shaped sets centered at `ς`. -/
theorem smul_mem_iff_le_starMGF {K : Set E} {ς : E} (hK : IsCompact K) (hstar : StarConvex ℝ ς K)
    (hς : ς ∈ K) {l : E} (hl : l ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ς + c • l ∈ K ↔ c ≤ starMGF K ς l := by
  have hcomp : IsCompact ((-ς) +ᵥ K) := hK.vadd (-ς)
  have h0 : (0 : E) ∈ (-ς) +ᵥ K := ⟨ς, hς, neg_add_cancel ς⟩
  have hstar0 : StarConvex ℝ (0 : E) ((-ς) +ᵥ K) := by
    intro y hy a b ha hb hab
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨a • ς + b • z, hstar hz ha hb hab, ?_⟩
    have hlin : -ς + (a • ς + b • z) = a • 0 + b • (-ς + z) := by
      have h1 : (1 - a - b) • ς = 0 := by
        rw [show (1 - a - b : ℝ) = 1 - (a + b) from by ring, hab, sub_self, zero_smul]
      calc
        -ς + (a • ς + b • z) = (-ς + (a • ς + b • z)) + (1 - a - b) • ς := by rw [h1, add_zero]
        _ = a • 0 + b • (-ς + z) := by module
    simpa only [vadd_eq_add] using hlin
  have hmem : ς + c • l ∈ K ↔ c • l ∈ (-ς) +ᵥ K := by
    refine ⟨fun h ↦ ⟨ς + c • l, h, by simp⟩, fun ⟨y, hy, hy_eq⟩ ↦ ?_⟩
    change -ς + y = c • l at hy_eq
    have : y = ς + c • l := eq_add_of_neg_add_eq hy_eq
    rwa [← this]
  rw [hmem, starMGF_def]
  exact Convex.smul_mem_iff_le_radialFun hcomp hstar0 h0 hl hc

/-- Point membership characterization for compact star-shaped sets centered at `ς`. -/
theorem mem_iff_norm_sub_le_starMGF {K : Set E} {ς : E} (hK : IsCompact K)
    (hstar : StarConvex ℝ ς K) {x : E} (hx : x ≠ ς) :
    x ∈ K ↔ ‖x - ς‖ ≤ starMGF K ς (‖x - ς‖⁻¹ • (x - ς)) := by
  by_cases hς : ς ∈ K
  · have hne : x - ς ≠ 0 := sub_ne_zero.mpr hx
    have hu : ‖x - ς‖⁻¹ • (x - ς) ≠ 0 :=
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne)) hne
    have hiff := smul_mem_iff_le_starMGF hK hstar hς hu (norm_nonneg (x - ς))
    have hadd : ς + ‖x - ς‖ • (‖x - ς‖⁻¹ • (x - ς)) = x := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul, add_sub_cancel]
    rwa [hadd] at hiff
  · have hEmpty : K = ∅ := by
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hseg := hstar hy (zero_le_one' ℝ) le_rfl (add_zero 1)
      simp only [one_smul, zero_smul, add_zero] at hseg
      exact hς hseg
    subst hEmpty
    have hempty_tr : (-ς) +ᵥ (∅ : Set E) = ∅ := by ext w; simp
    rw [starMGF_def, hempty_tr, Convex.radialFun_empty]
    simp only [mem_empty_iff_false, false_iff, not_le]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)

/-- If `K` is compact and star-shaped at `ς ∈ K` in a nontrivial real normed space, then
`starMGF K ς` is the unique nonnegative function on `Metric.sphere 0 1` whose radial segment union
equals `K`. -/
theorem existsUnique_starMGF [Nontrivial E] {K : Set E} {ς : E} (hK : IsCompact K)
    (hstar : StarConvex ℝ ς K) (hς : ς ∈ K) :
    IsStarShapedWithMGF K ς (starMGF K ς) ∧
      ∀ ϱ' : E → ℝ, IsStarShapedWithMGF K ς ϱ' →
        ∀ l ∈ sphere (0 : E) 1, ϱ' l = starMGF K ς l := by
  refine ⟨⟨hK.isClosed, hK, hς, fun l _ ↦ starMGF_nonneg K ς l, ?_⟩, ?_⟩
  · ext x
    rw [mem_starSegmentUnion_iff]
    constructor
    · intro hx
      by_cases hxς : x = ς
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        set l₀ : E := ‖v‖⁻¹ • v
        have hl₀ : l₀ ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        exact ⟨l₀, hl₀, hxς ▸ left_mem_segment ℝ ς _⟩
      · have hne : x - ς ≠ 0 := sub_ne_zero.mpr hxς
        set l : E := ‖x - ς‖⁻¹ • (x - ς)
        have hl : l ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hle := (mem_iff_norm_sub_le_starMGF hK hstar hxς).mp hx
        refine ⟨l, hl, ?_⟩
        rw [segment_eq_image]
        rcases eq_or_lt_of_le (starMGF_nonneg K ς l) with hr0 | hrpos
        · have hxnorm0 : ‖x - ς‖ = 0 := le_antisymm (hle.trans hr0.symm.le) (norm_nonneg _)
          exact absurd (sub_eq_zero.mp (norm_eq_zero.mp hxnorm0)) hxς
        · refine ⟨‖x - ς‖ / starMGF K ς l,
            ⟨div_nonneg (norm_nonneg _) hrpos.le, (div_le_one hrpos).mpr hle⟩, ?_⟩
          dsimp only
          simp only [smul_add, smul_smul]
          have hscale : (‖x - ς‖ / starMGF K ς l) * starMGF K ς l = ‖x - ς‖ :=
            div_mul_cancel₀ _ hrpos.ne'
          rw [hscale, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
          module
    · rintro ⟨l, hl, hseg⟩
      have hl0 : l ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨l, hl⟩
      rw [segment_eq_image] at hseg
      obtain ⟨t, ht, rfl⟩ := hseg
      dsimp only
      have hline : (1 - t) • ς + t • (ς + starMGF K ς l • l) =
          ς + (t * starMGF K ς l) • l := by
        simp only [smul_add, smul_smul]
        module
      rw [hline]
      exact (smul_mem_iff_le_starMGF hK hstar hς hl0
        (mul_nonneg ht.1 (starMGF_nonneg K ς l))).mpr
        (mul_le_of_le_one_left (starMGF_nonneg K ς l) ht.2)
  · intro ϱ' hϱ' l hl
    have hnorm : ‖l‖ = 1 := mem_sphere_zero_iff_norm.mp hl
    have hl0 : l ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨l, hl⟩
    have hmem' : ς + ϱ' l • l ∈ K := by
      rw [hϱ'.2.2.2.2, mem_starSegmentUnion_iff]
      exact ⟨l, hl, right_mem_segment ℝ ς (ς + ϱ' l • l)⟩
    have hle1 : ϱ' l ≤ starMGF K ς l :=
      (smul_mem_iff_le_starMGF hK hstar hς hl0 (hϱ'.nonneg hl)).mp hmem'
    have hmem : ς + starMGF K ς l • l ∈ K := starMGF_smul_mem hK hς hl0
    rw [hϱ'.2.2.2.2, mem_starSegmentUnion_iff] at hmem
    obtain ⟨l', hl', hseg⟩ := hmem
    have hnorm' : ‖l'‖ = 1 := mem_sphere_zero_iff_norm.mp hl'
    rw [segment_eq_image] at hseg
    obtain ⟨t, ht, heq⟩ := hseg
    dsimp only at heq
    have hline : (1 - t) • ς + t • (ς + ϱ' l' • l') = ς + (t * ϱ' l') • l' := by
      simp only [smul_add, smul_smul]
      module
    rw [hline, ← hϱ'.2.2.2.2] at heq
    have hvec : (t * ϱ' l') • l' = starMGF K ς l • l := add_left_cancel heq
    have hnorm_eq : t * ϱ' l' = starMGF K ς l := by
      have hn := congrArg norm hvec
      rw [norm_smul, norm_smul, hnorm', hnorm, mul_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg ht.1 (hϱ'.nonneg hl')),
        Real.norm_of_nonneg (starMGF_nonneg K ς l)] at hn
      exact hn
    have hle2 : starMGF K ς l ≤ ϱ' l := by
      rcases eq_or_lt_of_le (starMGF_nonneg K ς l) with hr0 | hrpos
      · exact hr0.symm.le.trans (hϱ'.nonneg hl)
      · have hpos : 0 < t * ϱ' l' := hnorm_eq.symm ▸ hrpos
        have hl_eq : l' = l := by
          have hsmul := congrArg (fun v : E ↦ (starMGF K ς l)⁻¹ • v) hvec
          rw [smul_smul, ← hnorm_eq, inv_mul_cancel₀ hpos.ne', one_smul,
            smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hsmul
          exact hsmul
        calc
          starMGF K ς l = t * ϱ' l' := hnorm_eq.symm
          _ = t * ϱ' l := by rw [← hl_eq]
          _ ≤ 1 * ϱ' l := mul_le_mul_of_nonneg_right ht.2 (hϱ'.nonneg hl)
          _ = ϱ' l := one_mul _
    exact le_antisymm hle1 hle2

private lemma real_mem_segment_zero_iff {a x : ℝ} :
    x ∈ segment ℝ (0 : ℝ) a ↔ ∃ t ∈ Icc (0 : ℝ) 1, t * a = x := by
  rw [segment_eq_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  simp

/-- Counterexample to literal MGF uniqueness over the closed unit ball `Metric.closedBall 0 1`:
on `ℝ`, for `K = Metric.closedBall (0 : ℝ) 1` and center `ς = 0`, two distinct nonnegative
functions `ϱ₁ ≠ ϱ₂` produce the exact same union `starSegmentUnion 0 ϱᵢ (closedBall 0 1) = K`. -/
theorem closedBall_mgf_not_unique :
    ∃ ϱ₁ ϱ₂ : ℝ → ℝ, ϱ₁ ≠ ϱ₂ ∧
      (∀ l ∈ closedBall (0 : ℝ) 1, 0 ≤ ϱ₁ l) ∧
      (∀ l ∈ closedBall (0 : ℝ) 1, 0 ≤ ϱ₂ l) ∧
      starSegmentUnion (0 : ℝ) ϱ₁ (closedBall (0 : ℝ) 1) = closedBall (0 : ℝ) 1 ∧
      starSegmentUnion (0 : ℝ) ϱ₂ (closedBall (0 : ℝ) 1) = closedBall (0 : ℝ) 1 := by
  refine ⟨fun _ ↦ 1, fun l ↦ if l = 0 then 0 else 1, ?_, fun _ _ ↦ zero_le_one,
    fun l _ ↦ by dsimp; split_ifs <;> norm_num, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · ext x
    rw [mem_starSegmentUnion_iff]
    simp only [zero_add, smul_eq_mul, one_mul, real_mem_segment_zero_iff, mem_closedBall_zero_iff,
      Real.norm_eq_abs]
    constructor
    · rintro ⟨l, hl, t, ht, rfl⟩
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 hl (abs_nonneg l) (zero_le_one' ℝ)).trans (by norm_num)
    · intro hx
      exact ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, one_mul x⟩
  · ext x
    rw [mem_starSegmentUnion_iff]
    simp only [zero_add, smul_eq_mul, real_mem_segment_zero_iff, mem_closedBall_zero_iff,
      Real.norm_eq_abs]
    constructor
    · rintro ⟨l, hl, t, ht, rfl⟩
      split_ifs with hl0
      · simp
      · rw [one_mul, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul ht.2 hl (abs_nonneg l) (zero_le_one' ℝ)).trans (by norm_num)
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨0, by simp, 0, ⟨le_rfl, zero_le_one⟩, zero_mul _⟩
      · refine ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        split_ifs; simp_all

end StarShaped

/-! ### Lipschitz MGFs and radial sample approximations -/

section LipMGF

variable {E : Type*} [NormedAddCommGroup E]

/-- A unit-sphere MGF `ϱ : E → ℝ` is `L`-Lipschitz (`0 ≤ L`) when
`|ϱ l - ϱ l'| ≤ L * ‖l - l'‖` for all `l, l' ∈ Metric.sphere 0 1`. -/
@[expose]
def HasLipRadialMGF (ϱ : E → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ l ∈ sphere (0 : E) 1, ∀ l' ∈ sphere (0 : E) 1, |ϱ l - ϱ l'| ≤ L * ‖l - l'‖

/-- Definitional unfolding of `HasLipRadialMGF`. -/
theorem hasLipRadialMGF_def (ϱ : E → ℝ) (L : ℝ) :
    HasLipRadialMGF ϱ L ↔
      0 ≤ L ∧ ∀ l ∈ sphere (0 : E) 1, ∀ l' ∈ sphere (0 : E) 1,
        |ϱ l - ϱ l'| ≤ L * ‖l - l'‖ := by
  rfl

variable [NormedSpace ℝ E]

/-- Outer radial upper bound induced by an exterior sample `u ∉ U` in unit direction `l`. -/
noncomputable def outerRadialBound (L : ℝ) (u l : E) : ℝ :=
  ‖u‖ + L * ‖l - ‖u‖⁻¹ • u‖

/-- Definitional unfolding of `outerRadialBound`. -/
theorem outerRadialBound_def (L : ℝ) (u l : E) :
    outerRadialBound L u l = ‖u‖ + L * ‖l - ‖u‖⁻¹ • u‖ := by
  rfl

/-- Inner radial lower bound induced by an interior sample `u ∈ U` in unit direction `l`. -/
noncomputable def innerRadialBound (L : ℝ) (u l : E) : ℝ :=
  max 0 (‖u‖ - L * ‖l - ‖u‖⁻¹ • u‖)

/-- Definitional unfolding of `innerRadialBound`. -/
theorem innerRadialBound_def (L : ℝ) (u l : E) :
    innerRadialBound L u l = max 0 (‖u‖ - L * ‖l - ‖u‖⁻¹ • u‖) := by
  rfl

/-- `innerRadialBound` is always nonnegative. -/
theorem innerRadialBound_nonneg (L : ℝ) (u l : E) : 0 ≤ innerRadialBound L u l :=
  le_max_left 0 _

/-- Outer star-shaped approximation set determined by a finite set `S_out` of exterior samples
and Lipschitz constant `L`. -/
noncomputable def outerApproxSet (L : ℝ) (S_out : Finset E) : Set E :=
  {x : E | x = 0 ∨ ∀ u ∈ S_out, ‖x‖ ≤ outerRadialBound L u (‖x‖⁻¹ • x)}

/-- Definitional unfolding of `outerApproxSet`. -/
theorem outerApproxSet_def (L : ℝ) (S_out : Finset E) :
    outerApproxSet L S_out =
      {x : E | x = 0 ∨ ∀ u ∈ S_out, ‖x‖ ≤ outerRadialBound L u (‖x‖⁻¹ • x)} := by
  rfl

/-- Membership characterization for `outerApproxSet`. -/
@[simp]
theorem mem_outerApproxSet_iff {L : ℝ} {S_out : Finset E} {x : E} :
    x ∈ outerApproxSet L S_out ↔
      x = 0 ∨ ∀ u ∈ S_out, ‖x‖ ≤ outerRadialBound L u (‖x‖⁻¹ • x) := by
  rfl

/-- `0` belongs to `outerApproxSet L S_out`. -/
theorem zero_mem_outerApproxSet (L : ℝ) (S_out : Finset E) :
    (0 : E) ∈ outerApproxSet L S_out :=
  Or.inl rfl

/-- Inner star-shaped approximation set determined by a finite set `S_in` of interior samples
and Lipschitz constant `L`. -/
noncomputable def innerApproxSet (L : ℝ) (S_in : Finset E) : Set E :=
  {x : E | x = 0 ∨ ∃ u ∈ S_in, ‖x‖ ≤ innerRadialBound L u (‖x‖⁻¹ • x)}

/-- Definitional unfolding of `innerApproxSet`. -/
theorem innerApproxSet_def (L : ℝ) (S_in : Finset E) :
    innerApproxSet L S_in =
      {x : E | x = 0 ∨ ∃ u ∈ S_in, ‖x‖ ≤ innerRadialBound L u (‖x‖⁻¹ • x)} := by
  rfl

/-- Membership characterization for `innerApproxSet`. -/
@[simp]
theorem mem_innerApproxSet_iff {L : ℝ} {S_in : Finset E} {x : E} :
    x ∈ innerApproxSet L S_in ↔
      x = 0 ∨ ∃ u ∈ S_in, ‖x‖ ≤ innerRadialBound L u (‖x‖⁻¹ • x) := by
  rfl

/-- `0` belongs to `innerApproxSet L S_in`. -/
theorem zero_mem_innerApproxSet (L : ℝ) (S_in : Finset E) :
    (0 : E) ∈ innerApproxSet L S_in :=
  Or.inl rfl

end LipMGF

/-! ### Control-affine dynamics, Moore–Penrose left-invertibility, and CDMs -/

section ControlDynamics

/-- Nonlinear control-affine dynamics `x_dot = f(x) + g(x) u` on real Hilbert spaces `X` and `U`. -/
@[ext]
structure ControlAffineDynamics (X U : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- State drift vector field `f : X → X`. -/
  drift : X → X
  /-- State-dependent control allocation operator `g : X → (U →L[ℝ] X)`. -/
  controlMap : X → (U →L[ℝ] X)

section

variable {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Closed-range and injectivity hypothesis on `g : X → (U →L[ℝ] X)` guaranteeing that the
bounded Moore–Penrose pseudoinverse `g(x)†` is a left inverse for every `x ∈ X`. -/
@[expose]
def IsLeftInvertibleControlOp (g : X → (U →L[ℝ] X)) : Prop :=
  ∀ x : X, IsClosed ((g x).range : Set X) ∧ Function.Injective (g x)

/-- Definitional unfolding of `IsLeftInvertibleControlOp`. -/
theorem isLeftInvertibleControlOp_def (g : X → (U →L[ℝ] X)) :
    IsLeftInvertibleControlOp g ↔
      ∀ x : X, IsClosed ((g x).range : Set X) ∧ Function.Injective (g x) := by
  rfl

/-- Every state `x` has closed control range under `IsLeftInvertibleControlOp`. -/
theorem IsLeftInvertibleControlOp.closedRange {g : X → (U →L[ℝ] X)}
    (hg : IsLeftInvertibleControlOp g) (x : X) :
    IsClosed ((g x).range : Set X) :=
  (hg x).1

/-- Every state `x` has injective control operator `g x` under `IsLeftInvertibleControlOp`. -/
theorem IsLeftInvertibleControlOp.injective {g : X → (U →L[ℝ] X)}
    (hg : IsLeftInvertibleControlOp g) (x : X) :
    Function.Injective (g x) :=
  (hg x).2

/-- In finite dimensions (`FiniteDimensional ℝ X`), `g x` automatically has closed range, and
injectivity of `g x` implies `finrank ℝ U ≤ finrank ℝ X` and full column rank
`finrank ℝ (g x).range = finrank ℝ U`. -/
theorem finDim_closedRange_and_rank_of_injective [FiniteDimensional ℝ X]
    (g : X → (U →L[ℝ] X)) (hinj : ∀ x : X, Function.Injective (g x)) :
    IsLeftInvertibleControlOp g ∧
      (∀ x : X, Module.finrank ℝ U ≤ Module.finrank ℝ X ∧
        Module.finrank ℝ (g x).range = Module.finrank ℝ U) := by
  refine ⟨fun x ↦ ⟨Submodule.isClosed_of_finiteDimensional _, hinj x⟩, fun x ↦ ?_⟩
  have hlin : Function.Injective (g x : U →ₗ[ℝ] X) := hinj x
  exact ⟨LinearMap.finrank_le_finrank_of_injective hlin,
    LinearMap.finrank_range_of_inj hlin⟩

end

section

variable {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Nominal state velocity `f(x) + g(x) u` under control input `u`. -/
def ControlAffineDynamics.nominalVel (sys : ControlAffineDynamics X U) (x : X) (u : U) : X :=
  sys.drift x + sys.controlMap x u

/-- Degraded state velocity `f(x) + R (g(x) (P u))` under control authority degradation map `P`
and control effectiveness operator `R`. -/
def ControlAffineDynamics.degradedVel (sys : ControlAffineDynamics X U)
    (R : X →L[ℝ] X) (P : U → U) (x : X) (u : U) : X :=
  sys.drift x + R (sys.controlMap x (P u))

/-- Definitional unfolding of `ControlAffineDynamics.nominalVel`. -/
theorem ControlAffineDynamics.nominalVel_def (sys : ControlAffineDynamics X U) (x : X) (u : U) :
    sys.nominalVel x u = sys.drift x + sys.controlMap x u := by
  rfl

/-- Definitional unfolding of `ControlAffineDynamics.degradedVel`. -/
theorem ControlAffineDynamics.degradedVel_def (sys : ControlAffineDynamics X U)
    (R : X →L[ℝ] X) (P : U → U) (x : X) (u : U) :
    sys.degradedVel R P x u = sys.drift x + R (sys.controlMap x (P u)) := by
  rfl

/-- With unit control effectiveness `R = 1`, degraded velocity reduces to nominal velocity at
`P u`. -/
@[simp]
theorem ControlAffineDynamics.degradedVel_one (sys : ControlAffineDynamics X U)
    (P : U → U) (x : X) (u : U) :
    sys.degradedVel 1 P x u = sys.nominalVel x (P u) := by
  simp [ControlAffineDynamics.degradedVel, ControlAffineDynamics.nominalVel]

/-- Bounded Moore–Penrose pseudoinverse `g(x)† : X →L[ℝ] U` under `IsLeftInvertibleControlOp`. -/
noncomputable def leftInverseOp (g : X → (U →L[ℝ] X)) (hg : IsLeftInvertibleControlOp g)
    (x : X) : X →L[ℝ] U :=
  (g x).moorePenrose (hg.closedRange x)

/-- Definitional unfolding of `leftInverseOp`. -/
theorem leftInverseOp_def (g : X → (U →L[ℝ] X)) (hg : IsLeftInvertibleControlOp g) (x : X) :
    leftInverseOp g hg x = (g x).moorePenrose (hg.closedRange x) := by
  rfl

/-- Composition of `leftInverseOp g hg x` with `g x` is the identity operator on `U`. -/
@[simp]
theorem leftInverseOp_comp_eq_id (g : X → (U →L[ℝ] X)) (hg : IsLeftInvertibleControlOp g)
    (x : X) :
    leftInverseOp g hg x ∘L g x = ContinuousLinearMap.id ℝ U := by
  rw [leftInverseOp_def,
    (g x).moorePenrose_comp_eq_starProjection_ker_orthogonal (hg.closedRange x)]
  ext u
  rw [ContinuousLinearMap.id_apply]
  refine Submodule.starProjection_eq_self_iff.mpr fun w hw ↦ ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  rw [hg.injective x (hw.trans (g x).map_zero.symm), inner_zero_left]

/-- Pointwise left-inverse property `g(x)† (g(x) u) = u`. -/
@[simp]
theorem leftInverseOp_apply_controlMap (g : X → (U →L[ℝ] X)) (hg : IsLeftInvertibleControlOp g)
    (x : X) (u : U) :
    leftInverseOp g hg x (g x u) = u :=
  DFunLike.congr_fun (leftInverseOp_comp_eq_id g hg x) u

/-- Exact recovery of degraded control input `P u` from state velocity `x_dot = f(x) + g(x)(P u)`
via `g(x)† (x_dot - f(x)) = P u`. -/
theorem recoverDegradedInput (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap) {P : U → U} {x x_dot : X} {u : U}
    (hvel : x_dot = sys.degradedVel 1 P x u) :
    leftInverseOp sys.controlMap hg x (x_dot - sys.drift x) = P u := by
  rw [hvel, ControlAffineDynamics.degradedVel_one, ControlAffineDynamics.nominalVel_def,
    add_sub_cancel_left, leftInverseOp_apply_controlMap]

end

section CdmMaps

variable {U : Type*}

/-- Internally acting partial control authority degradation map (p-CDM): applies `P` inside
`Ucheck` and leaves inputs outside `Ucheck` unchanged. -/
noncomputable def pCdmInternal (P : U → U) (Ucheck : Set U) (u : U) : U := by
  classical exact if u ∈ Ucheck then P u else u

/-- Definitional unfolding of `pCdmInternal`. -/
theorem pCdmInternal_def (P : U → U) (Ucheck : Set U) (u : U) :
    pCdmInternal P Ucheck u = by classical exact if u ∈ Ucheck then P u else u := by
  rfl

/-- Evaluation of `pCdmInternal` inside `Ucheck`. -/
@[simp]
theorem pCdmInternal_of_mem {P : U → U} {Ucheck : Set U} {u : U} (hu : u ∈ Ucheck) :
    pCdmInternal P Ucheck u = P u := by
  classical
  simp [pCdmInternal_def, hu]

/-- Evaluation of `pCdmInternal` outside `Ucheck`. -/
@[simp]
theorem pCdmInternal_of_notMem {P : U → U} {Ucheck : Set U} {u : U} (hu : u ∉ Ucheck) :
    pCdmInternal P Ucheck u = u := by
  classical
  simp [pCdmInternal_def, hu]

/-- Additive Iverson-bracket form `u + ⟦u ∈ Ucheck⟧ (P u - u)` of `pCdmInternal`. -/
theorem pCdmInternal_eq_add_ite {V : Type*} [AddCommGroup V] (P : V → V) (Ucheck : Set V)
    (u : V) :
    pCdmInternal P Ucheck u =
      u + by classical exact if u ∈ Ucheck then P u - u else 0 := by
  by_cases hu : u ∈ Ucheck
  · classical
    simp [hu, add_sub_cancel]
  · classical
    simp [hu]

/-- Externally acting partial control authority degradation map (p-CDM): applies `P` outside
`Uhat` and leaves inputs inside `Uhat` unchanged. -/
noncomputable def pCdmExternal (P : U → U) (Uhat : Set U) (u : U) : U := by
  classical exact if u ∉ Uhat then P u else u

/-- Definitional unfolding of `pCdmExternal`. -/
theorem pCdmExternal_def (P : U → U) (Uhat : Set U) (u : U) :
    pCdmExternal P Uhat u = by classical exact if u ∉ Uhat then P u else u := by
  rfl

/-- Evaluation of `pCdmExternal` outside `Uhat`. -/
@[simp]
theorem pCdmExternal_of_notMem {P : U → U} {Uhat : Set U} {u : U} (hu : u ∉ Uhat) :
    pCdmExternal P Uhat u = P u := by
  classical
  simp [pCdmExternal_def, hu]

/-- Evaluation of `pCdmExternal` inside `Uhat`. -/
@[simp]
theorem pCdmExternal_of_mem {P : U → U} {Uhat : Set U} {u : U} (hu : u ∈ Uhat) :
    pCdmExternal P Uhat u = u := by
  classical
  simp [pCdmExternal_def, hu]

/-- Additive Iverson-bracket form `u + ⟦u ∉ Uhat⟧ (P u - u)` of `pCdmExternal`. -/
theorem pCdmExternal_eq_add_ite {V : Type*} [AddCommGroup V] (P : V → V) (Uhat : Set V)
    (u : V) :
    pCdmExternal P Uhat u =
      u + by classical exact if u ∉ Uhat then P u - u else 0 := by
  by_cases hu : u ∈ Uhat
  · classical
    simp [hu]
  · classical
    simp [hu, add_sub_cancel]

/-- Internally acting `N`-mode conditional control authority degradation map (c-CDM): applies
`Q i` when `u ∈ Ucheck i` (for pairwise disjoint `Ucheck`) and `u` otherwise. -/
noncomputable def nModeCdm (N : ℕ) (Ucheck : Fin N → Set U) (Q : Fin N → (U → U)) (u : U) : U := by
  classical exact if h : ∃ i : Fin N, u ∈ Ucheck i then Q h.choose u else u

/-- Definitional unfolding of `nModeCdm`. -/
theorem nModeCdm_def (N : ℕ) (Ucheck : Fin N → Set U) (Q : Fin N → (U → U)) (u : U) :
    nModeCdm N Ucheck Q u =
      by classical exact if h : ∃ i : Fin N, u ∈ Ucheck i then Q h.choose u else u := by
  rfl

/-- When `Ucheck` is pairwise disjoint and `u ∈ Ucheck i`, `nModeCdm` evaluates to `Q i u`. -/
theorem nModeCdm_of_mem {N : ℕ} {Ucheck : Fin N → Set U} (hdisj : Pairwise (Disjoint on Ucheck))
    (Q : Fin N → (U → U)) {i : Fin N} {u : U} (hu : u ∈ Ucheck i) :
    nModeCdm N Ucheck Q u = Q i u := by
  classical
  rw [nModeCdm_def]
  split_ifs with hex
  · congr 1
    by_contra hne
    exact (hdisj hne).notMem_of_mem_left hex.choose_spec hu
  · exact absurd ⟨i, hu⟩ hex

/-- When `u` lies outside `⋃ i, Ucheck i`, `nModeCdm` leaves `u` unchanged. -/
@[simp]
theorem nModeCdm_of_forall_notMem {N : ℕ} {Ucheck : Fin N → Set U} (Q : Fin N → (U → U))
    {u : U} (hu : ∀ i : Fin N, u ∉ Ucheck i) :
    nModeCdm N Ucheck Q u = u := by
  classical
  have hnex : ¬ ∃ i : Fin N, u ∈ Ucheck i := fun ⟨i, hi⟩ ↦ hu i hi
  rw [nModeCdm_def, dite_eq_right fun hex ↦ False.elim (hnex hex)]

end CdmMaps

/-- Internally acting `N`-mode affine conditional CDM on a real inner product space `U`, with
pairwise disjoint convex active regions `region i`, affine maps `offset i + linearPart i u`, and
pairwise graph Hausdorff separation `≥ sep > 0`. -/
@[ext]
structure NModeAffineCdm (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (N : ℕ) where
  /-- Active convex domain `region i ⊆ U` for each degradation mode `i : Fin N`. -/
  region : Fin N → Set U
  /-- Affine translation offset `p_i` for mode `i`. -/
  offset : Fin N → U
  /-- Linear operator `P_i : U →L[ℝ] U` for mode `i`. -/
  linearPart : Fin N → (U →L[ℝ] U)
  /-- Minimum pairwise Hausdorff distance `δ > 0` between mode graphs. -/
  sep : ℝ
  /-- Strict positivity of the Hausdorff separation `δ > 0`. -/
  sep_pos : 0 < sep
  /-- Convexity of each active mode region. -/
  convex_region : ∀ i : Fin N, Convex ℝ (region i)
  /-- Pairwise disjointness of the active mode regions. -/
  pairwise_disjoint : Pairwise (Disjoint on region)
  /-- Pairwise graph Hausdorff separation `d_H(graph(Q_i), graph(Q_j)) ≥ sep` for `i ≠ j`. -/
  hausdorff_sep : ∀ i j : Fin N, i ≠ j →
    sep ≤ Metric.hausdorffDist
      (Set.image (fun u ↦ (u, offset i + linearPart i u)) (region i))
      (Set.image (fun u ↦ (u, offset j + linearPart j u)) (region j))

section

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ}

/-- Mode-`i` affine map `u ↦ p_i + P_i u` of an `NModeAffineCdm`. -/
def NModeAffineCdm.affineMap (cdm : NModeAffineCdm U N) (i : Fin N) (u : U) : U :=
  cdm.offset i + cdm.linearPart i u

/-- Definitional unfolding of `NModeAffineCdm.affineMap`. -/
theorem NModeAffineCdm.affineMap_def (cdm : NModeAffineCdm U N) (i : Fin N) (u : U) :
    cdm.affineMap i u = cdm.offset i + cdm.linearPart i u := by
  rfl

/-- Global conditional evaluation of an `NModeAffineCdm`. -/
noncomputable def NModeAffineCdm.eval (cdm : NModeAffineCdm U N) (u : U) : U :=
  nModeCdm N cdm.region cdm.affineMap u

/-- Definitional unfolding of `NModeAffineCdm.eval`. -/
theorem NModeAffineCdm.eval_def (cdm : NModeAffineCdm U N) (u : U) :
    cdm.eval u = nModeCdm N cdm.region cdm.affineMap u := by
  rfl

/-- On `cdm.region i`, `cdm.eval u` equals `cdm.affineMap i u`. -/
theorem NModeAffineCdm.eval_of_mem (cdm : NModeAffineCdm U N) {i : Fin N} {u : U}
    (hu : u ∈ cdm.region i) :
    cdm.eval u = cdm.affineMap i u :=
  nModeCdm_of_mem cdm.pairwise_disjoint cdm.affineMap hu

/-- Outside all active regions, `cdm.eval u = u`. -/
@[simp]
theorem NModeAffineCdm.eval_of_forall_notMem (cdm : NModeAffineCdm U N) {u : U}
    (hu : ∀ i : Fin N, u ∉ cdm.region i) :
    cdm.eval u = u :=
  nModeCdm_of_forall_notMem cdm.affineMap hu

end

/-! ### Hausdorff distance via closed thickenings -/

/-- For nonempty bounded subsets `A, B` of a pseudometric space, `Metric.hausdorffDist A B` equals
`sInf {ρ ≥ 0 | A ⊆ Metric.cthickening ρ B ∧ B ⊆ Metric.cthickening ρ A}`. -/
theorem hausdorffDist_eq_thickening_sInf {M : Type*} [PseudoMetricSpace M] {A B : Set M}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      sInf {ρ : ℝ | 0 ≤ ρ ∧ A ⊆ cthickening ρ B ∧ B ⊆ cthickening ρ A} := by
  set S : Set ℝ := {ρ : ℝ | 0 ≤ ρ ∧ A ⊆ cthickening ρ B ∧ B ⊆ cthickening ρ A}
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have hne_top_AB : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd
  have hne_top_BA : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hAne hBbdd hAbdd
  have hd_mem : Metric.hausdorffDist A B ∈ S := by
    refine ⟨Metric.hausdorffDist_nonneg, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [TauCeti.mem_cthickening_iff_infDist_le hBne Metric.hausdorffDist_nonneg]
      exact Metric.infDist_le_hausdorffDist_of_mem ha hne_top_AB
    · rw [TauCeti.mem_cthickening_iff_infDist_le hAne Metric.hausdorffDist_nonneg,
        Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hb hne_top_BA
  refine le_antisymm ?_ (csInf_le hS_bdd hd_mem)
  refine le_csInf ⟨Metric.hausdorffDist A B, hd_mem⟩ fun ρ ⟨hρ, hAB, hBA⟩ ↦ ?_
  exact Metric.hausdorffDist_le_of_infDist hρ
    (fun a ha ↦ (TauCeti.mem_cthickening_iff_infDist_le hBne hρ).mp (hAB ha))
    (fun b hb ↦ (TauCeti.mem_cthickening_iff_infDist_le hAne hρ).mp (hBA hb))

end ControlDynamics

end Papers.arxiv_2310_15132
