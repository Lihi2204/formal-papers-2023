module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shira Zerbib, "Bounds on piercing and
   line-piercing numbers in families of convex sets in the plane", arXiv:2303.16240,
   https://arxiv.org/abs/2303.16240, DOI: https://doi.org/10.1016/j.disc.2023.113787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16240/README.md.
-/

public import PaperLib.Geometry.Convex.Piercing.Gallai
public import PaperLib.Geometry.Convex.Piercing.LinePullback
public import Papers.arxiv_2303_16240.LinePiercing

import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Piercing Bounds via Pairwise Intersections in Planar Convex Families

This module completes the formalization of Shira Zerbib's paper *Bounds on piercing and
line-piercing numbers in families of convex sets in the plane* (`arXiv:2303.16240`), proving the
main point-piercing bound for planar compact convex families with no isolated sets in terms of the
matching numbers of $\mathcal{F}$ and its pairwise-intersection family $\mathcal{F}'$, together
with the introductory combinatorial and Radon–Helly reductions and external interval and
separated `$d$-interval` bounds, all proved under standard Lean axioms.

## Main declarations

- **Gallai interval bound, projection line-piercing, and Tardos–Kaiser `$d$-interval` bounds**:
  `Papers.arxiv_2303_16240.gallai_compact_intervals`,
  `Papers.arxiv_2303_16240.natPiercingNumber_gallai_compact_intervals`,
  `Papers.arxiv_2303_16240.isPiercedByLines_plane_of_gallai`,
  `Papers.arxiv_2303_16240.isPiercedByLines_convexBody_plane_of_gallai`,
  `Papers.arxiv_2303_16240.tardos_kaiser_separated_dIntervals`,
  `Papers.arxiv_2303_16240.natPiercingNumber_tardos_kaiser_separated_dIntervals`,
  `Papers.arxiv_2303_16240.not_piercingNumber_le_singleton_empty_dInterval`.
- **Main planar point-piercing bound via pairwise intersections**:
  `Papers.arxiv_2303_16240.piercingNumber_le_of_pairwiseIntersections`,
  `Papers.arxiv_2303_16240.natPiercingNumber_le_of_pairwiseIntersections`,
  `Papers.arxiv_2303_16240.piercingNumber_le_of_pairwiseIntersections_of_two_le`,
  `Papers.arxiv_2303_16240.natPiercingNumber_le_of_pairwiseIntersections_of_two_le`,
  `Papers.arxiv_2303_16240.piercingNumber_le_of_pairwiseIntersections_of_lt_two`,
  `Papers.arxiv_2303_16240.piercingNumber_le_of_pairwiseIntersections_one`,
  `Papers.arxiv_2303_16240.piercingNumber_le_of_allNonemptyIntersections`,
  `Papers.arxiv_2303_16240.piercingNumber_le_of_rawPairwiseIntersections`,
  `Papers.arxiv_2303_16240.piercingNumber_convexBody_le_of_pairwiseIntersections`.
- **Introductory combinatorial and Radon–Helly propositions**:
  `Papers.arxiv_2303_16240.matchingNumber_eq_add_one_of_isIsolatedIn`,
  `Papers.arxiv_2303_16240.piercingNumber_eq_add_one_of_isIsolatedIn`,
  `Papers.arxiv_2303_16240.natPiercingNumber_eq_add_one_of_isIsolatedIn`,
  `Papers.arxiv_2303_16240.hasPQProperty_three_three_of_pairwiseIntersections`,
  `Papers.arxiv_2303_16240.hasPQProperty_two_two_and_pairwiseIntersections_iff_three_three`,
  `Papers.arxiv_2303_16240.planar_helly_of_pairwiseIntersections`,
  `Papers.arxiv_2303_16240.hasPQProperty_three_of_choose_two`,
  `Papers.arxiv_2303_16240.exists_hasPQProperty_three_choose_two`,
  `Papers.arxiv_2303_16240.hasPQProperty_four_of_pairwiseIntersections`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.16240`):

- `\label{main}` (lines 204–206, proof Section 3 lines 353–363):
  `piercingNumber_le_of_pairwiseIntersections`, `natPiercingNumber_le_of_pairwiseIntersections`,
  `piercingNumber_le_of_pairwiseIntersections_of_two_le`,
  `natPiercingNumber_le_of_pairwiseIntersections_of_two_le`,
  `piercingNumber_le_of_pairwiseIntersections_of_lt_two`,
  `piercingNumber_le_of_pairwiseIntersections_one`,
  `piercingNumber_le_of_allNonemptyIntersections`,
  `piercingNumber_le_of_rawPairwiseIntersections`,
  `piercingNumber_convexBody_le_of_pairwiseIntersections`.
- Isolated-set additive decomposition remark (line 208):
  `matchingNumber_eq_add_one_of_isIsolatedIn`, `piercingNumber_eq_add_one_of_isIsolatedIn`,
  `natPiercingNumber_eq_add_one_of_isIsolatedIn`.
- Radon `(3, 3)` equivalence and planar Helly consequence at `p = r = 1` (line 210):
  `hasPQProperty_three_three_of_pairwiseIntersections`,
  `hasPQProperty_two_two_and_pairwiseIntersections_iff_three_three`,
  `planar_helly_of_pairwiseIntersections`.
- Implication to `(t, 3)` property for `r + 1 ≤ t.choose 2` when `p = 1` (line 212):
  `hasPQProperty_three_of_choose_two`, `exists_hasPQProperty_three_choose_two`.
- Implication to `(2 * r + p + 1, 4)` property (line 215):
  `hasPQProperty_four_of_pairwiseIntersections`.
- Projection onto a line + Gallai gives `p` piercing lines (line 227):
  `isPiercedByLines_plane_of_gallai`, `isPiercedByLines_convexBody_plane_of_gallai`.
- `\label{gallai}` (lines 269–271):
  `gallai_compact_intervals`, `natPiercingNumber_gallai_compact_intervals`.
- `\label{dintervals}` (lines 276–280):
  `tardos_kaiser_separated_dIntervals`, `natPiercingNumber_tardos_kaiser_separated_dIntervals`,
  `not_piercingNumber_le_singleton_empty_dInterval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16240

open SetFamily
open scoped Affine

/-! ### 1. Gallai's interval theorem, projection line-piercing, and Tardos–Kaiser $d$-intervals -/

section ExternalIntervalBounds

/-- **Gallai's theorem for compact real intervals**: every finite family `ℱ` of nonempty compact
intervals in `ℝ` satisfying the `(p + 1, 2)` property has extended piercing number at most `p`. -/
theorem gallai_compact_intervals {p : ℕ} {ℱ : Finset (Set ℝ)}
    (hint : ∀ I ∈ ℱ, IsCompactInterval I) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    piercingNumber ℱ ≤ (p : ℕ) :=
  piercingNumber_le_of_isCompactInterval hint hpq

/-- Natural-valued form of Gallai's `(p + 1, 2)` piercing bound for nonempty compact real
intervals. -/
theorem natPiercingNumber_gallai_compact_intervals {p : ℕ} {ℱ : Finset (Set ℝ)}
    (hint : ∀ I ∈ ℱ, IsCompactInterval I) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    natPiercingNumber ℱ ≤ p :=
  natPiercingNumber_le_of_isCompactInterval hint hpq

/-- Projecting onto a line and applying Gallai's interval theorem pierces any finite family `ℱ` of
nonempty compact convex subsets of `EuclideanSpace ℝ (Fin 2)` with the `(p + 1, 2)` property by `p`
affine lines. -/
theorem isPiercedByLines_plane_of_gallai {p : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    IsPiercedByLines ℱ p :=
  isPiercedByLines_of_hasPQProperty_plane hcomp hconv hne hpq

/-- Unconditional `ConvexBody` form of planar `p`-line piercing via linear projection and Gallai's
interval theorem. -/
theorem isPiercedByLines_convexBody_plane_of_gallai {p : ℕ}
    {ℱ : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hpq : HasPQProperty (p + 1) 2 (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩)) :
    IsPiercedByLines (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩) p := by
  refine isPiercedByLines_of_hasPQProperty_plane ?_ ?_ ?_ hpq
  · intro S hS; obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS; exact K.isCompact
  · intro S hS; obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS; exact K.convex
  · intro S hS; obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS; exact K.nonempty

/-- **Tardos–Kaiser transversal bound for separated `$d$-intervals`** (`ℕ∞` form): for `2 ≤ d`,
every finite family `ℱ` of nonempty separated `d`-intervals on `Fin d × ℝ` satisfying the
`(p + 1, 2)` property has extended piercing number at most `(d^2 - d) * p`. -/
theorem tardos_kaiser_separated_dIntervals {d p : ℕ} (hd : 2 ≤ d)
    {ℱ : Finset (Set (Fin d × ℝ))}
    (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S) (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    piercingNumber ℱ ≤ (((d ^ 2 - d) * p : ℕ) : ℕ∞) :=
  piercingNumber_le_of_isSeparatedDInterval hd hdint hne hpq

/-- **Tardos–Kaiser transversal bound for separated `$d$-intervals`** (`ℕ` form): for `2 ≤ d`,
every finite family `ℱ` of nonempty separated `d`-intervals on `Fin d × ℝ` satisfying the
`(p + 1, 2)` property satisfies `natPiercingNumber ℱ ≤ (d^2 - d) * p`. -/
theorem natPiercingNumber_tardos_kaiser_separated_dIntervals {d p : ℕ} (hd : 2 ≤ d)
    {ℱ : Finset (Set (Fin d × ℝ))}
    (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S) (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    natPiercingNumber ℱ ≤ (d ^ 2 - d) * p :=
  natPiercingNumber_le_of_isSeparatedDInterval hd hdint hne hpq

/-- Boundary sharpness of member nonemptiness on separated `d`-intervals: for every `d : ℕ`
(including all `2 ≤ d`) and every `1 ≤ p`, the singleton family `{∅}` on `Fin d × ℝ` consists of
separated `d`-intervals and satisfies the `(p + 1, 2)` property, yet fails the piercing bound
`piercingNumber {∅} ≤ (d^2 - d) * p` since `piercingNumber {∅} = ⊤`. -/
theorem not_piercingNumber_le_singleton_empty_dInterval (d : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (∀ S ∈ ({∅} : Finset (Set (Fin d × ℝ))), IsSeparatedDInterval d S) ∧
      HasPQProperty (p + 1) 2 ({∅} : Finset (Set (Fin d × ℝ))) ∧
      ¬ piercingNumber ({∅} : Finset (Set (Fin d × ℝ))) ≤ (((d ^ 2 - d) * p : ℕ) : ℕ∞) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS; rw [Finset.mem_singleton.mp hS]; exact isSeparatedDInterval_empty d
  · refine hasPQProperty_of_card_lt ?_
    rw [Finset.card_singleton]; exact Nat.succ_lt_succ hp
  · rw [piercingNumber_eq_top_iff.mpr (Finset.mem_singleton_self ∅), top_le_iff]
    exact ENat.natCast_ne_top ((d ^ 2 - d) * p)

end ExternalIntervalBounds

/-! ### 2. Main planar point-piercing theorem via pairwise intersections -/

section MainPlanarPiercingTheorem

/-- **Planar point-piercing bound via pairwise intersections**: let `ℱ` be a finite family of
compact convex sets in `EuclideanSpace ℝ (Fin 2)` with no isolated sets. If `ℱ` satisfies the
`(p + 1, 2)` property and `pairwiseIntersections ℱ` satisfies the `(r + 1, 2)` property, then
`piercingNumber ℱ ≤ ((r / 2)^2 + r / 2) * p` when `2 ≤ r`, and `piercingNumber ℱ ≤ p` otherwise. -/
theorem piercingNumber_le_of_pairwiseIntersections {p r : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    piercingNumber ℱ ≤
      if 2 ≤ r then ((((r / 2) ^ 2 + r / 2) * p : ℕ) : ℕ∞) else (p : ℕ) := by
  have hlines : IsPiercedByLines (pairwiseIntersections ℱ) (r / 2 + 1) :=
    isPiercedByLines_div_two_add_one
      (fun _ hT ↦ isCompact_of_mem_pairwiseIntersections hcomp hT)
      (fun _ hT ↦ convex_of_mem_pairwiseIntersections hconv hT)
      (fun _ hT ↦ nonempty_of_mem_pairwiseIntersections hT)
      hrpq
  split_ifs with hr
  · let k : ℕ := r / 2
    have hd : 2 ≤ k + 1 := by omega
    have hbound :=
      piercingNumber_le_of_isPiercedByLines_pairwiseIntersections hd hcomp hconv hiso hpq hlines
    have harith : (k + 1) ^ 2 - (k + 1) = k ^ 2 + k := by
      calc
        (k + 1) ^ 2 - (k + 1) = (k ^ 2 + k) + (k + 1) - (k + 1) := by congr 1; ring
        _ = k ^ 2 + k := Nat.add_sub_cancel _ _
    rwa [harith] at hbound
  · have hk1 : r / 2 + 1 = 1 := by omega
    exact piercingNumber_le_of_isPiercedByLines_pairwiseIntersections_one hcomp hconv hiso hpq
      (hk1 ▸ hlines)

/-- Natural-valued planar point-piercing bound via pairwise intersections for finite families of
compact convex planar sets with no isolated sets. -/
theorem natPiercingNumber_le_of_pairwiseIntersections {p r : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    natPiercingNumber ℱ ≤ if 2 ≤ r then ((r / 2) ^ 2 + r / 2) * p else p := by
  have hle := piercingNumber_le_of_pairwiseIntersections hcomp hconv hiso hpq hrpq
  rw [← coe_natPiercingNumber hiso.empty_notMem] at hle
  split_ifs at hle ⊢ with hr <;> exact Nat.cast_le.mp hle

/-- Explicit `2 ≤ r` regime of the planar pairwise-intersection piercing bound (`ℕ∞` codomain):
`piercingNumber ℱ ≤ ((r / 2)^2 + r / 2) * p`. -/
theorem piercingNumber_le_of_pairwiseIntersections_of_two_le {p r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    piercingNumber ℱ ≤ ((((r / 2) ^ 2 + r / 2) * p : ℕ) : ℕ∞) := by
  simpa [hr] using piercingNumber_le_of_pairwiseIntersections hcomp hconv hiso hpq hrpq

/-- Explicit `2 ≤ r` regime of the planar pairwise-intersection piercing bound (`ℕ` codomain):
`natPiercingNumber ℱ ≤ ((r / 2)^2 + r / 2) * p`. -/
theorem natPiercingNumber_le_of_pairwiseIntersections_of_two_le {p r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    natPiercingNumber ℱ ≤ ((r / 2) ^ 2 + r / 2) * p := by
  simpa [hr] using natPiercingNumber_le_of_pairwiseIntersections hcomp hconv hiso hpq hrpq

/-- Explicit `r < 2` regime (`r = 0` or `r = 1`) of the planar pairwise-intersection piercing
bound: `piercingNumber ℱ ≤ p`. -/
theorem piercingNumber_le_of_pairwiseIntersections_of_lt_two {p r : ℕ} (hr : r < 2)
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    piercingNumber ℱ ≤ (p : ℕ) := by
  have hnle : ¬ 2 ≤ r := not_le_of_gt hr
  simpa [hnle] using piercingNumber_le_of_pairwiseIntersections hcomp hconv hiso hpq hrpq

/-- Specialization of the planar pairwise-intersection piercing bound to `r = 1` (`(2, 2)` property
on `pairwiseIntersections ℱ`): `piercingNumber ℱ ≤ p`. -/
theorem piercingNumber_le_of_pairwiseIntersections_one {p : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty 2 2 (pairwiseIntersections ℱ)) :
    piercingNumber ℱ ≤ (p : ℕ) :=
  piercingNumber_le_of_pairwiseIntersections_of_lt_two (r := 1) (by decide)
    hcomp hconv hiso hpq hrpq

/-- Variant of the planar pairwise-intersection piercing bound phrased on `allNonemptyIntersections`
(allowing self-intersections `S ∩ S` alongside distinct pairs `S ∩ S'`). -/
theorem piercingNumber_le_of_allNonemptyIntersections {p r : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (allNonemptyIntersections ℱ)) :
    piercingNumber ℱ ≤
      if 2 ≤ r then ((((r / 2) ^ 2 + r / 2) * p : ℕ) : ℕ∞) else (p : ℕ) :=
  piercingNumber_le_of_pairwiseIntersections hcomp hconv hiso hpq
    ((hasPQProperty_succ_two_pairwiseIntersections_iff_allNonemptyIntersections hiso).mpr hrpq)

/-- Literal raw-product pairwise-intersection form of the planar point-piercing bound, phrased
directly on `(ℱ ×ˢ ℱ).image fun q ↦ q.1 ∩ q.2` (`{S ∩ S' | S, S' ∈ ℱ}`). -/
theorem piercingNumber_le_of_rawPairwiseIntersections
    [DecidableEq (Set (EuclideanSpace ℝ (Fin 2)))] {p r : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S) (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hiso : HasNoIsolatedSets ℱ) (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 ((ℱ ×ˢ ℱ).image fun q ↦ q.1 ∩ q.2)) :
    piercingNumber ℱ ≤
      if 2 ≤ r then ((((r / 2) ^ 2 + r / 2) * p : ℕ) : ℕ∞) else (p : ℕ) := by
  refine piercingNumber_le_of_allNonemptyIntersections hcomp hconv hiso hpq
    (hrpq.mono_family fun T hT ↦ ?_)
  obtain ⟨S, hS, S', hS', -, rfl⟩ := mem_allNonemptyIntersections_iff.mp hT
  exact Finset.mem_image.mpr ⟨(S, S'), Finset.mem_product.mpr ⟨hS, hS'⟩, rfl⟩

/-- `ConvexBody` specialization of the planar pairwise-intersection point-piercing bound: for any
finite family `ℱ` of planar convex bodies whose underlying sets `ℱ_set` have no isolated sets, if
`ℱ_set` satisfies the `(p + 1, 2)` property and `pairwiseIntersections ℱ_set` satisfies the
`(r + 1, 2)` property, then `piercingNumber ℱ_set ≤ ((r / 2)^2 + r / 2) * p` when `2 ≤ r`, and
`piercingNumber ℱ_set ≤ p` otherwise. -/
theorem piercingNumber_convexBody_le_of_pairwiseIntersections {p r : ℕ}
    {ℱ : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))}
    (hiso : HasNoIsolatedSets (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩))
    (hpq : HasPQProperty (p + 1) 2 (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩))
    (hrpq : HasPQProperty (r + 1) 2
      (pairwiseIntersections (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩))) :
    piercingNumber (ℱ.map ⟨SetLike.coe, SetLike.coe_injective⟩) ≤
      if 2 ≤ r then ((((r / 2) ^ 2 + r / 2) * p : ℕ) : ℕ∞) else (p : ℕ) := by
  refine piercingNumber_le_of_pairwiseIntersections ?_ ?_ hiso hpq hrpq
  · intro S hS; obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS; exact K.isCompact
  · intro S hS; obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hS; exact K.convex

end MainPlanarPiercingTheorem

/-! ### 3. Introductory combinatorial and Radon–Helly propositions -/

section IsolatedSetDecomposition

variable {α : Type*} [DecidableEq (Set α)]

/-- Removing an isolated set `S₀` from a finite set family `ℱ` decreases `matchingNumber` by
exactly `1`: `matchingNumber ℱ = matchingNumber (ℱ.erase S₀) + 1`. -/
theorem matchingNumber_eq_add_one_of_isIsolatedIn {ℱ : Finset (Set α)} {S₀ : Set α}
    (hiso : IsIsolatedIn ℱ S₀) :
    matchingNumber ℱ = matchingNumber (ℱ.erase S₀) + 1 := by
  obtain ⟨hS₀_mem, hS₀_disj⟩ := isIsolatedIn_iff.mp hiso
  apply le_antisymm
  · rw [matchingNumber_le_iff]
    intro ℳ hℳ hdisj
    have hsub_erase : ℳ.erase S₀ ⊆ ℱ.erase S₀ := Finset.erase_subset_erase S₀ hℳ
    have hdisj_erase : ((ℳ.erase S₀ : Finset (Set α)) : Set (Set α)).Pairwise Disjoint :=
      hdisj.mono (Finset.coe_subset.mpr (Finset.erase_subset S₀ ℳ))
    have hle_erase : (ℳ.erase S₀).card ≤ matchingNumber (ℱ.erase S₀) :=
      card_le_matchingNumber_of_pairwiseDisjoint hsub_erase hdisj_erase
    by_cases hS₀ℳ : S₀ ∈ ℳ
    · have hcard : (ℳ.erase S₀).card + 1 = ℳ.card := Finset.card_erase_add_one hS₀ℳ
      omega
    · rw [Finset.erase_eq_of_notMem hS₀ℳ] at hle_erase
      omega
  · obtain ⟨ℳ₁, hℳ₁_sub, hℳ₁_disj, hℳ₁_card⟩ :=
      exists_pairwiseDisjoint_card_eq_matchingNumber (ℱ.erase S₀)
    have hS₀_notMem : S₀ ∉ ℳ₁ := fun hm ↦ (Finset.mem_erase.mp (hℳ₁_sub hm)).1 rfl
    have hins_sub : insert S₀ ℳ₁ ⊆ ℱ :=
      Finset.insert_subset hS₀_mem (hℳ₁_sub.trans (Finset.erase_subset S₀ ℱ))
    have hins_disj : ((insert S₀ ℳ₁ : Finset (Set α)) : Set (Set α)).Pairwise Disjoint := by
      rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
      refine ⟨hℳ₁_disj, fun S hS _ ↦ ?_⟩
      obtain ⟨hS_ne, hS_ℱ⟩ := Finset.mem_erase.mp (hℳ₁_sub hS)
      exact hS₀_disj S hS_ℱ hS_ne
    have hle := card_le_matchingNumber_of_pairwiseDisjoint hins_sub hins_disj
    rwa [Finset.card_insert_of_notMem hS₀_notMem, hℳ₁_card] at hle

/-- Removing a nonempty isolated set `S₀` from a finite set family `ℱ` decreases `piercingNumber`
by `1`: `piercingNumber ℱ = piercingNumber (ℱ.erase S₀) + 1`. -/
theorem piercingNumber_eq_add_one_of_isIsolatedIn {ℱ : Finset (Set α)} {S₀ : Set α}
    (hiso : IsIsolatedIn ℱ S₀) (hne : S₀.Nonempty) :
    piercingNumber ℱ = piercingNumber (ℱ.erase S₀) + 1 := by
  classical
  obtain ⟨hS₀_mem, hS₀_disj⟩ := isIsolatedIn_iff.mp hiso
  by_cases hemp₁ : ∅ ∈ ℱ.erase S₀
  · have hemp : ∅ ∈ ℱ := Finset.mem_of_mem_erase hemp₁
    rw [piercingNumber_eq_top_iff.mpr hemp, piercingNumber_eq_top_iff.mpr hemp₁]; rfl
  · have hemp : ∅ ∉ ℱ := fun h0 ↦ hemp₁ (Finset.mem_erase.mpr ⟨hne.ne_empty.symm, h0⟩)
    apply le_antisymm
    · obtain ⟨C₁, -, hC₁_card, hC₁_hit⟩ :=
        isPiercedByPoints_iff.mp (isPiercedByPoints_natPiercingNumber hemp₁)
      obtain ⟨x₀, hx₀⟩ := hne
      rw [← coe_natPiercingNumber hemp₁]
      change piercingNumber ℱ ≤ ((natPiercingNumber (ℱ.erase S₀) + 1 : ℕ) : ℕ∞)
      rw [piercingNumber_le_natCast_iff]
      refine ⟨insert x₀ C₁, (Finset.card_insert_le x₀ C₁).trans (by omega), fun F hF ↦ ?_⟩
      by_cases hFS₀ : F = S₀
      · subst hFS₀; exact ⟨x₀, hx₀, Finset.mem_coe.mpr (Finset.mem_insert_self x₀ C₁)⟩
      · obtain ⟨y, hyF, hyC₁⟩ := hC₁_hit F (Finset.mem_erase.mpr ⟨hFS₀, hF⟩)
        exact ⟨y, hyF, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hyC₁))⟩
    · obtain ⟨C, -, hC_card, hC_hit⟩ :=
        isPiercedByPoints_iff.mp (isPiercedByPoints_natPiercingNumber hemp)
      obtain ⟨x₀, hx₀S, hx₀C⟩ := hC_hit S₀ hS₀_mem
      let C₁ : Finset α := C.erase x₀
      have hhit₁ : ∀ F ∈ ℱ.erase S₀, (F ∩ (C₁ : Set α)).Nonempty := by
        intro F hF
        obtain ⟨hF_ne, hF_ℱ⟩ := Finset.mem_erase.mp hF
        obtain ⟨y, hyF, hyC⟩ := hC_hit F hF_ℱ
        have hy_ne : y ≠ x₀ := fun hEq ↦
          Set.disjoint_left.mp (hS₀_disj F hF_ℱ hF_ne) hx₀S (hEq ▸ hyF)
        exact ⟨y, hyF, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_coe.mp hyC⟩)⟩
      have hle₁ : piercingNumber (ℱ.erase S₀) ≤ (C₁.card : ℕ∞) :=
        piercingNumber_le_natCast_iff.mpr ⟨C₁, le_rfl, hhit₁⟩
      have hcard_eq : C₁.card + 1 = natPiercingNumber ℱ :=
        (Finset.card_erase_add_one (Finset.mem_coe.mp hx₀C)).trans hC_card
      calc
        piercingNumber (ℱ.erase S₀) + 1 ≤ (C₁.card : ℕ∞) + 1 := add_le_add_left hle₁ 1
        _ = ((C₁.card + 1 : ℕ) : ℕ∞) := rfl
        _ = (natPiercingNumber ℱ : ℕ∞) := by rw [hcard_eq]
        _ = piercingNumber ℱ := coe_natPiercingNumber hemp

/-- Natural-valued isolated-set additive decomposition for families excluding `∅`:
`natPiercingNumber ℱ = natPiercingNumber (ℱ.erase S₀) + 1`. -/
theorem natPiercingNumber_eq_add_one_of_isIsolatedIn {ℱ : Finset (Set α)} {S₀ : Set α}
    (hiso : IsIsolatedIn ℱ S₀) (hemp : ∅ ∉ ℱ) :
    natPiercingNumber ℱ = natPiercingNumber (ℱ.erase S₀) + 1 := by
  have hS₀_mem : S₀ ∈ ℱ := (isIsolatedIn_iff.mp hiso).1
  have hne : S₀.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hemp (h0 ▸ hS₀_mem)
  have hemp₁ : ∅ ∉ ℱ.erase S₀ := fun h0 ↦ hemp (Finset.mem_of_mem_erase h0)
  have hEq := piercingNumber_eq_add_one_of_isIsolatedIn hiso hne
  rw [← coe_natPiercingNumber hemp, ← coe_natPiercingNumber hemp₁] at hEq
  exact Nat.cast_injective (R := ℕ∞) hEq

end IsolatedSetDecomposition

section RadonHellyAndHigherPQ

/-- For any finite set family `ℱ`, if both `ℱ` and `pairwiseIntersections ℱ` satisfy the `(2, 2)`
property, then `ℱ` satisfies the `(3, 3)` property. -/
theorem hasPQProperty_three_three_of_pairwiseIntersections {α : Type*} {ℱ : Finset (Set α)}
    (hpq : HasPQProperty 2 2 ℱ) (hrpq : HasPQProperty 2 2 (pairwiseIntersections ℱ)) :
    HasPQProperty 3 3 ℱ := by
  classical
  rw [hasPQProperty_iff]; intro 𝒢 h𝒢 hcard
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hcard
  have hA_ℱ : A ∈ ℱ := h𝒢 (by simp)
  have hB_ℱ : B ∈ ℱ := h𝒢 (by simp)
  have hC_ℱ : C ∈ ℱ := h𝒢 (by simp)
  have hinter2 : ∀ {X Y : Set α}, X ∈ ℱ → Y ∈ ℱ → X ≠ Y → (X ∩ Y).Nonempty := by
    intro X Y hX hY hXY
    have hsub : ({X, Y} : Finset (Set α)) ⊆ ℱ := by
      intro Z hZ; rcases Finset.mem_insert.mp hZ with rfl | hZY
      · exact hX
      · exact (Finset.mem_singleton.mp hZY) ▸ hY
    obtain ⟨ℋ, hℋ, hℋcard, hne⟩ := hasPQProperty_iff.mp hpq {X, Y} hsub (Finset.card_pair hXY)
    have hEq : ℋ = {X, Y} :=
      Finset.eq_of_subset_of_card_le hℋ (by rw [hℋcard, Finset.card_pair hXY])
    subst hEq; simpa using hne
  have hAB_ne : (A ∩ B).Nonempty := hinter2 hA_ℱ hB_ℱ hAB
  have hBC_ne : (B ∩ C).Nonempty := hinter2 hB_ℱ hC_ℱ hBC
  have hI₁_mem : A ∩ B ∈ pairwiseIntersections ℱ :=
    mem_pairwiseIntersections_iff.mpr ⟨A, hA_ℱ, B, hB_ℱ, hAB, hAB_ne, rfl⟩
  have hI₂_mem : B ∩ C ∈ pairwiseIntersections ℱ :=
    mem_pairwiseIntersections_iff.mpr ⟨B, hB_ℱ, C, hC_ℱ, hBC, hBC_ne, rfl⟩
  refine ⟨{A, B, C}, Finset.Subset.rfl, Finset.card_eq_three.mpr ⟨A, B, C, hAB, hAC, hBC, rfl⟩, ?_⟩
  by_cases hEq : A ∩ B = B ∩ C
  · obtain ⟨x, hxAB⟩ := hAB_ne
    have hxBC : x ∈ B ∩ C := hEq ▸ hxAB
    exact ⟨x, by simp [hxAB.1, hxAB.2, hxBC.2]⟩
  · have hsub_pair : ({A ∩ B, B ∩ C} : Finset (Set α)) ⊆ pairwiseIntersections ℱ := by
      intro T hT; rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact hI₁_mem
      · exact (Finset.mem_singleton.mp hT') ▸ hI₂_mem
    obtain ⟨ℋ, hℋ, hℋcard, hne⟩ :=
      hasPQProperty_iff.mp hrpq {A ∩ B, B ∩ C} hsub_pair (Finset.card_pair hEq)
    have hℋ_eq : ℋ = {A ∩ B, B ∩ C} :=
      Finset.eq_of_subset_of_card_le hℋ (by rw [hℋcard, Finset.card_pair hEq])
    subst hℋ_eq; obtain ⟨x, hx⟩ := hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.sInter_insert, Set.sInter_singleton,
      Set.mem_inter_iff] at hx
    exact ⟨x, by simp [hx.1.1, hx.1.2, hx.2.2]⟩

/-- Four-set Radon intersection lemma in the plane: if `𝒰` is a `4`-element family of convex sets
in `EuclideanSpace ℝ (Fin 2)` whose every `3`-element subfamily has nonempty intersection, then
`⋂₀ 𝒰` is nonempty (proved directly from `Convex.radon_partition`). -/
private lemma nonempty_sInter_of_card_eq_four_of_radon
    {𝒰 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcard4 : 𝒰.card = 4) (hconv : ∀ S ∈ 𝒰, Convex ℝ S)
    (h3 : ∀ ℋ ⊆ 𝒰, ℋ.card = 3 → (⋂₀ (ℋ : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty) :
    (⋂₀ (𝒰 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  classical
  have herase : ∀ X : 𝒰,
      (⋂₀ ((𝒰.erase X.1 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
        Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := fun X ↦ by
    have h1 := Finset.card_erase_add_one X.2
    exact h3 (𝒰.erase X.1) (Finset.erase_subset X.1 𝒰) (by omega)
  choose a ha using herase
  have hnot_ind : ¬ AffineIndependent ℝ a := by
    intro hind
    have hle1 : Fintype.card 𝒰 ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range a)) + 1 :=
      hind.card_le_finrank_succ
    have hle2 : Module.finrank ℝ (vectorSpan ℝ (Set.range a)) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hcard_coe : Fintype.card 𝒰 = 4 := by simp [hcard4]
    omega
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition hnot_ind
  refine ⟨z, fun S hS ↦ ?_⟩
  let X : 𝒰 := ⟨S, hS⟩
  have hsub_compl : ∀ J : Set 𝒰, X ∈ J → convexHull ℝ (a '' Jᶜ) ⊆ S := by
    intro J hXJ
    refine convexHull_min ?_ (hconv S hS)
    rintro w ⟨Y, hYJc, rfl⟩
    have hXY : S ≠ Y.1 := fun hEq ↦ hYJc ((Subtype.ext hEq.symm : Y = X) ▸ hXJ)
    exact ha Y S (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hXY, hS⟩))
  by_cases hXI : X ∈ I
  · exact hsub_compl I hXI hzIc
  · have hzI' : z ∈ convexHull ℝ (a '' (Iᶜ)ᶜ) := by rwa [compl_compl]
    exact hsub_compl Iᶜ hXI hzI'

/-- **Radon `(3, 3)` equivalence in the plane**: for any finite family `ℱ` of at least `3` convex
sets in `EuclideanSpace ℝ (Fin 2)`, `ℱ` and `pairwiseIntersections ℱ` both satisfy the `(2, 2)`
property if and only if `ℱ` satisfies the `(3, 3)` property. -/
theorem hasPQProperty_two_two_and_pairwiseIntersections_iff_three_three
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcard : 3 ≤ ℱ.card) (hconv : ∀ S ∈ ℱ, Convex ℝ S) :
    (HasPQProperty 2 2 ℱ ∧ HasPQProperty 2 2 (pairwiseIntersections ℱ)) ↔
      HasPQProperty 3 3 ℱ := by
  classical
  refine ⟨fun ⟨hpq, hrpq⟩ ↦ hasPQProperty_three_three_of_pairwiseIntersections hpq hrpq,
    fun h33 ↦ ?_⟩
  have hle3 : ∀ 𝒢 ⊆ ℱ, 𝒢.card ≤ 3 →
      (⋂₀ (𝒢 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
    intro 𝒢 h𝒢 h𝒢_le
    obtain ⟨𝒥, h𝒢𝒥, h𝒥ℱ, h𝒥card⟩ := Finset.exists_subsuperset_card_eq h𝒢 h𝒢_le hcard
    obtain ⟨ℋ, hℋ𝒥, hℋcard, hne⟩ := hasPQProperty_iff.mp h33 𝒥 h𝒥ℱ h𝒥card
    have hℋ_eq : ℋ = 𝒥 := Finset.eq_of_subset_of_card_le hℋ𝒥 (by omega)
    subst hℋ_eq; exact hne.mono (Set.sInter_mono (Finset.coe_subset.mpr h𝒢𝒥))
  refine ⟨?_, ?_⟩
  · rw [hasPQProperty_iff]; intro 𝒢 h𝒢 h𝒢2
    exact ⟨𝒢, Finset.Subset.rfl, h𝒢2, hle3 𝒢 h𝒢 (by omega)⟩
  · rw [hasPQProperty_iff]; intro 𝒦 h𝒦 h𝒦2
    obtain ⟨I₁, I₂, hI₁₂, rfl⟩ := Finset.card_eq_two.mp h𝒦2
    obtain ⟨A₁, hA₁, B₁, hB₁, -, -, rfl⟩ :=
      mem_pairwiseIntersections_iff.mp (h𝒦 (Finset.mem_insert_self _ _))
    obtain ⟨A₂, hA₂, B₂, hB₂, -, -, rfl⟩ :=
      mem_pairwiseIntersections_iff.mp
        (h𝒦 (Finset.mem_insert_of_mem (Finset.mem_singleton_self I₂)))
    let 𝒰 : Finset (Set (EuclideanSpace ℝ (Fin 2))) := {A₁, B₁, A₂, B₂}
    have h𝒰_sub : 𝒰 ⊆ ℱ := by
      intro S hS; simp only [𝒰, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> assumption
    have h𝒰_card : 𝒰.card ≤ 4 := by
      dsimp only [𝒰]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
    have h𝒰_ne : (⋂₀ (𝒰 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
      rcases lt_or_eq_of_le h𝒰_card with hlt4 | heq4
      · exact hle3 𝒰 h𝒰_sub (by omega)
      · exact nonempty_sInter_of_card_eq_four_of_radon heq4
          (fun S hS ↦ hconv S (h𝒰_sub hS))
          (fun ℋ hℋ hℋ3 ↦ hle3 ℋ (hℋ.trans h𝒰_sub) hℋ3.le)
    obtain ⟨z, hz⟩ := h𝒰_ne
    have hzA₁ : z ∈ A₁ := hz A₁ (by simp [𝒰])
    have hzB₁ : z ∈ B₁ := hz B₁ (by simp [𝒰])
    have hzA₂ : z ∈ A₂ := hz A₂ (by simp [𝒰])
    have hzB₂ : z ∈ B₂ := hz B₂ (by simp [𝒰])
    exact ⟨{A₁ ∩ B₁, A₂ ∩ B₂}, Finset.Subset.rfl, Finset.card_pair hI₁₂,
      z, by simp [hzA₁, hzB₁, hzA₂, hzB₂]⟩

/-- **Planar Helly theorem deduced from the `p = r = 1` case of the main pairwise-intersection
piercing theorem**: every finite family `ℱ` of at least `3` compact convex sets in
`EuclideanSpace ℝ (Fin 2)` satisfying the `(3, 3)` property has exact piercing number `1` and
nonempty total intersection `⋂₀ ℱ`. -/
theorem planar_helly_of_pairwiseIntersections
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcard : 3 ≤ ℱ.card) (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S) (h33 : HasPQProperty 3 3 ℱ) :
    piercingNumber ℱ = 1 ∧ (⋂₀ (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  classical
  obtain ⟨hpq, hrpq⟩ :=
    (hasPQProperty_two_two_and_pairwiseIntersections_iff_three_three hcard hconv).mpr h33
  have hiso : HasNoIsolatedSets ℱ := by
    rw [hasNoIsolatedSets_iff]; intro S hS
    have herase_pos : 0 < (ℱ.erase S).card := by
      have h1 := Finset.card_erase_add_one hS; omega
    obtain ⟨S', hS'_erase⟩ := Finset.card_pos.mp herase_pos
    obtain ⟨hS'_ne, hS'_ℱ⟩ := Finset.mem_erase.mp hS'_erase
    have hsub : ({S, S'} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ := by
      intro T hT; rcases Finset.mem_insert.mp hT with rfl | hTS'
      · exact hS
      · exact (Finset.mem_singleton.mp hTS') ▸ hS'_ℱ
    obtain ⟨ℋ, hℋ, hℋ2, hne⟩ :=
      hasPQProperty_iff.mp hpq {S, S'} hsub (Finset.card_pair hS'_ne.symm)
    have hℋ_eq : ℋ = {S, S'} :=
      Finset.eq_of_subset_of_card_le hℋ (by rw [hℋ2, Finset.card_pair hS'_ne.symm])
    subst hℋ_eq; exact ⟨S', hS'_ℱ, hS'_ne, by simpa using hne⟩
  have hτ_le1 : piercingNumber ℱ ≤ (1 : ℕ) :=
    piercingNumber_le_of_pairwiseIntersections_one (p := 1) hcomp hconv hiso hpq hrpq
  obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (by omega : 0 < ℱ.card)
  have hν_ge1 : (1 : ℕ∞) ≤ piercingNumber ℱ := by
    have h1 : 1 ≤ matchingNumber ℱ := by
      simpa using card_le_matchingNumber_of_pairwiseDisjoint
        (Finset.singleton_subset_iff.mpr hS₀) (by simp)
    exact (Nat.cast_le.mpr h1).trans (coe_matchingNumber_le_piercingNumber ℱ)
  refine ⟨le_antisymm hτ_le1 hν_ge1, ?_⟩
  obtain ⟨C, hC_card, hC_hit⟩ := piercingNumber_le_natCast_iff.mp hτ_le1
  obtain ⟨x₀, -, hx₀C⟩ := hC_hit S₀ hS₀
  refine ⟨x₀, fun S hS ↦ ?_⟩
  obtain ⟨y, hyS, hyC⟩ := hC_hit S hS
  have hyx₀ : y = x₀ :=
    Finset.card_le_one.mp hC_card y (Finset.mem_coe.mp hyC) x₀ (Finset.mem_coe.mp hx₀C)
  exact hyx₀ ▸ hyS

/-- If `ℱ` satisfies the `(2, 2)` property (`p = 1`) and `pairwiseIntersections ℱ` satisfies the
`(r + 1, 2)` property, then `ℱ` satisfies the `(t, 3)` property for every `t` with
`r + 1 ≤ Nat.choose t 2`. -/
theorem hasPQProperty_three_of_choose_two {α : Type*} {r t : ℕ} {ℱ : Finset (Set α)}
    (ht : r + 1 ≤ Nat.choose t 2) (hpq : HasPQProperty 2 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    HasPQProperty t 3 ℱ := by
  classical
  rw [hasPQProperty_iff]; intro 𝒢 h𝒢 h𝒢card
  let P : Finset (Finset (Set α)) := 𝒢.powersetCard 2
  have hP_card : r + 1 ≤ P.card := by rw [Finset.card_powersetCard, h𝒢card]; exact ht
  let f : Finset (Set α) → Set α := fun e ↦ ⋂₀ (e : Set (Set α))
  have hf_mem : ∀ e ∈ P, (f e).Nonempty ∧ f e ∈ pairwiseIntersections ℱ := by
    intro e he
    obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨ℋ, hℋ, hℋ2, hne⟩ := hasPQProperty_iff.mp hpq e (he_sub.trans h𝒢) he_card
    have hℋ_eq : ℋ = e := Finset.eq_of_subset_of_card_le hℋ (by omega)
    subst hℋ_eq; obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp he_card
    have hAB_ne : (A ∩ B).Nonempty := by simpa [f] using hne
    refine ⟨hne, ?_⟩
    have hf_eq : f {A, B} = A ∩ B := by simp [f]
    rw [hf_eq]
    exact mem_pairwiseIntersections_iff.mpr
      ⟨A, h𝒢 (he_sub (by simp)), B, h𝒢 (he_sub (by simp)), hAB, hAB_ne, rfl⟩
  have htriple_of_two_edges :
      ∀ {e₁ e₂ : Finset (Set α)}, e₁ ∈ P → e₂ ∈ P → e₁ ≠ e₂ → (f e₁ ∩ f e₂).Nonempty →
        ∃ ℋ ⊆ 𝒢, ℋ.card = 3 ∧ (⋂₀ (ℋ : Set (Set α))).Nonempty := by
    intro e₁ e₂ he₁ he₂ he₁₂ ⟨x, hx₁, hx₂⟩
    obtain ⟨he₁_sub, he₁_card⟩ := Finset.mem_powersetCard.mp he₁
    obtain ⟨he₂_sub, he₂_card⟩ := Finset.mem_powersetCard.mp he₂
    have hnot_sub : ¬ e₁ ⊆ e₂ := fun hsub ↦
      he₁₂ (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨S₀, hS₀e₁, hS₀_not⟩ := Finset.not_subset.mp hnot_sub
    have hcard_ge3 : 3 ≤ (e₁ ∪ e₂).card := by
      have hins : insert S₀ e₂ ⊆ e₁ ∪ e₂ :=
        Finset.insert_subset (Finset.mem_union_left e₂ hS₀e₁) Finset.subset_union_right
      have hcard_ins : (insert S₀ e₂).card = 3 := by
        rw [Finset.card_insert_of_notMem hS₀_not, he₂_card]
      exact hcard_ins ▸ Finset.card_le_card hins
    obtain ⟨ℋ, hℋ_sub, hℋ_card⟩ := Finset.exists_subset_card_eq hcard_ge3
    refine ⟨ℋ, hℋ_sub.trans (Finset.union_subset he₁_sub he₂_sub), hℋ_card, ⟨x, fun S hS ↦ ?_⟩⟩
    rcases Finset.mem_union.mp (hℋ_sub (Finset.mem_coe.mp hS)) with hSe₁ | hSe₂
    · exact hx₁ S hSe₁
    · exact hx₂ S hSe₂
  by_cases hinj : Set.InjOn f P
  · let ℐ : Finset (Set α) := P.image f
    have hℐ_sub : ℐ ⊆ pairwiseIntersections ℱ := by
      intro T hT; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hT; exact (hf_mem e he).2
    have hℐ_card : r + 1 ≤ ℐ.card := by rwa [Finset.card_image_of_injOn hinj]
    obtain ⟨ℐ₀, hℐ₀_sub, hℐ₀_card⟩ := Finset.exists_subset_card_eq hℐ_card
    obtain ⟨𝒥, h𝒥_sub, h𝒥2, h𝒥_ne⟩ :=
      hasPQProperty_iff.mp hrpq ℐ₀ (hℐ₀_sub.trans hℐ_sub) hℐ₀_card
    obtain ⟨J₁, J₂, hJ₁₂, rfl⟩ := Finset.card_eq_two.mp h𝒥2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp (hℐ₀_sub (h𝒥_sub (Finset.mem_insert_self _ _)))
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp
      (hℐ₀_sub (h𝒥_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self J₂))))
    exact htriple_of_two_edges he₁ he₂ (fun hEq ↦ hJ₁₂ (congrArg f hEq)) (by simpa using h𝒥_ne)
  · change ¬ ∀ e₁ ∈ (P : Set _), ∀ e₂ ∈ (P : Set _), f e₁ = f e₂ → e₁ = e₂ at hinj
    push Not at hinj
    obtain ⟨e₁, he₁, e₂, he₂, hf_eq, he₁₂⟩ := hinj
    obtain ⟨x, hx₁⟩ := (hf_mem e₁ he₁).1
    exact htriple_of_two_edges he₁ he₂ he₁₂ ⟨x, hx₁, hf_eq ▸ hx₁⟩

/-- Existential form: whenever `ℱ` has the `(2, 2)` property and `pairwiseIntersections ℱ` has the
`(r + 1, 2)` property, there exists `t : ℕ` with `r + 1 ≤ Nat.choose t 2` such that `ℱ` has the
`(t, 3)` property. -/
theorem exists_hasPQProperty_three_choose_two {α : Type*} (r : ℕ) {ℱ : Finset (Set α)}
    (hpq : HasPQProperty 2 2 ℱ) (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    ∃ t : ℕ, r + 1 ≤ Nat.choose t 2 ∧ HasPQProperty t 3 ℱ := by
  have hchoose : r + 1 ≤ Nat.choose (r + 2) 2 := by
    have hr2 : r + 2 - 1 = r + 1 := by omega
    rw [Nat.choose_two_right, hr2]
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
    calc
      (r + 1) * 2 = 2 * (r + 1) := mul_comm _ _
      _ ≤ (r + 2) * (r + 1) := Nat.mul_le_mul_right (r + 1) (by omega)
  exact ⟨r + 2, hchoose, hasPQProperty_three_of_choose_two hchoose hpq hrpq⟩

/-- Greedy pair-extraction helper: in any subfamily `𝒯 ⊆ ℱ` of size `2 * r + p + 1`, the
`(p + 1, 2)` property of `ℱ` yields `m` pairwise-disjoint `2`-element intersecting subfamilies of
`𝒯` for every `m ≤ r + 1`. -/
private lemma exists_disjoint_intersecting_pairs {α : Type*}
    {p r : ℕ} {ℱ 𝒯 : Finset (Set α)}
    (hpq : HasPQProperty (p + 1) 2 ℱ) (h𝒯 : 𝒯 ⊆ ℱ) (hcard : 𝒯.card = 2 * r + p + 1) :
    ∀ m ≤ r + 1, ∃ P : Fin m → Finset (Set α),
      (∀ a, P a ⊆ 𝒯) ∧ (∀ a, (P a).card = 2) ∧
      (∀ a, (⋂₀ (P a : Set (Set α))).Nonempty) ∧ Pairwise (Function.onFun Disjoint P) := by
  classical
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨P, hP_sub, hP_card, hP_ne, hP_disj⟩ := ih (by omega)
    let U : Finset (Set α) := Finset.univ.biUnion P
    have hU_sub : U ⊆ 𝒯 := Finset.biUnion_subset.mpr fun a _ ↦ hP_sub a
    have hU_card : U.card = 2 * m := by
      have hpdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P :=
        fun a _ b _ hab ↦ hP_disj hab
      rw [Finset.card_biUnion hpdisj, Finset.sum_congr rfl fun a _ ↦ hP_card a,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hsdiff_ge : p + 1 ≤ (𝒯 \ U).card := by
      rw [Finset.card_sdiff_of_subset hU_sub, hcard, hU_card]; omega
    obtain ⟨𝒢, h𝒢_sub, h𝒢_card⟩ := Finset.exists_subset_card_eq hsdiff_ge
    obtain ⟨Q, hQ_𝒢, hQ_card, hQ_ne⟩ :=
      hasPQProperty_iff.mp hpq 𝒢 ((h𝒢_sub.trans Finset.sdiff_subset).trans h𝒯) h𝒢_card
    have hQ_sdiff : Q ⊆ 𝒯 \ U := hQ_𝒢.trans h𝒢_sub
    have hQ_disj : ∀ a : Fin m, Disjoint (P a) Q := fun a ↦
      Finset.disjoint_left.mpr fun S hSP hSQ ↦
        (Finset.mem_sdiff.mp (hQ_sdiff hSQ)).2
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hSP⟩)
    refine ⟨Fin.snoc P Q, ?_, ?_, ?_, ?_⟩
    · intro a; refine Fin.lastCases ?_ ?_ a
      · simpa using hQ_sdiff.trans Finset.sdiff_subset
      · intro i; simpa using hP_sub i
    · intro a; refine Fin.lastCases ?_ ?_ a
      · simpa using hQ_card
      · intro i; simpa using hP_card i
    · intro a; refine Fin.lastCases ?_ ?_ a
      · simpa using hQ_ne
      · intro i; simpa using hP_ne i
    · intro a b hab; revert hab
      refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
      · exact fun hne ↦ (hne rfl).elim
      · intro j _; dsimp only [Function.onFun]; simpa using (hQ_disj j).symm
      · intro i _; dsimp only [Function.onFun]; simpa using hQ_disj i
      · intro j i hij
        have hij' : i ≠ j := fun hEq ↦ hij (congrArg Fin.castSucc hEq)
        dsimp only [Function.onFun]; simpa using hP_disj hij'

/-- **Greedy `(2r + p + 1, 4)` reduction**: for all `p, r : ℕ`, if `ℱ` satisfies the `(p + 1, 2)`
property and `pairwiseIntersections ℱ` satisfies the `(r + 1, 2)` property, then `ℱ` satisfies the
`(2 * r + p + 1, 4)` property. -/
theorem hasPQProperty_four_of_pairwiseIntersections {α : Type*} {p r : ℕ} {ℱ : Finset (Set α)}
    (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hrpq : HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ)) :
    HasPQProperty (2 * r + p + 1) 4 ℱ := by
  classical
  rw [hasPQProperty_iff]; intro 𝒯 h𝒯 hcard
  obtain ⟨P, hP_sub, hP_card, hP_ne, hP_disj⟩ :=
    exists_disjoint_intersecting_pairs hpq h𝒯 hcard (r + 1) le_rfl
  let I : Fin (r + 1) → Set α := fun a ↦ ⋂₀ (P a : Set (Set α))
  have hI_mem : ∀ a : Fin (r + 1), I a ∈ pairwiseIntersections ℱ := by
    intro a
    obtain ⟨A, B, hAB, hEq⟩ := Finset.card_eq_two.mp (hP_card a)
    have hAB_ne : (A ∩ B).Nonempty := by
      have hne := hP_ne a
      rwa [hEq, Finset.coe_insert, Finset.coe_singleton, Set.sInter_insert,
        Set.sInter_singleton] at hne
    have hI_eq : I a = A ∩ B := by simp [I, hEq]
    rw [hI_eq]
    have hsubℱ : P a ⊆ ℱ := (hP_sub a).trans h𝒯
    exact mem_pairwiseIntersections_iff.mpr
      ⟨A, hsubℱ (hEq ▸ Finset.mem_insert_self A {B}),
       B, hsubℱ (hEq ▸ by simp), hAB, hAB_ne, rfl⟩
  have hquad_of_ne :
      ∀ {a b : Fin (r + 1)}, a ≠ b → (I a ∩ I b).Nonempty →
        ∃ ℋ ⊆ 𝒯, ℋ.card = 4 ∧ (⋂₀ (ℋ : Set (Set α))).Nonempty := by
    intro a b hab ⟨x, hxa, hxb⟩
    refine ⟨P a ∪ P b, Finset.union_subset (hP_sub a) (hP_sub b), ?_, ⟨x, fun S hS ↦ ?_⟩⟩
    · rw [Finset.card_union_of_disjoint (hP_disj hab), hP_card a, hP_card b]
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hS) with hSa | hSb
      · exact hxa S hSa
      · exact hxb S hSb
  by_cases hinj : Function.Injective I
  · let ℐ : Finset (Set α) := Finset.univ.image I
    have hℐ_sub : ℐ ⊆ pairwiseIntersections ℱ := by
      intro T hT; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT; exact hI_mem a
    have hℐ_card : ℐ.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨𝒥, h𝒥_sub, h𝒥2, h𝒥_ne⟩ := hasPQProperty_iff.mp hrpq ℐ hℐ_sub hℐ_card
    obtain ⟨J₁, J₂, hJ₁₂, rfl⟩ := Finset.card_eq_two.mp h𝒥2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (h𝒥_sub (Finset.mem_insert_self _ _))
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp
      (h𝒥_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self J₂)))
    exact hquad_of_ne (fun hEq ↦ hJ₁₂ (congrArg I hEq)) (by simpa using h𝒥_ne)
  · obtain ⟨a, b, hEq, hab⟩ := Function.not_injective_iff.mp hinj
    obtain ⟨x, hxa⟩ := hP_ne a
    exact hquad_of_ne hab ⟨x, hxa, hEq ▸ hxa⟩

end RadonHellyAndHigherPQ

end Papers.arxiv_2303_16240
