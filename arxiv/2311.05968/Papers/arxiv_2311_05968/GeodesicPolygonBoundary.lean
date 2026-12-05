module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import Papers.arxiv_2311_05968.CircleOrder
public import PaperLib.Geometry.Metric.Busemann

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact

/-!
# Piecewise-Geodesic Polygon Boundary Arc-Length and Scale-Invariant Cross-Ratio

Formalizes the piecewise-geodesic boundary arc-length and constant-speed circle rescaling
construction in Subsection 4.1 (lines 913–938) of Charalampos Charitos, Ioannis Papadoperakis,
and Georgios Tsapogas, *Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under
standard Lean axioms.

## Main declarations

- `GeodesicPolygonBoundary`: a simple closed piecewise-geodesic boundary `∂K` decomposed into
  `m ≥ 3` non-degenerate minimizing geodesic sides of positive `ρ`-lengths.
- `GeodesicPolygonBoundary.geoCwArcLen`, `GeodesicPolygonBoundary.geoArcLenAvoiding`,
  `GeodesicPolygonBoundary.geoBoundaryCrossRatio`, `GeodesicPolygonBoundary.geoArcCrossRatioDist`:
  piecewise-geodesic clockwise arc-length, cross-ratio, and directional pseudometric on `∂K`.
- `GeodesicPolygonBoundary.toCircle`: constant-speed rescaling homeomorphism `∂K ≃ₜ CirclePt`.
- `GeodesicPolygonBoundary.geoBoundaryCrossRatio_eq_boundaryCrossRatio` and
  `GeodesicPolygonBoundary.geoArcCrossRatioDist_eq_arcCrossRatioDist`: exact scale-invariance.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 3. Subsection 4.1: Piecewise-Geodesic Boundary Arc-Length and Scale-Invariant Cross-Ratio -/

section GeodesicPolygonBoundarySection

/-- A simple closed piecewise-geodesic polygon boundary `∂K` in `(X, ρ)` decomposed into `m ≥ 3`
non-degenerate minimizing geodesic sides `[v_j, v_{j+1}]` of positive `ρ`-lengths
(Subsection 4.1, lines 913–938 of `arXiv:2311.05968`). -/
structure GeodesicPolygonBoundary (X : Type*) [MetricSpace X] where
  /-- The underlying boundary set `∂K ⊂ X`. -/
  carrier : Set X
  /-- Number of geodesic sides of `∂K`. -/
  numSides : ℕ
  /-- A polygon has at least three sides. -/
  three_le : 3 ≤ numSides
  /-- Cyclic clockwise sequence of vertices `v_0, ..., v_{m-1}` of `∂K`. -/
  vert : Fin numSides → X
  /-- Consecutive vertices are distinct, so each side has positive `ρ`-length. -/
  vert_ne_next : ∀ j : Fin numSides,
    vert j ≠ vert ⟨(j.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩
  /-- Unit-interval geodesic parametrization of the `j`-th side `[v_j, v_{j+1}]`. -/
  side : Fin numSides → ℝ → X
  /-- Each side is a minimizing geodesic segment in `(X, ρ)` from `v_j` to `v_{j+1}`. -/
  isGeodesicSegment_side : ∀ j : Fin numSides,
    TauCeti.IsGeodesicSegment (side j) (vert j)
      (vert ⟨(j.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩)
  /-- The boundary `∂K` is the union of its `m` closed geodesic sides. -/
  carrier_eq : carrier = ⋃ j : Fin numSides, side j '' Icc 0 1
  /-- The half-open sides `[v_j, v_{j+1})` are pairwise disjoint (simple closed curve). -/
  disjoint_halfOpenSides : Pairwise fun j k ↦ Disjoint (side j '' Ico 0 1) (side k '' Ico 0 1)

namespace GeodesicPolygonBoundary

variable {X : Type*} [MetricSpace X] (B : GeodesicPolygonBoundary X)

/-- Points on the piecewise-geodesic boundary `∂K`. -/
abbrev BoundaryPt := ↥B.carrier

/-- Cyclic successor index `j + 1 (mod m)`. -/
def nextIdx (j : Fin B.numSides) : Fin B.numSides :=
  ⟨(j.val + 1) % B.numSides, Nat.mod_lt _ (by have := B.three_le; omega)⟩

/-- The `ρ`-length `L_j = ρ(v_j, v_{j+1})` of the `j`-th geodesic side of `∂K`. -/
noncomputable def sideLen (j : Fin B.numSides) : ℝ := dist (B.vert j) (B.vert (B.nextIdx j))

theorem sideLen_pos (j : Fin B.numSides) : 0 < B.sideLen j := dist_pos.mpr (B.vert_ne_next j)

/-- Total `ρ`-perimeter `L = ∑ j, L_j` of `∂K`. -/
noncomputable def perimeter : ℝ := ∑ j : Fin B.numSides, B.sideLen j

theorem perimeter_pos : 0 < B.perimeter :=
  Finset.sum_pos (fun j _ ↦ B.sideLen_pos j)
    ⟨⟨0, by have := B.three_le; omega⟩, Finset.mem_univ _⟩

/-- Cumulative `ρ`-arc-length from `v_0` to `v_j` along `∂K`. -/
noncomputable def prefixLen (j : Fin B.numSides) : ℝ :=
  ∑ i : Fin B.numSides, if i.val < j.val then B.sideLen i else 0

private lemma prefixLen_zero : B.prefixLen ⟨0, by have := B.three_le; omega⟩ = 0 := by
  simp [prefixLen]

private lemma prefixLen_nonneg (j : Fin B.numSides) : 0 ≤ B.prefixLen j :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact (B.sideLen_pos i).le; exact le_rfl]

private lemma prefixLen_add_sideLen_eq_sum_le (j : Fin B.numSides) :
    B.prefixLen j + B.sideLen j =
      ∑ i : Fin B.numSides, if i.val ≤ j.val then B.sideLen i else 0 := by
  have hsplit : (∑ i : Fin B.numSides, if i.val ≤ j.val then B.sideLen i else 0) =
      (∑ i : Fin B.numSides, if i.val < j.val then B.sideLen i else 0) +
        (∑ i : Fin B.numSides, if i = j then B.sideLen i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : i.val < j.val
    · have hle : i.val ≤ j.val := hlt.le
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [hle, hlt, hne]
    · by_cases heq : i = j
      · subst heq; simp
      · have hle : ¬ i.val ≤ j.val := fun h ↦ heq (Fin.ext (by omega))
        simp [hle, hlt, heq]
  rw [hsplit, Finset.sum_ite_eq']; simp [prefixLen]

private lemma prefixLen_add_sideLen_eq_next {j : Fin B.numSides} (hj : j.val + 1 < B.numSides) :
    B.prefixLen j + B.sideLen j = B.prefixLen ⟨j.val + 1, hj⟩ := by
  rw [prefixLen_add_sideLen_eq_sum_le, prefixLen]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma prefixLen_last_add_sideLen {j : Fin B.numSides} (hj : j.val + 1 = B.numSides) :
    B.prefixLen j + B.sideLen j = B.perimeter := by
  rw [prefixLen_add_sideLen_eq_sum_le, perimeter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have : i.val ≤ j.val := by omega
    simp [this]

private lemma prefixLen_add_sideLen_le_perimeter (j : Fin B.numSides) :
    B.prefixLen j + B.sideLen j ≤ B.perimeter := by
  rw [prefixLen_add_sideLen_eq_sum_le, perimeter]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact (B.sideLen_pos i).le]

private lemma prefixLen_add_sideLen_le_prefixLen {j k : Fin B.numSides} (hjk : j < k) :
    B.prefixLen j + B.sideLen j ≤ B.prefixLen k := by
  rw [prefixLen_add_sideLen_eq_sum_le, prefixLen]
  exact Finset.sum_le_sum fun i _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt h1 hjk) h2
    · exact (B.sideLen_pos i).le
    · exact le_rfl

private lemma existsUnique_side_of_mem_Ico {s : ℝ} (hs : s ∈ Ico 0 B.perimeter) :
    ∃! j : Fin B.numSides, s ∈ Ico (B.prefixLen j) (B.prefixLen j + B.sideLen j) := by
  let S : Finset (Fin B.numSides) := Finset.univ.filter fun j ↦ B.prefixLen j ≤ s
  have hS_ne : S.Nonempty := ⟨⟨0, by have := B.three_le; omega⟩, by simp [S, prefixLen_zero, hs.1]⟩
  let j := S.max' hS_ne
  have hj_le : B.prefixLen j ≤ s := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hj_lt : s < B.prefixLen j + B.sideLen j := by
    by_cases hlast : j.val + 1 < B.numSides
    · let j' : Fin B.numSides := ⟨j.val + 1, hlast⟩
      have hj'_not : j' ∉ S := fun hm ↦
        absurd (S.le_max' j' hm) (not_le.mpr (show j < j' by change j.val < j.val + 1; omega))
      rw [B.prefixLen_add_sideLen_eq_next hlast]; simpa [S] using hj'_not
    · rw [B.prefixLen_last_add_sideLen (by omega)]; exact hs.2
  refine ⟨j, ⟨hj_le, hj_lt⟩, fun k hk ↦ ?_⟩
  by_contra hkj
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · linarith [B.prefixLen_add_sideLen_le_prefixLen hlt, hk.2, hj_le]
  · linarith [B.prefixLen_add_sideLen_le_prefixLen hgt, hj_lt, hk.1]

private lemma carrier_eq_iUnion_Ico : B.carrier = ⋃ j : Fin B.numSides, B.side j '' Ico 0 1 := by
  rw [B.carrier_eq]; apply Subset.antisymm
  · refine iUnion_subset fun j ↦ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases lt_or_eq_of_le hu.2 with hlt | rfl
    · exact mem_iUnion.mpr ⟨j, u, ⟨hu.1, hlt⟩, rfl⟩
    · refine mem_iUnion.mpr ⟨B.nextIdx j, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [(B.isGeodesicSegment_side (B.nextIdx j)).source, (B.isGeodesicSegment_side j).target]; rfl
  · exact iUnion_mono fun j ↦ image_mono Ico_subset_Icc_self

private lemma existsUnique_side_of_mem (p : B.BoundaryPt) :
    ∃! j : Fin B.numSides, p.1 ∈ B.side j '' Ico 0 1 := by
  have hp : p.1 ∈ ⋃ j : Fin B.numSides, B.side j '' Ico 0 1 := B.carrier_eq_iUnion_Ico ▸ p.2
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  exact ⟨j, hj, fun k hk ↦
    by_contra fun hkj ↦ disjoint_left.mp (B.disjoint_halfOpenSides hkj) hk hj⟩

/-- The unique side index `j` such that `p` lies on the half-open side `[v_j, v_{j+1})`. -/
noncomputable def sideIdx (p : B.BoundaryPt) : Fin B.numSides :=
  (B.existsUnique_side_of_mem p).choose

private lemma mem_side_sideIdx (p : B.BoundaryPt) : p.1 ∈ B.side (B.sideIdx p) '' Ico 0 1 :=
  (B.existsUnique_side_of_mem p).choose_spec.1

private lemma sideIdx_eq_of_mem {p : B.BoundaryPt} {j : Fin B.numSides}
    (h : p.1 ∈ B.side j '' Ico 0 1) : B.sideIdx p = j :=
  ((B.existsUnique_side_of_mem p).choose_spec.2 j h).symm

/-- Intrinsic piecewise-geodesic `ρ`-arc-length coordinate of `p ∈ ∂K` measured clockwise from
`v_0`, given by `prefixLen (sideIdx p) + ρ(v_{sideIdx p}, p) ∈ [0, L)`. -/
noncomputable def arcCoord (p : B.BoundaryPt) : ℝ :=
  B.prefixLen (B.sideIdx p) + dist (B.vert (B.sideIdx p)) p.1

theorem arcCoord_def (p : B.BoundaryPt) :
    B.arcCoord p = B.prefixLen (B.sideIdx p) + dist (B.vert (B.sideIdx p)) p.1 := by rfl

private lemma dist_vert_side (j : Fin B.numSides) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (B.vert j) (B.side j u) = u * B.sideLen j := by
  have hseg := B.isGeodesicSegment_side j
  rw [← hseg.source, hseg.dist_eq 0 ⟨le_rfl, zero_le_one⟩ u hu, zero_sub, abs_neg,
    abs_of_nonneg hu.1, sideLen, nextIdx]

private lemma arcCoord_mem_side_Ico (p : B.BoundaryPt) :
    B.arcCoord p ∈ Ico (B.prefixLen (B.sideIdx p))
      (B.prefixLen (B.sideIdx p) + B.sideLen (B.sideIdx p)) := by
  obtain ⟨u, hu, hpu⟩ := B.mem_side_sideIdx p
  rw [arcCoord_def, ← hpu, B.dist_vert_side (B.sideIdx p) (Ico_subset_Icc_self hu)]
  have hL := B.sideLen_pos (B.sideIdx p)
  exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

theorem arcCoord_mem_Ico (p : B.BoundaryPt) : B.arcCoord p ∈ Ico 0 B.perimeter :=
  ⟨le_trans (B.prefixLen_nonneg _) (B.arcCoord_mem_side_Ico p).1,
    lt_of_lt_of_le (B.arcCoord_mem_side_Ico p).2 (B.prefixLen_add_sideLen_le_perimeter _)⟩

theorem arcCoord_injective : Function.Injective B.arcCoord := by
  intro p q hpq
  have hidx : B.sideIdx p = B.sideIdx q :=
    (B.existsUnique_side_of_mem_Ico (B.arcCoord_mem_Ico p)).unique
      (B.arcCoord_mem_side_Ico p) (hpq ▸ B.arcCoord_mem_side_Ico q)
  obtain ⟨u, hu, hpu⟩ := B.mem_side_sideIdx p
  obtain ⟨v, hv, hqv⟩ := B.mem_side_sideIdx q
  have hdist : dist (B.vert (B.sideIdx p)) p.1 = dist (B.vert (B.sideIdx p)) q.1 := by
    have hpq' := hpq; rw [arcCoord_def, arcCoord_def, ← hidx] at hpq'; linarith
  rw [← hpu, ← hqv, ← hidx, B.dist_vert_side _ (Ico_subset_Icc_self hu),
    B.dist_vert_side _ (Ico_subset_Icc_self hv)] at hdist
  exact Subtype.ext (by rw [← hpu, ← hqv, ← hidx, mul_right_cancel₀ (B.sideLen_pos _).ne' hdist])

/-- Piecewise-geodesic clockwise `ρ`-arc-length from `p` to `q` along `∂K` (Subsection 4.1 of
`arXiv:2311.05968`). -/
noncomputable def geoCwArcLen (p q : B.BoundaryPt) : ℝ :=
  if B.arcCoord p ≤ B.arcCoord q then B.arcCoord q - B.arcCoord p
  else B.perimeter - B.arcCoord p + B.arcCoord q

theorem geoCwArcLen_def (p q : B.BoundaryPt) :
    B.geoCwArcLen p q =
      if B.arcCoord p ≤ B.arcCoord q then B.arcCoord q - B.arcCoord p
      else B.perimeter - B.arcCoord p + B.arcCoord q := by rfl

@[simp]
theorem geoCwArcLen_self (p : B.BoundaryPt) : B.geoCwArcLen p p = 0 := by simp [geoCwArcLen_def]

theorem geoCwArcLen_nonneg (p q : B.BoundaryPt) : 0 ≤ B.geoCwArcLen p q := by
  rw [geoCwArcLen_def]; split_ifs with h
  · linarith
  · linarith [(B.arcCoord_mem_Ico p).2, (B.arcCoord_mem_Ico q).1]

theorem geoCwArcLen_lt_perimeter (p q : B.BoundaryPt) : B.geoCwArcLen p q < B.perimeter := by
  rw [geoCwArcLen_def]; split_ifs with h
  · linarith [(B.arcCoord_mem_Ico p).1, (B.arcCoord_mem_Ico q).2]
  · linarith

theorem geoCwArcLen_add_symm {p q : B.BoundaryPt} (hpq : p ≠ q) :
    B.geoCwArcLen p q + B.geoCwArcLen q p = B.perimeter := by
  have hne : B.arcCoord p ≠ B.arcCoord q := fun h ↦ hpq (B.arcCoord_injective h)
  rw [geoCwArcLen_def, geoCwArcLen_def]
  split_ifs with h1 h2
  · exact (hne (le_antisymm h1 h2)).elim
  · ring
  · ring
  · exact (hne (by linarith)).elim

/-- Closed clockwise piecewise-geodesic arc from `p` to `q` on `∂K`. -/
def geoCwArc (p q : B.BoundaryPt) : Set B.BoundaryPt :=
  {r | B.geoCwArcLen p r + B.geoCwArcLen r q = B.geoCwArcLen p q}

theorem mem_geoCwArc_iff {p q r : B.BoundaryPt} :
    r ∈ B.geoCwArc p q ↔ B.geoCwArcLen p r + B.geoCwArcLen r q = B.geoCwArcLen p q := Iff.rfl

/-- Piecewise-geodesic `ρ`-length `|\wideparen{pq}|` of the subarc of `∂K` joining `p` and `q`
that avoids `r` (Subsection 4.1 of `arXiv:2311.05968`). -/
noncomputable def geoArcLenAvoiding (p q r : B.BoundaryPt) : ℝ := by
  classical
  exact if r ∈ B.geoCwArc p q then B.geoCwArcLen q p else B.geoCwArcLen p q

theorem geoArcLenAvoiding_def (p q r : B.BoundaryPt) :
    B.geoArcLenAvoiding p q r =
      @ite _ (r ∈ B.geoCwArc p q) (Classical.propDecidable _)
        (B.geoCwArcLen q p) (B.geoCwArcLen p q) := by rfl

/-- Boundary cross-ratio `[p₁, p₂, p₃, p₄]` on `∂K` computed using piecewise-geodesic
`ρ`-arc-lengths (Subsection 4.1 of `arXiv:2311.05968`). -/
noncomputable def geoBoundaryCrossRatio (p₁ p₂ p₃ p₄ : B.BoundaryPt) : ℝ :=
  (B.geoArcLenAvoiding p₁ p₃ p₄ * B.geoArcLenAvoiding p₄ p₂ p₁) /
    (B.geoArcLenAvoiding p₁ p₂ p₄ * B.geoArcLenAvoiding p₄ p₃ p₁)

theorem geoBoundaryCrossRatio_def (p₁ p₂ p₃ p₄ : B.BoundaryPt) :
    B.geoBoundaryCrossRatio p₁ p₂ p₃ p₄ =
      (B.geoArcLenAvoiding p₁ p₃ p₄ * B.geoArcLenAvoiding p₄ p₂ p₁) /
        (B.geoArcLenAvoiding p₁ p₂ p₄ * B.geoArcLenAvoiding p₄ p₃ p₁) := by rfl

/-- Directional logarithmic cross-ratio pseudometric `d_θ(x, y)` on `∂K` computed using
piecewise-geodesic `ρ`-arc-lengths (Eq. `\ref{starTHETA}` in Subsection 4.1 of
`arXiv:2311.05968`). -/
noncomputable def geoArcCrossRatioDist (θ ξ η x y : B.BoundaryPt) : ℝ :=
  |Real.log (B.geoArcLenAvoiding η x θ / B.geoArcLenAvoiding ξ x θ) -
    Real.log (B.geoArcLenAvoiding η y θ / B.geoArcLenAvoiding ξ y θ)|

theorem geoArcCrossRatioDist_def (θ ξ η x y : B.BoundaryPt) :
    B.geoArcCrossRatioDist θ ξ η x y =
      |Real.log (B.geoArcLenAvoiding η x θ / B.geoArcLenAvoiding ξ x θ) -
        Real.log (B.geoArcLenAvoiding η y θ / B.geoArcLenAvoiding ξ y θ)| := by rfl

/-! #### Constant-speed rescaling homeomorphism `toCircle : ∂K ≃ₜ CirclePt` -/

private noncomputable def arcParamCore (s : ℝ) (hs : s ∈ Ico 0 B.perimeter) : X :=
  let j := (B.existsUnique_side_of_mem_Ico hs).choose
  B.side j ((s - B.prefixLen j) / B.sideLen j)

private lemma arcParamCore_eq_side {s : ℝ} (hs : s ∈ Ico 0 B.perimeter) {j : Fin B.numSides}
    (hj : s ∈ Ico (B.prefixLen j) (B.prefixLen j + B.sideLen j)) :
    B.arcParamCore s hs = B.side j ((s - B.prefixLen j) / B.sideLen j) := by
  have huniq : (B.existsUnique_side_of_mem_Ico hs).choose = j :=
    (B.existsUnique_side_of_mem_Ico hs).unique (B.existsUnique_side_of_mem_Ico hs).choose_spec.1 hj
  unfold arcParamCore; dsimp only; rw [huniq]

private lemma arcParamCore_mem {s : ℝ} (hs : s ∈ Ico 0 B.perimeter) :
    B.arcParamCore s hs ∈ B.carrier := by
  let j := (B.existsUnique_side_of_mem_Ico hs).choose
  have hj := (B.existsUnique_side_of_mem_Ico hs).choose_spec.1
  rw [B.carrier_eq_iUnion_Ico]
  exact mem_iUnion.mpr ⟨j, _, ⟨div_nonneg (sub_nonneg.mpr hj.1) (B.sideLen_pos j).le,
    (div_lt_one (B.sideLen_pos j)).mpr (by linarith [hj.2])⟩, rfl⟩

private lemma arcCoord_arcParamCore {s : ℝ} (hs : s ∈ Ico 0 B.perimeter) :
    B.arcCoord ⟨B.arcParamCore s hs, B.arcParamCore_mem hs⟩ = s := by
  let j := (B.existsUnique_side_of_mem_Ico hs).choose
  have hj := (B.existsUnique_side_of_mem_Ico hs).choose_spec.1
  have hu : (s - B.prefixLen j) / B.sideLen j ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hj.1) (B.sideLen_pos j).le,
      (div_lt_one (B.sideLen_pos j)).mpr (by linarith [hj.2])⟩
  rw [arcCoord_def, B.sideIdx_eq_of_mem ⟨_, hu, rfl⟩]
  change B.prefixLen j + dist (B.vert j) (B.side j ((s - B.prefixLen j) / B.sideLen j)) = s
  rw [B.dist_vert_side j (Ico_subset_Icc_self hu), div_mul_cancel₀ _ (B.sideLen_pos j).ne']; ring

private lemma modPerimeter_mem (s : ℝ) :
    s - (⌊s / B.perimeter⌋ : ℝ) * B.perimeter ∈ Ico 0 B.perimeter := by
  have hL := B.perimeter_pos
  have h1 := (le_div_iff₀ hL).mp (Int.floor_le (s / B.perimeter))
  have h2 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s / B.perimeter))
  exact ⟨by linarith, by linarith⟩

private noncomputable def arcParamPer (s : ℝ) : X :=
  B.arcParamCore (s - (⌊s / B.perimeter⌋ : ℝ) * B.perimeter) (B.modPerimeter_mem s)

private lemma arcParamPer_of_mem_Ico {s : ℝ} (hs : s ∈ Ico 0 B.perimeter) :
    B.arcParamPer s = B.arcParamCore s hs := by
  have hL := B.perimeter_pos
  have hf : ⌊s / B.perimeter⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg hs.1 hL.le, by simpa using (div_lt_one hL).mpr hs.2⟩
  have harg : s - (⌊s / B.perimeter⌋ : ℝ) * B.perimeter = s := by simp [hf]
  unfold arcParamPer; congr 1

private lemma arcParamPer_add_int_mul (s : ℝ) (k : ℤ) :
    B.arcParamPer (s + (k : ℝ) * B.perimeter) = B.arcParamPer s := by
  have hdiv : (s + (k : ℝ) * B.perimeter) / B.perimeter = s / B.perimeter + (k : ℝ) := by
    field_simp [B.perimeter_pos.ne']
  have harg : (s + (k : ℝ) * B.perimeter) -
      (⌊(s + (k : ℝ) * B.perimeter) / B.perimeter⌋ : ℝ) * B.perimeter =
      s - (⌊s / B.perimeter⌋ : ℝ) * B.perimeter := by
    rw [hdiv, Int.floor_add_intCast]; push_cast; ring
  unfold arcParamPer; congr 1

private lemma arcParamPer_eq_side {j : Fin B.numSides} {s : ℝ}
    (hs : s ∈ Icc (B.prefixLen j) (B.prefixLen j + B.sideLen j)) :
    B.arcParamPer s = B.side j ((s - B.prefixLen j) / B.sideLen j) := by
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · have hs_per : s ∈ Ico 0 B.perimeter :=
      ⟨le_trans (B.prefixLen_nonneg j) hs.1,
        lt_of_lt_of_le hlt (B.prefixLen_add_sideLen_le_perimeter j)⟩
    rw [B.arcParamPer_of_mem_Ico hs_per, B.arcParamCore_eq_side hs_per ⟨hs.1, hlt⟩]
  · rw [add_sub_cancel_left, div_self (B.sideLen_pos j).ne', (B.isGeodesicSegment_side j).target]
    by_cases hlast : j.val + 1 < B.numSides
    · let j' : Fin B.numSides := ⟨j.val + 1, hlast⟩
      have hj' : j' = B.nextIdx j := Fin.ext (by simp [j', nextIdx, Nat.mod_eq_of_lt hlast])
      have hmem : B.prefixLen j' ∈ Ico 0 B.perimeter :=
        ⟨B.prefixLen_nonneg j',
          lt_of_lt_of_le (by linarith [B.sideLen_pos j']) (B.prefixLen_add_sideLen_le_perimeter j')⟩
      rw [B.prefixLen_add_sideLen_eq_next hlast, B.arcParamPer_of_mem_Ico hmem,
        B.arcParamCore_eq_side hmem ⟨le_rfl, by linarith [B.sideLen_pos j']⟩,
        sub_self, zero_div, (B.isGeodesicSegment_side j').source, hj']; rfl
    · have hlast' : j.val + 1 = B.numSides := by omega
      have h0 : B.nextIdx j = ⟨0, by have := B.three_le; omega⟩ :=
        Fin.ext (by simp [nextIdx, hlast'])
      have hzero : B.arcParamPer B.perimeter = B.arcParamPer 0 := by
        simpa using B.arcParamPer_add_int_mul 0 1
      have hmem0 : (0 : ℝ) ∈ Ico 0 B.perimeter := ⟨le_rfl, B.perimeter_pos⟩
      rw [B.prefixLen_last_add_sideLen hlast', hzero, B.arcParamPer_of_mem_Ico hmem0,
        B.arcParamCore_eq_side hmem0 (j := ⟨0, by have := B.three_le; omega⟩)
          ⟨by simp [prefixLen_zero], by simp [prefixLen_zero, B.sideLen_pos]⟩,
        B.prefixLen_zero, sub_zero, zero_div, (B.isGeodesicSegment_side _).source, ← h0]; rfl

private lemma continuousOn_side (j : Fin B.numSides) : ContinuousOn (B.side j) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / B.sideLen j, div_pos hε (B.sideLen_pos j), fun v hv hdist ↦ ?_⟩
  rw [(B.isGeodesicSegment_side j).dist_eq v hv u hu]
  rw [Real.dist_eq, lt_div_iff₀ (B.sideLen_pos j)] at hdist
  exact hdist

private lemma continuousOn_arcParamPer_Icc : ContinuousOn B.arcParamPer (Icc 0 B.perimeter) := by
  have hcov : Icc 0 B.perimeter =
      ⋃ j ∈ (Finset.univ : Finset (Fin B.numSides)),
        Icc (B.prefixLen j) (B.prefixLen j + B.sideLen j) := by
    ext s; simp only [mem_Icc, Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨fun ⟨hs0, hsL⟩ ↦ ?_, fun ⟨j, h1, h2⟩ ↦
      ⟨le_trans (B.prefixLen_nonneg j) h1, le_trans h2 (B.prefixLen_add_sideLen_le_perimeter j)⟩⟩
    rcases lt_or_eq_of_le hsL with hlt | rfl
    · obtain ⟨j, hj, _⟩ := B.existsUnique_side_of_mem_Ico ⟨hs0, hlt⟩
      exact ⟨j, hj.1, hj.2.le⟩
    · let jlast : Fin B.numSides := ⟨B.numSides - 1, by have := B.three_le; omega⟩
      have hjlast : jlast.val + 1 = B.numSides := by
        change B.numSides - 1 + 1 = B.numSides; have := B.three_le; omega
      have hlast : B.prefixLen jlast + B.sideLen jlast = B.perimeter :=
        B.prefixLen_last_add_sideLen hjlast
      exact ⟨jlast, by linarith [B.sideLen_pos jlast], hlast.ge⟩
  rw [hcov]
  refine Finset.induction_on (Finset.univ : Finset (Fin B.numSides))
    (by simp [continuousOn_empty]) ?_
  intro j S _ hS
  rw [Finset.set_biUnion_insert]
  have hcont_j : ContinuousOn B.arcParamPer (Icc (B.prefixLen j) (B.prefixLen j + B.sideLen j)) :=
    ((B.continuousOn_side j).comp
      ((continuous_id.sub continuous_const).div_const _).continuousOn
      fun s (hs : s ∈ Icc (B.prefixLen j) (B.prefixLen j + B.sideLen j)) ↦ by
        change (s - B.prefixLen j) / B.sideLen j ∈ Icc 0 1
        exact ⟨div_nonneg (sub_nonneg.mpr hs.1) (B.sideLen_pos j).le,
          (div_le_one (B.sideLen_pos j)).mpr (by linarith [hs.2])⟩).congr
      fun _ hs ↦ B.arcParamPer_eq_side hs
  exact hcont_j.union_of_isClosed hS isClosed_Icc
    (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc)

private lemma continuous_arcParamPer : Continuous B.arcParamPer := by
  rw [continuous_iff_continuousAt]
  intro s
  have hL := B.perimeter_pos
  have hshift : ∀ k : ℤ,
      ContinuousOn B.arcParamPer (Icc ((k : ℝ) * B.perimeter) (((k : ℝ) + 1) * B.perimeter)) :=
    fun k ↦ (B.continuousOn_arcParamPer_Icc.comp
      (continuous_id.add continuous_const).continuousOn
      fun t (ht : t ∈ Icc ((k : ℝ) * B.perimeter) (((k : ℝ) + 1) * B.perimeter)) ↦ by
        change t + ((-k : ℤ) : ℝ) * B.perimeter ∈ Icc 0 B.perimeter
        push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t _ ↦ (B.arcParamPer_add_int_mul t (-k)).symm
  let k : ℤ := ⌊s / B.perimeter⌋
  have hmid : (((k - 1 : ℤ) : ℝ) + 1) * B.perimeter = (k : ℝ) * B.perimeter := by push_cast; ring
  have hcont_big : ContinuousOn B.arcParamPer
      (Icc (((k - 1 : ℤ) : ℝ) * B.perimeter) (((k : ℝ) + 1) * B.perimeter)) := by
    rw [← Icc_union_Icc_eq_Icc (b := (k : ℝ) * B.perimeter)
      (by push_cast; nlinarith) (by nlinarith)]
    exact ((hmid ▸ hshift (k - 1))).union_of_isClosed (hshift k) isClosed_Icc isClosed_Icc
  have hs_lo : ((k - 1 : ℤ) : ℝ) * B.perimeter < s := by
    have hk := (le_div_iff₀ hL).mp (Int.floor_le (s / B.perimeter)); push_cast; linarith
  have hs_hi : s < ((k : ℝ) + 1) * B.perimeter :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s / B.perimeter))
  exact hcont_big.continuousAt (Icc_mem_nhds hs_lo hs_hi)

private noncomputable def baseCirclePt : CirclePt := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
private noncomputable def antiBaseCirclePt : CirclePt :=
  ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private lemma cwArcLen_antiBase_eq_add_int (θ : CirclePt) :
    ∃ k : ℤ, cwArcLen baseCirclePt θ =
      cwArcLen antiBaseCirclePt θ - Real.pi + (k : ℝ) * (2 * Real.pi) := by
  have hexp_eq : Complex.exp (Complex.I * cwArcLen baseCirclePt θ) =
      Complex.exp (Complex.I * ((cwArcLen antiBaseCirclePt θ - Real.pi : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, exp_I_mul_cwArcLen, exp_I_mul_cwArcLen,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    change 1 / θ.1 = -1 / θ.1 / -1; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨n, ?_⟩
  have hmul := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hn
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  simpa [mul_div_cancel_left₀ _ hI, mul_div_assoc, mul_div_cancel_right₀ _ hI] using hmul

private noncomputable def fromCircleFun (θ : CirclePt) : B.BoundaryPt :=
  ⟨B.arcParamPer (cwArcLen baseCirclePt θ * (B.perimeter / (2 * Real.pi))),
    B.arcParamCore_mem _⟩

private noncomputable def toCircleFun (p : B.BoundaryPt) : CirclePt :=
  ⟨Complex.exp ((-(2 * Real.pi * B.arcCoord p / B.perimeter) : ℝ) * Complex.I),
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I _)⟩

private lemma cwArcLen_base_toCircleFun (p : B.BoundaryPt) :
    cwArcLen baseCirclePt (B.toCircleFun p) = (2 * Real.pi / B.perimeter) * B.arcCoord p := by
  have hL := B.perimeter_pos; have hcoord := B.arcCoord_mem_Ico p
  have ht_mem : (2 * Real.pi / B.perimeter) * B.arcCoord p ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg (by positivity) hcoord.1, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL]; nlinarith [Real.pi_pos, hcoord.2]⟩
  symm; refine eq_cwArcLen_of_mem_Ico ht_mem ?_
  change Complex.exp (Complex.I * (((2 * Real.pi / B.perimeter) * B.arcCoord p : ℝ) : ℂ)) =
    1 / Complex.exp ((-(2 * Real.pi * B.arcCoord p / B.perimeter) : ℝ) * Complex.I)
  rw [one_div, ← Complex.exp_neg]; congr 1; push_cast; ring

private lemma fromCircleFun_toCircleFun (p : B.BoundaryPt) :
    B.fromCircleFun (B.toCircleFun p) = p := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  change B.arcParamPer
    (cwArcLen baseCirclePt (B.toCircleFun p) * (B.perimeter / (2 * Real.pi))) = p.1
  rw [B.cwArcLen_base_toCircleFun p,
    show (2 * Real.pi / B.perimeter) * B.arcCoord p * (B.perimeter / (2 * Real.pi)) =
      B.arcCoord p by field_simp [B.perimeter_pos.ne', hpi],
    B.arcParamPer_of_mem_Ico (B.arcCoord_mem_Ico p)]
  exact congrArg Subtype.val (B.arcCoord_injective (B.arcCoord_arcParamCore (B.arcCoord_mem_Ico p)))

private lemma toCircleFun_fromCircleFun (θ : CirclePt) :
    B.toCircleFun (B.fromCircleFun θ) = θ := by
  have hL := B.perimeter_pos
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hα := cwArcLen_mem_Ico baseCirclePt θ
  have hs_mem : cwArcLen baseCirclePt θ * (B.perimeter / (2 * Real.pi)) ∈ Ico 0 B.perimeter :=
    ⟨mul_nonneg hα.1 (by positivity), by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hL, hα.2]⟩
  have hcoord : B.arcCoord (B.fromCircleFun θ) =
      cwArcLen baseCirclePt θ * (B.perimeter / (2 * Real.pi)) := by
    have heq : B.fromCircleFun θ = ⟨B.arcParamCore _ hs_mem, B.arcParamCore_mem hs_mem⟩ :=
      Subtype.ext (B.arcParamPer_of_mem_Ico hs_mem)
    rw [heq, B.arcCoord_arcParamCore hs_mem]
  have hlen : cwArcLen baseCirclePt (B.toCircleFun (B.fromCircleFun θ)) =
      cwArcLen baseCirclePt θ := by
    rw [B.cwArcLen_base_toCircleFun, hcoord]; field_simp [hL.ne', hpi]
  exact cwArcLen_eq_zero_iff.mp (by linarith [cwArcLen_add_of_le (le_of_eq hlen)])

private lemma continuous_fromCircleFun : Continuous B.fromCircleFun := by
  have hcont_val : Continuous (fun θ : CirclePt ↦ (B.fromCircleFun θ).1) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    by_cases hθ : θ = baseCirclePt
    · have hne : antiBaseCirclePt ≠ θ := fun h ↦ by
        have hv : (-1 : ℂ) = 1 := congrArg Subtype.val (h.trans hθ); norm_num at hv
      have hcont : ContinuousAt (fun ζ : CirclePt ↦
          B.arcParamPer ((cwArcLen antiBaseCirclePt ζ - Real.pi) *
            (B.perimeter / (2 * Real.pi)))) θ :=
        B.continuous_arcParamPer.continuousAt.comp
          ((((continuousAt_cwArcLen hne).comp (continuousAt_const.prodMk continuousAt_id)).sub
            continuousAt_const).mul continuousAt_const)
      refine hcont.congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
      obtain ⟨k, hk⟩ := cwArcLen_antiBase_eq_add_int ζ
      change B.arcParamPer ((cwArcLen antiBaseCirclePt ζ - Real.pi) *
          (B.perimeter / (2 * Real.pi))) =
        B.arcParamPer (cwArcLen baseCirclePt ζ * (B.perimeter / (2 * Real.pi)))
      rw [hk, add_mul, show (k : ℝ) * (2 * Real.pi) * (B.perimeter / (2 * Real.pi)) =
        (k : ℝ) * B.perimeter by field_simp [hpi], B.arcParamPer_add_int_mul]
    · exact B.continuous_arcParamPer.continuousAt.comp
        (((continuousAt_cwArcLen (Ne.symm hθ)).comp
          (continuousAt_const.prodMk continuousAt_id)).mul continuousAt_const)
  exact hcont_val.subtype_mk _

/-- The constant-speed rescaling homeomorphism `toCircle : ∂K ≃ₜ CirclePt` multiplying
piecewise-geodesic `ρ`-arc-length on `∂K` by `2π / L` (Subsection 4.1 of `arXiv:2311.05968`). -/
noncomputable def toCircle : B.BoundaryPt ≃ₜ CirclePt :=
  have : CompactSpace CirclePt := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  (B.continuous_fromCircleFun.homeoOfEquivCompactToT2 (f := {
    toFun := B.fromCircleFun
    invFun := B.toCircleFun
    left_inv := B.toCircleFun_fromCircleFun
    right_inv := B.fromCircleFun_toCircleFun
  })).symm

/-- `toCircle` scales clockwise piecewise-geodesic `ρ`-arc-length by the exact factor `2π / L`. -/
theorem cwArcLen_toCircle (p q : B.BoundaryPt) :
    cwArcLen (B.toCircle p) (B.toCircle q) = (2 * Real.pi / B.perimeter) * B.geoCwArcLen p q := by
  have hL := B.perimeter_pos
  have hc : 0 < 2 * Real.pi / B.perimeter := div_pos (by positivity) hL
  have hp : cwArcLen baseCirclePt (B.toCircle p) = (2 * Real.pi / B.perimeter) * B.arcCoord p :=
    B.cwArcLen_base_toCircleFun p
  have hq : cwArcLen baseCirclePt (B.toCircle q) = (2 * Real.pi / B.perimeter) * B.arcCoord q :=
    B.cwArcLen_base_toCircleFun q
  rw [geoCwArcLen_def]; split_ifs with hle
  · have hadd := cwArcLen_add_of_le (show cwArcLen baseCirclePt (B.toCircle p) ≤
        cwArcLen baseCirclePt (B.toCircle q) by
      rw [hp, hq]; exact mul_le_mul_of_nonneg_left hle hc.le)
    rw [hp, hq] at hadd; linarith
  · have hadd := cwArcLen_add_of_gt (show cwArcLen baseCirclePt (B.toCircle q) <
      cwArcLen baseCirclePt (B.toCircle p) by
      rw [hp, hq]; exact mul_lt_mul_of_pos_left (not_le.mp hle) hc)
    rw [hp, hq] at hadd
    have h2pi : (2 * Real.pi / B.perimeter) * B.perimeter = 2 * Real.pi := div_mul_cancel₀ _ hL.ne'
    linarith

theorem mem_geoCwArc_iff_toCircle {p q r : B.BoundaryPt} :
    r ∈ B.geoCwArc p q ↔ B.toCircle r ∈ cwArc (B.toCircle p) (B.toCircle q) := by
  have hc : (2 * Real.pi / B.perimeter : ℝ) ≠ 0 := (div_pos (by positivity) B.perimeter_pos).ne'
  rw [mem_geoCwArc_iff, mem_cwArc_iff, B.cwArcLen_toCircle, B.cwArcLen_toCircle,
    B.cwArcLen_toCircle, ← mul_add]
  exact (mul_right_inj' hc).symm

theorem arcLenAvoiding_toCircle (p q r : B.BoundaryPt) :
    arcLenAvoiding (B.toCircle p) (B.toCircle q) (B.toCircle r) =
      (2 * Real.pi / B.perimeter) * B.geoArcLenAvoiding p q r := by
  rw [arcLenAvoiding_def, geoArcLenAvoiding_def]
  split_ifs with h1 h2 h3
  · exact B.cwArcLen_toCircle q p
  · exact (h2 (B.mem_geoCwArc_iff_toCircle.mpr h1)).elim
  · exact (h1 (B.mem_geoCwArc_iff_toCircle.mp h3)).elim
  · exact B.cwArcLen_toCircle p q

/-- Exact scale-invariance of the boundary cross-ratio under constant-speed rescaling
`toCircle : ∂K ≃ₜ CirclePt` (Subsection 4.1, lines 921–929 of `arXiv:2311.05968`). -/
theorem geoBoundaryCrossRatio_eq_boundaryCrossRatio (p₁ p₂ p₃ p₄ : B.BoundaryPt) :
    B.geoBoundaryCrossRatio p₁ p₂ p₃ p₄ =
      boundaryCrossRatio (B.toCircle p₁) (B.toCircle p₂) (B.toCircle p₃) (B.toCircle p₄) := by
  have hc : (2 * Real.pi / B.perimeter : ℝ) ≠ 0 := (div_pos (by positivity) B.perimeter_pos).ne'
  rw [geoBoundaryCrossRatio_def, boundaryCrossRatio_def,
    B.arcLenAvoiding_toCircle, B.arcLenAvoiding_toCircle,
    B.arcLenAvoiding_toCircle, B.arcLenAvoiding_toCircle]
  set c := 2 * Real.pi / B.perimeter
  have hrew : (c * B.geoArcLenAvoiding p₁ p₃ p₄ * (c * B.geoArcLenAvoiding p₄ p₂ p₁)) /
      (c * B.geoArcLenAvoiding p₁ p₂ p₄ * (c * B.geoArcLenAvoiding p₄ p₃ p₁)) =
      ((c * c) * (B.geoArcLenAvoiding p₁ p₃ p₄ * B.geoArcLenAvoiding p₄ p₂ p₁)) /
      ((c * c) * (B.geoArcLenAvoiding p₁ p₂ p₄ * B.geoArcLenAvoiding p₄ p₃ p₁)) := by ring
  rw [hrew, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

/-- Exact scale-invariance of the directional cross-ratio pseudometric `d_θ(x, y)` under
constant-speed rescaling `toCircle : ∂K ≃ₜ CirclePt` (Subsection 4.1, lines 921–929 of
`arXiv:2311.05968`). -/
theorem geoArcCrossRatioDist_eq_arcCrossRatioDist (θ ξ η x y : B.BoundaryPt) :
    B.geoArcCrossRatioDist θ ξ η x y =
      arcCrossRatioDist (B.toCircle θ) (B.toCircle ξ) (B.toCircle η)
        (B.toCircle x) (B.toCircle y) := by
  have hc : (2 * Real.pi / B.perimeter : ℝ) ≠ 0 := (div_pos (by positivity) B.perimeter_pos).ne'
  rw [geoArcCrossRatioDist_def, arcCrossRatioDist_def,
    B.arcLenAvoiding_toCircle, B.arcLenAvoiding_toCircle,
    B.arcLenAvoiding_toCircle, B.arcLenAvoiding_toCircle,
    mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]

end GeodesicPolygonBoundary

end GeodesicPolygonBoundarySection

end Papers.arxiv_2311_05968
