module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2303_02539.EnclosingBalls
public import Papers.arxiv_2303_02539.InscribedBallsExamples
public import Papers.arxiv_2303_02539.TrunksAndTentacles

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Volume Bounds, Monte Carlo Estimation, Acceptance Rate, and Rounding of Tropical Polytopes

This module formalizes Sections 4.2 and 4.3 of `main.tex` under
standard Lean axioms, establishing upper and lower Euclidean volume bounds from minimum enclosing
and maximum inscribed tropical balls, measure-invariance of top-dimensional trunks (`tropVol` of
`topTrunk (tconv V)` equals `tropVol (tconv V)`), the Monte Carlo hit-and-run volume estimator,
the ball-ratio lower bound on sampling acceptance rate, and rounding of tropical simplices by
removing lower-dimensional tentacles via double-description enumeration of the classical extreme
points (`0`-dimensional covector cells) of `topTrunk`.

## Main declarations

* `Papers.arxiv_2303_02539.tropVol_le_of_subset_tropBall`,
  `Papers.arxiv_2303_02539.tropVol_le_of_isMinEnclosingBall`
* `Papers.arxiv_2303_02539.tropVol_tconv_sdiff_topTrunk_eq_zero`,
  `Papers.arxiv_2303_02539.tropVol_topTrunk_tconv`,
  `Papers.arxiv_2303_02539.tropVol_ge_of_isMaxInscribedBall`,
  `Papers.arxiv_2303_02539.exists_isMaxInscribedBall_topTrunk_and_tropVol_ge`
* `Papers.arxiv_2303_02539.mcHitCount`, `Papers.arxiv_2303_02539.mcProportion`,
  `Papers.arxiv_2303_02539.mcVolEstimate`, `Papers.arxiv_2303_02539.acceptanceRate`,
  `Papers.arxiv_2303_02539.tropVol_tropBall_div_tropVol_tropBall`,
  `Papers.arxiv_2303_02539.acceptanceRate_ge_pow_div`
* `Papers.arxiv_2303_02539.minEnclosingRadius_topTrunk_le`,
  `Papers.arxiv_2303_02539.tropVol_minEnclosingBall_topTrunk_le`,
  `Papers.arxiv_2303_02539.convex_topTrunk_of_isTropicalSimplex`,
  `Papers.arxiv_2303_02539.finite_extremePoints_hStarTorusSet`,
  `Papers.arxiv_2303_02539.convexHull_extremePoints_topTrunk_of_isTropicalSimplex`,
  `Papers.arxiv_2303_02539.singleton_mem_covectorDecomp_of_mem_extremePoints_topTrunk`,
  `Papers.arxiv_2303_02539.isMinEnclosingBall_topTrunk_iff_extremePoints`
* `Papers.arxiv_2303_02539.ex311_isMinEnclosingBall`,
  `Papers.arxiv_2303_02539.ex45_volume_and_acceptance_bounds`,
  `Papers.arxiv_2303_02539.ex47_volume_and_acceptance_bounds`,
  `Papers.arxiv_2303_02539.ex410PseudoVertices`,
  `Papers.arxiv_2303_02539.card_ex410PseudoVertices`,
  `Papers.arxiv_2303_02539.extremePoints_topTrunk_ex311_eq`,
  `Papers.arxiv_2303_02539.ex410_isMinEnclosingBall_topTrunk`

## Source correspondence

* `\label{prop:ub_bol}`: `tropVol_le_of_subset_tropBall`, `tropVol_le_of_isMinEnclosingBall`.
* `\label{prop:lb_bol}`: `tropVol_tconv_sdiff_topTrunk_eq_zero`, `tropVol_topTrunk_tconv`,
  `tropVol_ge_of_isMaxInscribedBall`, `exists_isMaxInscribedBall_topTrunk_and_tropVol_ge`.
* `\label{alg:Vol_Est}`: `mcHitCount`, `mcProportion`, `mcVolEstimate`.
* `\label{prop:ac_rate}`: `acceptanceRate`, `tropVol_tropBall_div_tropVol_tropBall`,
  `acceptanceRate_ge_pow_div`.
* `\label{ex:rat_comp}`, and the continued `\label{ex:nc_tpoly}` volume
  benchmark: `ex311_isMinEnclosingBall`, `ex45_volume_and_acceptance_bounds`,
  `ex47_volume_and_acceptance_bounds`.
* Section 4.3, `\label{ex:rounding}`:
  `minEnclosingRadius_topTrunk_le`, `tropVol_minEnclosingBall_topTrunk_le`,
  `convex_topTrunk_of_isTropicalSimplex`,
  `convexHull_extremePoints_topTrunk_of_isTropicalSimplex`,
  `singleton_mem_covectorDecomp_of_mem_extremePoints_topTrunk`,
  `isMinEnclosingBall_topTrunk_iff_extremePoints`, `ex410PseudoVertices`,
  `card_ex410PseudoVertices`, `topTrunk_ex311_eq_convexHull_ex410PseudoVertices`,
  `extremePoints_topTrunk_ex311_eq`, `ex410PseudoVertices_singleton_mem_covectorDecomp`,
  `ex410_isPseudoVertex_four`, `ex410_not_all_isPseudoVertex`,
  `ex410_isMinEnclosingBall_topTrunk`.

## Formalization Notes

* In `\label{def:pseudovert}` and `\label{ex:rounding}` (`arXiv:2303.02539v1`, lines 1184, 1193,
  and 1211--1218), Joswig--Kulas's definition of pseudo-vertices ($0$-dimensional cells of the
  covector decomposition $\mathcal{C}_P$ induced by $\mathcal{A}^{\min}(V)$) is paraphrased as
  coincidence with at least $e - 1$ min-tropical hyperplanes (`IsPseudoVertex`). Because a single
  min-tropical hyperplane contains higher-codimension faces where three or more coordinates tie
  (including its apex), classical vertices of $\mathrm{Tr}_{e-1}(P_\Delta)$ enumerated by double
  description from $h^*(P_\Delta)$ are $0$-dimensional covector cells
  (`singleton_mem_covectorDecomp_of_mem_extremePoints_topTrunk`) that need not lie on $e - 1$
  distinct min-tropical hyperplanes: in `\label{ex:rounding}`, all $8$ displayed points in
  `ex410PseudoVertices` are exact classical extreme points and $0$-dimensional covector cells of
  `topTrunk (tconv ex311Vertices)` (`extremePoints_topTrunk_ex311_eq`,
  `ex410PseudoVertices_singleton_mem_covectorDecomp`), while `4` of them lie in fewer than $3$
  hyperplanes of `minHyperplaneArrangement ex311Vertices` (e.g. `(0, 1, 2, 5)` lies in only `1`,
  `ex410_not_all_isPseudoVertex`).
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

/-! ### 1. Enclosing and Inscribed Volume Bounds and Trunk Measure Invariance -/

/-- Any subset `P ⊆ tropBall y₀ r` in `TropProjTorus (d + 1)` has Euclidean volume at most
`tropVol (tropBall y₀ r)`. -/
theorem tropVol_le_of_subset_tropBall {d : ℕ} {P : Set (TropProjTorus (d + 1))}
    {y₀ : TropProjTorus (d + 1)} {r : ℝ} (hsub : P ⊆ tropBall y₀ r) :
    tropVol P ≤ tropVol (tropBall y₀ r) :=
  tropVol_mono hsub (volume_chart_tropBall_lt_top y₀ r).ne

/-- Upper bound on the Euclidean volume of a subset `P` (in particular any tropical polytope) by
the volume of any minimum enclosing tropical ball `B_r(P)`:
$\mathrm{Vol}(P) \le \mathrm{Vol}(B_r(P)) = (d + 1) r^d$. -/
theorem tropVol_le_of_isMinEnclosingBall {d : ℕ} {P : Set (TropProjTorus (d + 1))}
    {y₀ : TropProjTorus (d + 1)} {r : ℝ} (hmin : IsMinEnclosingBall P y₀ r) :
    tropVol P ≤ tropVol (tropBall y₀ r) ∧ tropVol P ≤ ((d : ℝ) + 1) * r ^ d := by
  have hle := tropVol_le_of_subset_tropBall hmin.2.1
  exact ⟨hle, by rwa [tropVol_tropBall y₀ hmin.1] at hle⟩

/-- Measurability of the chart image of `topTrunk P` for every subset `P`. -/
theorem measurableSet_chart_topTrunk {d : ℕ} (P : Set (TropProjTorus (d + 1))) :
    MeasurableSet (chartLinearEquiv d '' topTrunk P) := by
  have himg : chartLinearEquiv d '' topTrunk P =
      (chartContinuousLinearEquiv d).toHomeomorph '' closure (interior P) := rfl
  rw [himg, (chartContinuousLinearEquiv d).toHomeomorph.image_closure]
  exact isClosed_closure.measurableSet

/-- Every lower-dimensional tentacle complement `tconv V \ topTrunk (tconv V)` in
`TropProjTorus (d + 1)` has zero `d`-dimensional Euclidean volume (`MeasureTheory.volume` and
`tropVol`). -/
theorem volume_chart_tconv_sdiff_topTrunk_eq_zero {d : ℕ}
    (V : Finset (TropProjTorus (d + 1))) :
    MeasureTheory.volume (chartLinearEquiv d '' (tconv V \ topTrunk (tconv V))) = 0 := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [topTrunk_def]
  · let ℒ := (covectorDecomp V).filter
      fun C ↦ Module.finrank ℝ (vectorSpan ℝ C) < d
    have hsub_sdiff : tconv V \ topTrunk (tconv V) ⊆ ⋃ C ∈ ℒ, C := by
      intro x ⟨hxP, hxnt⟩
      rw [← iTrunk_pred_eq_topTrunk hV, Nat.add_sub_cancel, iTrunk_eq_biUnion_covectorDecomp]
        at hxnt
      rw [tconv_eq_boundedSubcomplex hV, mem_boundedSubcomplex_iff] at hxP
      obtain ⟨C, hC, hxC⟩ := hxP
      refine Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, hxC⟩
      by_contra hge
      exact hxnt (Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, not_lt.mp hge⟩, hxC⟩)
    have himg_sub : chartLinearEquiv d '' (tconv V \ topTrunk (tconv V)) ⊆
        ⋃ C ∈ ℒ, chartLinearEquiv d '' C := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsub_sdiff hx)
      exact Set.mem_iUnion₂.mpr ⟨C, hC, x, hxC, rfl⟩
    refine MeasureTheory.measure_mono_null himg_sub
      ((MeasureTheory.measure_biUnion_null_iff ℒ.countable_toSet).mpr fun C hCf ↦ ?_)
    obtain ⟨_, hdim_lt⟩ := Finset.mem_filter.mp hCf
    let A : AffineSubspace ℝ (Fin d → ℝ) := affineSpan ℝ (chartLinearEquiv d '' C)
    have hA_ne_top : A ≠ ⊤ := by
      intro htop
      have hmap : vectorSpan ℝ (chartLinearEquiv d '' C) =
          Submodule.map (chartLinearEquiv d).toLinearMap (vectorSpan ℝ C) :=
        (AffineMap.map_vectorSpan (f := (chartLinearEquiv d).toAffineEquiv.toAffineMap)).symm
      have hfin : Module.finrank ℝ A.direction = Module.finrank ℝ (vectorSpan ℝ C) := by
        rw [direction_affineSpan, hmap]
        exact LinearEquiv.finrank_map_eq (chartLinearEquiv d) (vectorSpan ℝ C)
      rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hfin
      omega
    exact MeasureTheory.measure_mono_null (subset_affineSpan ℝ _)
      (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume A hA_ne_top)

/-- The lower-dimensional tentacles `tconv V \ topTrunk (tconv V)` have `tropVol = 0`. -/
theorem tropVol_tconv_sdiff_topTrunk_eq_zero {d : ℕ} (V : Finset (TropProjTorus (d + 1))) :
    tropVol (tconv V \ topTrunk (tconv V)) = 0 := by
  rw [tropVol_def, MeasureTheory.measureReal_def,
    volume_chart_tconv_sdiff_topTrunk_eq_zero V, ENNReal.toReal_zero]

/-- Removing lower-dimensional tentacles preserves the Euclidean volume of a tropical polytope:
`tropVol (topTrunk (tconv V)) = tropVol (tconv V)`. -/
theorem tropVol_topTrunk_tconv {d : ℕ} (V : Finset (TropProjTorus (d + 1))) :
    tropVol (topTrunk (tconv V)) = tropVol (tconv V) := by
  have hsub : topTrunk (tconv V) ⊆ tconv V :=
    (closure_mono interior_subset).trans (isClosed_tconv V).closure_eq.subset
  apply le_antisymm (tropVol_mono hsub (volume_chart_tconv_lt_top V).ne)
  have hunion : chartLinearEquiv d '' tconv V ⊆
      (chartLinearEquiv d '' topTrunk (tconv V)) ∪
        (chartLinearEquiv d '' (tconv V \ topTrunk (tconv V))) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxt : x ∈ topTrunk (tconv V)
    · exact Or.inl ⟨x, hxt, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hxt⟩, rfl⟩
  have hle_vol : MeasureTheory.volume (chartLinearEquiv d '' tconv V) ≤
      MeasureTheory.volume (chartLinearEquiv d '' topTrunk (tconv V)) := by
    calc MeasureTheory.volume (chartLinearEquiv d '' tconv V)
        ≤ MeasureTheory.volume ((chartLinearEquiv d '' topTrunk (tconv V)) ∪
            (chartLinearEquiv d '' (tconv V \ topTrunk (tconv V)))) :=
          MeasureTheory.measure_mono hunion
      _ ≤ MeasureTheory.volume (chartLinearEquiv d '' topTrunk (tconv V)) +
            MeasureTheory.volume (chartLinearEquiv d '' (tconv V \ topTrunk (tconv V))) :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (chartLinearEquiv d '' topTrunk (tconv V)) := by
          rw [volume_chart_tconv_sdiff_topTrunk_eq_zero V, add_zero]
  have hfin_tr : MeasureTheory.volume (chartLinearEquiv d '' topTrunk (tconv V)) ≠ ⊤ :=
    ((MeasureTheory.measure_mono (Set.image_mono hsub)).trans_lt
      (volume_chart_tconv_lt_top V)).ne
  rw [tropVol_def, tropVol_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono hfin_tr hle_vol

/-- For any tropical polytope `P`, `tropVol (topTrunk P) = tropVol P`. -/
theorem IsTropicalPolytope.tropVol_topTrunk_eq {d : ℕ} {P : Set (TropProjTorus (d + 1))}
    (hP : IsTropicalPolytope P) :
    tropVol (topTrunk P) = tropVol P := by
  obtain ⟨V, _, rfl⟩ := hP
  exact tropVol_topTrunk_tconv V

/-- Lower bound on the Euclidean volume of a tropical polytope `P` from any maximum inscribed
tropical ball `B_R(P)`: `IsMaxInscribedBall (topTrunk P) x₀ R` holds and
$\mathrm{Vol}(B_R(P)) = (d + 1) R^d \le \mathrm{Vol}(\mathrm{Tr}_{e-1}(P)) = \mathrm{Vol}(P)$. -/
theorem tropVol_ge_of_isMaxInscribedBall {d : ℕ} {P : Set (TropProjTorus (d + 1))}
    (hP : IsTropicalPolytope P) {x₀ : TropProjTorus (d + 1)} {R : ℝ}
    (hmax : IsMaxInscribedBall P x₀ R) :
    IsMaxInscribedBall (topTrunk P) x₀ R ∧
      tropVol (tropBall x₀ R) ≤ tropVol (topTrunk P) ∧
      tropVol (tropBall x₀ R) ≤ tropVol P ∧
      ((d : ℝ) + 1) * R ^ d ≤ tropVol P := by
  obtain ⟨V, hV, rfl⟩ := hP
  have hmax_tr : IsMaxInscribedBall (topTrunk (tconv V)) x₀ R := by
    rw [topTrunk_def, isMaxInscribedBall_closure_interior_iff (isClosed_tconv V)]
    exact hmax
  have hvol_P : tropVol (tropBall x₀ R) ≤ tropVol (tconv V) :=
    tropVol_mono hmax.2.1 (volume_chart_tconv_lt_top V).ne
  have hvol_tr : tropVol (tropBall x₀ R) ≤ tropVol (topTrunk (tconv V)) := by
    rwa [tropVol_topTrunk_tconv V]
  refine ⟨hmax_tr, hvol_tr, hvol_P, ?_⟩
  rwa [tropVol_tropBall x₀ hmax.1.le] at hvol_P

/-- Every tropical polytope `P` in `TropProjTorus (d + 1)` (`1 ≤ d`, including `2 ≤ d`, i.e.
`e ≥ 3`) with nonempty top-dimensional trunk `topTrunk P` admits a maximum inscribed tropical ball
`B_R(P)` contained in `topTrunk P` whose Euclidean volume bounds `tropVol P` from below. -/
theorem exists_isMaxInscribedBall_topTrunk_and_tropVol_ge {d : ℕ} (hd : 1 ≤ d)
    {P : Set (TropProjTorus (d + 1))} (hP : IsTropicalPolytope P)
    (htr : (topTrunk P).Nonempty) :
    ∃ (x₀ : TropProjTorus (d + 1)) (R : ℝ),
      IsMaxInscribedBall (topTrunk P) x₀ R ∧
        IsMaxInscribedBall P x₀ R ∧
        tropVol (tropBall x₀ R) ≤ tropVol (topTrunk P) ∧
        tropVol (tropBall x₀ R) ≤ tropVol P := by
  obtain ⟨V, hV, rfl⟩ := hP
  have hint : (interior (tconv V)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [topTrunk_def, hemp, closure_empty] at htr
    exact Set.not_nonempty_empty htr
  obtain ⟨x₀, R, hmax⟩ := exists_isMaxInscribedBall_of_isCompact (by omega : 2 ≤ d + 1)
    (isCompact_tconv V) (isClosed_tconv V) (isTropConvex_tconv V) hint
  have hb := tropVol_ge_of_isMaxInscribedBall ⟨V, hV, rfl⟩ hmax
  exact ⟨x₀, R, hb.1, hmax, hb.2.1, hb.2.2.1⟩

/-! ### 2. Monte Carlo Volume Estimator and Acceptance Rate Lower Bound -/

/-- Number `C` of sampled points `pts : Fin I → TropProjTorus e` falling inside `P`. -/
noncomputable def mcHitCount {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) : ℕ := by
  classical exact (Finset.univ.filter (fun k : Fin I ↦ pts k ∈ P)).card

theorem mcHitCount_def {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) :
    mcHitCount P pts =
      by classical exact (Finset.univ.filter (fun k : Fin I ↦ pts k ∈ P)).card := rfl

/-- Empirical hit proportion `p = C / I` of `I` sampled points falling inside `P`. -/
noncomputable def mcProportion {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) : ℝ :=
  (mcHitCount P pts : ℝ) / (I : ℝ)

theorem mcProportion_def {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) :
    mcProportion P pts = (mcHitCount P pts : ℝ) / (I : ℝ) := rfl

@[simp, grind =]
theorem mcProportion_apply {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) :
    mcProportion P pts = (mcHitCount P pts : ℝ) / (I : ℝ) := rfl

/-- Monte Carlo volume estimator `p * tropVol (tropBall y₀ r)` of `P` obtained by sampling `I`
points from an enclosing tropical ball `tropBall y₀ r`. -/
noncomputable def mcVolEstimate {d I : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) (pts : Fin I → TropProjTorus (d + 1)) : ℝ :=
  mcProportion P pts * tropVol (tropBall y₀ r)

theorem mcVolEstimate_def {d I : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) (pts : Fin I → TropProjTorus (d + 1)) :
    mcVolEstimate P y₀ r pts = mcProportion P pts * tropVol (tropBall y₀ r) := rfl

@[simp, grind =]
theorem mcVolEstimate_apply {d I : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) (pts : Fin I → TropProjTorus (d + 1)) :
    mcVolEstimate P y₀ r pts = mcProportion P pts * tropVol (tropBall y₀ r) := rfl

/-- Hit count bound `mcHitCount P pts ≤ I`. -/
theorem mcHitCount_le {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) :
    mcHitCount P pts ≤ I := by
  classical
  rw [mcHitCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- For any sample size `I`, `mcProportion P pts ∈ [0, 1]`. -/
theorem mcProportion_mem_Icc {e I : ℕ} (P : Set (TropProjTorus e))
    (pts : Fin I → TropProjTorus e) :
    mcProportion P pts ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, mcProportion_def]
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · simp
  · refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hI)).mpr ?_⟩
    exact_mod_cast mcHitCount_le P pts

/-- The Monte Carlo volume estimator always lies in `[0, tropVol (tropBall y₀ r)]`. -/
theorem mcVolEstimate_mem_Icc {d I : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) (pts : Fin I → TropProjTorus (d + 1)) :
    mcVolEstimate P y₀ r pts ∈ Set.Icc 0 (tropVol (tropBall y₀ r)) := by
  obtain ⟨h0, h1⟩ := mcProportion_mem_Icc P pts
  have hvol := tropVol_nonneg (tropBall y₀ r)
  rw [Set.mem_Icc, mcVolEstimate_def]
  exact ⟨mul_nonneg h0 hvol, (mul_le_mul_of_nonneg_right h1 hvol).trans_eq (one_mul _)⟩

/-- Exact analytic acceptance rate `A(P) = Vol(P) / Vol(B_r(P))` of uniform rejection sampling from
an enclosing ball `tropBall y₀ r`. -/
noncomputable def acceptanceRate {d : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) : ℝ :=
  tropVol P / tropVol (tropBall y₀ r)

theorem acceptanceRate_def {d : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) :
    acceptanceRate P y₀ r = tropVol P / tropVol (tropBall y₀ r) := rfl

@[simp, grind =]
theorem acceptanceRate_apply {d : ℕ} (P : Set (TropProjTorus (d + 1)))
    (y₀ : TropProjTorus (d + 1)) (r : ℝ) :
    acceptanceRate P y₀ r = tropVol P / tropVol (tropBall y₀ r) := rfl

/-- Exact ratio of the Euclidean volumes of two tropical balls in `TropProjTorus (d + 1)`:
$\mathrm{Vol}(B_l(x_0)) / \mathrm{Vol}(B_k(y_0)) = (l / k)^d$ whenever `0 ≤ l` and `0 < k`. -/
theorem tropVol_tropBall_div_tropVol_tropBall {d : ℕ}
    (x₀ y₀ : TropProjTorus (d + 1)) {l k : ℝ} (hl : 0 ≤ l) (hk : 0 < k) :
    tropVol (tropBall x₀ l) / tropVol (tropBall y₀ k) = (l / k) ^ d := by
  rw [tropVol_tropBall x₀ hl, tropVol_tropBall y₀ hk.le]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hd1, div_pow]

/-- Lower and upper bounds on the sampling acceptance rate `A(P)` from a minimum enclosing tropical
ball `B_r(P)` and a maximum inscribed tropical ball `B_R(P)` in `TropProjTorus (d + 1)` (`1 ≤ d`,
i.e. ambient dimension `e = d + 1 ≥ 2`):
`R ≤ r`, `(R / r) ^ d ≤ acceptanceRate P y₀ r`, and `acceptanceRate P y₀ r ≤ 1`. -/
theorem acceptanceRate_ge_pow_div {d : ℕ} (hd : 1 ≤ d) {P : Set (TropProjTorus (d + 1))}
    {y₀ x₀ : TropProjTorus (d + 1)} {r R : ℝ}
    (henc : IsMinEnclosingBall P y₀ r) (hinsc : IsMaxInscribedBall P x₀ R) :
    R ≤ r ∧ (R / r) ^ d ≤ acceptanceRate P y₀ r ∧ acceptanceRate P y₀ r ≤ 1 := by
  have he2 : 2 ≤ d + 1 := by omega
  have hsub_balls : tropBall x₀ R ⊆ tropBall y₀ r := hinsc.2.1.trans henc.2.1
  have hR_le_r : R ≤ r := by
    have hmin_R := isMinEnclosingBall_tropBall he2 x₀ hinsc.1.le
    exact hmin_R.2.2 y₀ r henc.1 hsub_balls
  have hr_pos : 0 < r := hinsc.1.trans_le hR_le_r
  have hvol_pos : 0 < tropVol (tropBall y₀ r) := tropVol_tropBall_pos y₀ hr_pos
  have hvol_lb : tropVol (tropBall x₀ R) ≤ tropVol P :=
    tropVol_mono hinsc.2.1
      ((MeasureTheory.measure_mono (Set.image_mono henc.2.1)).trans_lt
        (volume_chart_tropBall_lt_top y₀ r)).ne
  have hvol_ub : tropVol P ≤ tropVol (tropBall y₀ r) :=
    tropVol_le_of_subset_tropBall henc.2.1
  refine ⟨hR_le_r, ?_, (div_le_one hvol_pos).mpr hvol_ub⟩
  rw [acceptanceRate_def, ← tropVol_tropBall_div_tropVol_tropBall x₀ y₀ hinsc.1.le hr_pos]
  exact div_le_div_of_nonneg_right hvol_lb hvol_pos.le

/-! ### 3. Worked Volume and Acceptance-Rate Benchmarks in Dimensions 3 and 4 -/

private lemma rawTropDist_fin4_eq (v w : Fin 4 → ℝ) :
    rawTropDist v w = max (v 0 - w 0) (max (v 1 - w 1) (max (v 2 - w 2) (v 3 - w 3))) -
      min (v 0 - w 0) (min (v 1 - w 1) (min (v 2 - w 2) (v 3 - w 3))) := by
  rw [rawTropDist_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ v i - w i) =
      max (v 0 - w 0) (max (v 1 - w 1) (max (v 2 - w 2) (v 3 - w 3))) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
      fin_cases i
      exacts [le_max_left _ _, le_max_of_le_right (le_max_left _ _),
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
        le_max_of_le_right (le_max_of_le_right (le_max_right _ _))])
      (max_le (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 0))
        (max_le (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 1))
          (max_le (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 2))
            (Finset.le_sup' (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 3)))))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ v i - w i) =
      min (v 0 - w 0) (min (v 1 - w 1) (min (v 2 - w 2) (v 3 - w 3))) :=
    le_antisymm (le_min (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 0))
        (le_min (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 1))
          (le_min (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 2))
            (Finset.inf'_le (fun i : Fin 4 ↦ v i - w i) (Finset.mem_univ 3)))))
      (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i
        exacts [min_le_left _ _, min_le_of_right_le (min_le_left _ _),
          min_le_of_right_le (min_le_of_right_le (min_le_left _ _)),
          min_le_of_right_le (min_le_of_right_le (min_le_right _ _))])
  rw [hsup, hinf]

private lemma ex311Mat_eq :
    ex311Matrix = Matrix.of ![![0, 0, 0, 0], ![0, 1, 1, 2], ![0, 3, 2, 5], ![0, 1, 5, 10]] := rfl

private lemma ex311Verts_raw :
    ex311Vertices =
      by classical exact
        Finset.univ.image (fun i : Fin 4 ↦ mkProj (fun j ↦ ex311Matrix j i)) := rfl

private lemma ex311Verts_eq [DecidableEq (TropProjTorus 4)] :
    ex311Vertices = Finset.univ.image (fun i : Fin 4 ↦ mkProj (fun j ↦ ex311Matrix j i)) := by
  ext y; rw [ex311Verts_raw]; simp

private lemma ex310Verts_nonempty : ex310Vertices.Nonempty :=
  ⟨mkProj ![0, -2, 5], mem_ex310Vertices_iff.mpr (Or.inl rfl)⟩

private lemma ex310_eq_planarQuad : ex310Vertices = planarQuadVertices := by
  ext y; rw [mem_ex310Vertices_iff, mem_planarQuadVertices_iff]; tauto

/-- Minimum enclosing tropical ball of `tconv ex311Vertices` in `TropProjTorus 4`:
`tropBall (mkProj ![0, 1, 3, 5]) 5` is a minimum enclosing ball (`r = 5`) with volume `500`. -/
theorem ex311_isMinEnclosingBall :
    IsMinEnclosingBall (tconv ex311Vertices) (mkProj ![0, 1, 3, 5]) 5 ∧
      minEnclosingRadius (tconv ex311Vertices) = 5 ∧
      tropVol (tropBall (mkProj (![0, 1, 3, 5] : Fin 4 → ℝ)) 5) = 500 := by
  classical
  have hmem : ∀ i : Fin 4, mkProj (fun j ↦ ex311Matrix j i) ∈ ex311Vertices := fun i ↦ by
    rw [ex311Verts_eq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have henc : ∀ v ∈ ex311Vertices, tropDist (mkProj ![0, 1, 3, 5]) v ≤ 5 := by
    intro v hv
    rw [ex311Verts_eq] at hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    fin_cases i <;> (rw [tropDist_mkProj, rawTropDist_fin4_eq, ex311Mat_eq]; norm_num)
  have hpair : tropDist (mkProj fun j ↦ ex311Matrix j 0)
      (mkProj fun j ↦ ex311Matrix j 3) = 2 * (5 : ℝ) := by
    rw [tropDist_mkProj, rawTropDist_fin4_eq, ex311Mat_eq]; norm_num
  have hmin := isMinEnclosingBall_of_enclosing_of_exists_pair henc (hmem 0) (hmem 3) hpair
  have hvol : tropVol (tropBall (mkProj (![0, 1, 3, 5] : Fin 4 → ℝ)) 5) = 500 := by
    rw [tropVol_tropBall (d := 3) _ (by norm_num)]; norm_num
  exact ⟨hmin, hmin.eq_minEnclosingRadius.symm, hvol⟩

/-- Volume bounds (`0.5 ≤ Vol(P) ≤ 500`) and acceptance-rate lower bound (`1 / 1000 ≤ A(P)`) for
the `4`-dimensional tropical simplex `tconv ex311Vertices`. -/
theorem ex45_volume_and_acceptance_bounds :
    tropVol (tropBall (mkProj (![0, 1 / 2, 2, 6] : Fin 4 → ℝ)) (1 / 2)) = 1 / 2 ∧
      tropVol (tropBall (mkProj (![0, 1, 3, 5] : Fin 4 → ℝ)) 5) = 500 ∧
      1 / 2 ≤ tropVol (tconv ex311Vertices) ∧
      tropVol (tconv ex311Vertices) ≤ 500 ∧
      1 / 1000 ≤ acceptanceRate (tconv ex311Vertices) (mkProj ![0, 1, 3, 5]) 5 := by
  have hinsc : IsMaxInscribedBall (tconv ex311Vertices) (mkProj ![0, 1 / 2, 2, 6]) (1 / 2) :=
    (ex311_isMaxInscribedBall_iff 6).mpr (by norm_num)
  obtain ⟨henc, _, hvol_r⟩ := ex311_isMinEnclosingBall
  have hP : IsTropicalPolytope (tconv ex311Vertices) := by
    classical
    refine ⟨ex311Vertices, ⟨mkProj (fun j ↦ ex311Matrix j 0), ?_⟩, rfl⟩
    rw [ex311Verts_eq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have hvol_R : tropVol (tropBall (mkProj (![0, 1 / 2, 2, 6] : Fin 4 → ℝ)) (1 / 2)) = 1 / 2 := by
    rw [tropVol_tropBall (d := 3) _ (by norm_num)]; norm_num
  have hlb := (tropVol_ge_of_isMaxInscribedBall hP hinsc).2.2.1
  have hub := (tropVol_le_of_isMinEnclosingBall henc).1
  have hacc := (acceptanceRate_ge_pow_div (d := 3) (by decide) henc hinsc).2.1
  exact ⟨hvol_R, hvol_r, by linarith, by linarith, by norm_num at hacc; exact hacc⟩

/-- Volume bounds (`3 ≤ Vol(P) ≤ 48`) and acceptance-rate lower bound (`1 / 16 ≤ A(P)`) for the
`3`-dimensional non-convex tropical polytope `tconv ex310Vertices`. -/
theorem ex47_volume_and_acceptance_bounds :
    IsMinEnclosingBall (tconv ex310Vertices) (mkProj ![0, 0, 3]) 4 ∧
      tropVol (tropBall (mkProj (![0, -1, 4] : Fin 3 → ℝ)) 1) = 3 ∧
      tropVol (tropBall (mkProj (![0, 0, 3] : Fin 3 → ℝ)) 4) = 48 ∧
      3 ≤ tropVol (tconv ex310Vertices) ∧
      tropVol (tconv ex310Vertices) ≤ 48 ∧
      1 / 16 ≤ acceptanceRate (tconv ex310Vertices) (mkProj ![0, 0, 3]) 4 := by
  classical
  have henc : IsMinEnclosingBall (tconv ex310Vertices) (mkProj ![0, 0, 3]) 4 := by
    rw [ex310_eq_planarQuad]; exact isMinEnclosingBall_tconv_planarQuadVertices.2.2.1
  have hinsc := ex310_isMaxInscribedBall
  have hP : IsTropicalPolytope (tconv ex310Vertices) := ⟨ex310Vertices, ex310Verts_nonempty, rfl⟩
  have hvol_R : tropVol (tropBall (mkProj (![0, -1, 4] : Fin 3 → ℝ)) 1) = 3 := by
    rw [tropVol_tropBall (d := 2) _ (by norm_num)]; norm_num
  have hvol_r : tropVol (tropBall (mkProj (![0, 0, 3] : Fin 3 → ℝ)) 4) = 48 :=
    tropVol_tropBall_dim3_rad4 _
  have hlb := (tropVol_ge_of_isMaxInscribedBall hP hinsc).2.2.1
  have hub := (tropVol_le_of_isMinEnclosingBall henc).1
  have hacc := (acceptanceRate_ge_pow_div (d := 2) (by decide) henc hinsc).2.1
  exact ⟨henc, hvol_R, hvol_r, by linarith, by linarith, by norm_num at hacc; exact hacc⟩

/-! ### 4. Rounding Tropical Polytopes and Simplices via Classical Extreme Points -/

/-- For any closed set `P` contained in a tropical ball, removing tentacles never increases the
minimum enclosing radius: `minEnclosingRadius (topTrunk P) ≤ minEnclosingRadius P`. -/
theorem minEnclosingRadius_topTrunk_le {e : ℕ} [NeZero e] {P : Set (TropProjTorus e)}
    (hP_closed : IsClosed P)
    (hbdd : ∃ (y₀ : TropProjTorus e) (r : ℝ), 0 ≤ r ∧ P ⊆ tropBall y₀ r) :
    minEnclosingRadius (topTrunk P) ≤ minEnclosingRadius P :=
  minEnclosingRadius_mono ((closure_mono interior_subset).trans hP_closed.closure_eq.subset) hbdd

/-- Rounding a tropical polytope `P` to `topTrunk P` yields an enclosing radius `k ≤ r` and
enclosing-ball volume `tropVol (tropBall y₁ k) ≤ tropVol (tropBall y₂ r)`, increasing the
acceptance rate whenever `0 < k`. -/
theorem tropVol_minEnclosingBall_topTrunk_le {d : ℕ} {P : Set (TropProjTorus (d + 1))}
    (hP : IsTropicalPolytope P) {y₁ y₂ : TropProjTorus (d + 1)} {k r : ℝ}
    (henc_tr : IsMinEnclosingBall (topTrunk P) y₁ k)
    (henc_P : IsMinEnclosingBall P y₂ r) :
    k ≤ r ∧
      tropVol (tropBall y₁ k) ≤ tropVol (tropBall y₂ r) ∧
      (0 < k → acceptanceRate P y₂ r ≤ acceptanceRate (topTrunk P) y₁ k) := by
  obtain ⟨V, hV, rfl⟩ := hP
  have hsub : topTrunk (tconv V) ⊆ tconv V :=
    (closure_mono interior_subset).trans (isClosed_tconv V).closure_eq.subset
  have hkr : k ≤ r := henc_tr.2.2 y₂ r henc_P.1 (hsub.trans henc_P.2.1)
  have hvol_le : tropVol (tropBall y₁ k) ≤ tropVol (tropBall y₂ r) := by
    rw [tropVol_tropBall y₁ henc_tr.1, tropVol_tropBall y₂ henc_P.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ henc_tr.1 hkr d) (by positivity)
  refine ⟨hkr, hvol_le, fun hk_pos ↦ ?_⟩
  rw [acceptanceRate_def, acceptanceRate_def, tropVol_topTrunk_tconv V]
  exact div_le_div_of_nonneg_left (tropVol_nonneg (tconv V))
    (tropVol_tropBall_pos y₁ hk_pos) hvol_le

/-- For every tropical simplex `P_Δ` in `TropProjTorus e`, its top-dimensional trunk
`topTrunk P_Δ` is classically `ℝ`-convex. -/
theorem convex_topTrunk_of_isTropicalSimplex {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} (hP : IsTropicalSimplex P) :
    Convex ℝ (topTrunk P) := by
  classical
  rcases (interior P).eq_empty_or_nonempty with hemp | hint
  · rw [topTrunk_def, hemp, closure_empty]; exact convex_empty
  · obtain ⟨V', hmin, hcard⟩ := hP
    let φ : Fin e ≃ V' := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let A : Matrix (Fin e) (Fin e) ℝ := fun j i ↦ normVec (φ i).1 j
    have hV' : (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)) = V' := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hm : mkProj (fun j ↦ A j i) = (φ i).1 := mkProj_normVec (φ i).1
        rw [hm]; exact (φ i).2
      · intro hx
        refine ⟨φ.symm ⟨x, hx⟩, ?_⟩
        simp [A, mkProj_normVec]
    have hP_eq : P = tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)) := by
      rw [hV', hmin.1]
    rw [hP_eq] at hint ⊢
    obtain ⟨σ, hσ⟩ := (interior_simplex_nonempty_iff_exists_uniquePerm A).mp hint
    rw [topTrunk_def, ← hStarTorusSet_eq_closure_interior_simplex hσ]
    exact convex_hStarTorusSet _

private theorem finite_extremePoints_polyhedron {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    (Set.extremePoints ℝ (TauCeti.polyhedron f c)).Finite := by
  have : Finite (Set ι) := Set.finite_univ_iff.mp Set.finite_univ
  refine Set.Finite.of_injOn (f := TauCeti.activeSet f c) (fun _ _ ↦ Set.mem_univ _)
    (fun x hx y _ hact ↦ ?_) Set.finite_univ
  have hx' := (TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2
  refine sub_eq_zero.mp (hx' (x - y) fun j hj ↦ ?_)
  rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp (hact ▸ hj), sub_self]

private def hStarDual {e : ℕ} [NeZero e]
    (p : {q : Fin e × Fin e // q.1 ≠ q.2}) : Module.Dual ℝ (TropProjTorus e) where
  toFun x := normVec x p.1.1 - normVec x p.1.2
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

private lemma hStarTorusSet_eq_polyhedron {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    hStarTorusSet m =
      TauCeti.polyhedron hStarDual
        (fun p : {q : Fin e × Fin e // q.1 ≠ q.2} ↦ m p.1.1 p.1.2) := by
  ext x
  rw [mem_hStarTorusSet_iff, TauCeti.mem_polyhedron]
  constructor
  · intro hx ⟨⟨i, j⟩, hij⟩
    change m i j ≤ normVec x i - normVec x j
    linarith [hx i j hij]
  · intro hx i j hij
    have hp : m i j ≤ normVec x i - normVec x j := hx ⟨(i, j), hij⟩
    linarith

/-- Every `hStarTorusSet m` has finitely many classical extreme points. -/
theorem finite_extremePoints_hStarTorusSet {e : ℕ} [NeZero e] (m : Matrix (Fin e) (Fin e) ℝ) :
    (Set.extremePoints ℝ (hStarTorusSet m)).Finite := by
  rw [hStarTorusSet_eq_polyhedron m]
  exact finite_extremePoints_polyhedron _ _

/-- For every tropical simplex `P_Δ`, `topTrunk P_Δ` has finitely many classical extreme points and
equals their classical convex hull `convexHull ℝ (Set.extremePoints ℝ (topTrunk P_Δ))`. -/
theorem convexHull_extremePoints_topTrunk_of_isTropicalSimplex {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} (hP : IsTropicalSimplex P) :
    (Set.extremePoints ℝ (topTrunk P)).Finite ∧
      convexHull ℝ (Set.extremePoints ℝ (topTrunk P)) = topTrunk P := by
  classical
  rcases (interior P).eq_empty_or_nonempty with hemp | hint
  · rw [topTrunk_def, hemp, closure_empty, extremePoints_empty, convexHull_empty]
    exact ⟨Set.finite_empty, rfl⟩
  · obtain ⟨V', hmin, hcard⟩ := hP
    let φ : Fin e ≃ V' := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let A : Matrix (Fin e) (Fin e) ℝ := fun j i ↦ normVec (φ i).1 j
    have hV' : (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)) = V' := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hm : mkProj (fun j ↦ A j i) = (φ i).1 := mkProj_normVec (φ i).1
        rw [hm]; exact (φ i).2
      · intro hx
        refine ⟨φ.symm ⟨x, hx⟩, ?_⟩
        simp [A, mkProj_normVec]
    have hP_eq : P = tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)) := by
      rw [hV', hmin.1]
    rw [hP_eq] at hint ⊢
    obtain ⟨σ, hσ⟩ := (interior_simplex_nonempty_iff_exists_uniquePerm A).mp hint
    let m := simplexWeightMatrix (reorderedMatrix A σ)
    have htr_eq : topTrunk (tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i))) =
        hStarTorusSet m := by
      rw [topTrunk_def, hStarTorusSet_eq_closure_interior_simplex hσ]
    rw [htr_eq]
    have hfin := finite_extremePoints_hStarTorusSet m
    refine ⟨hfin, ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
    let ψ := chartContinuousLinearEquiv d
    have hcomp_im : IsCompact (ψ '' hStarTorusSet m) := by
      have hcomp_tr : IsCompact (hStarTorusSet m) :=
        (isCompact_tconv _).of_isClosed_subset (isClosed_hStarTorusSet m)
          (hStarTorusSet_subset_simplex A σ)
      exact hcomp_tr.image ψ.continuous
    have hconv_im : Convex ℝ (ψ '' hStarTorusSet m) :=
      (convex_hStarTorusSet m).linear_image ψ.toLinearMap
    have hkm := closure_convexHull_extremePoints hcomp_im hconv_im
    rw [← image_extremePoints ψ (hStarTorusSet m)] at hkm
    have hfin_im : (ψ '' Set.extremePoints ℝ (hStarTorusSet m)).Finite :=
      hfin.image _
    rw [(hfin_im.isClosed_convexHull ℝ).closure_eq] at hkm
    have himg_ch : ψ '' convexHull ℝ (Set.extremePoints ℝ (hStarTorusSet m)) =
        convexHull ℝ (ψ '' Set.extremePoints ℝ (hStarTorusSet m)) :=
      ψ.toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull _
    rw [← himg_ch] at hkm
    exact ψ.injective.image_injective hkm

/-- Every classical extreme point of `topTrunk (tconv V_A)` for a non-singular simplex matrix `A`
(`HasUniqueTropDetPerm A σ`) is a `0`-dimensional covector cell `{x} ∈ covectorDecomp V_A` of the
min-tropical hyperplane arrangement `\mathcal{A}^{\min}(V_A)`. -/
theorem singleton_mem_covectorDecomp_of_mem_extremePoints_topTrunk {e : ℕ} [NeZero e]
    [DecidableEq (TropProjTorus e)] {A : Matrix (Fin e) (Fin e) ℝ} {σ : Equiv.Perm (Fin e)}
    (hσ : HasUniqueTropDetPerm A σ) {x : TropProjTorus e}
    (hx : x ∈ Set.extremePoints ℝ
      (topTrunk (tconv (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i))))) :
    ({x} : Set (TropProjTorus e)) ∈
      covectorDecomp (Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)) := by
  let V_A := Finset.univ.image fun i : Fin e ↦ mkProj (fun j ↦ A j i)
  let A' := reorderedMatrix A σ
  let m := simplexWeightMatrix A'
  have htr_eq : topTrunk (tconv V_A) = hStarTorusSet m := by
    rw [topTrunk_def, hStarTorusSet_eq_closure_interior_simplex hσ]
  rw [htr_eq] at hx
  have hx_poly := hx
  rw [hStarTorusSet_eq_polyhedron m, TauCeti.mem_extremePoints_polyhedron_iff] at hx_poly
  let S_x : TropProjTorus e → Finset (Fin e) := fun v ↦
    by classical exact Finset.univ.filter (fun k : Fin e ↦ x ∈ closedMinSector (-v) k)
  have hS_ne : ∀ v ∈ V_A, (S_x v).Nonempty := fun v _ ↦ by
    classical
    have huniv := Set.eq_univ_iff_forall.mp (iUnion_closedMinSector_eq_univ (-v)) x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp huniv
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let w : Fin e → TropProjTorus e := fun j ↦ mkProj (fun k ↦ A' k j)
  have hw_mem : ∀ j : Fin e, w j ∈ V_A := fun j ↦
    Finset.mem_image.mpr ⟨σ.symm j, Finset.mem_univ _, rfl⟩
  have hw_neg_rep : ∀ j : Fin e, mkProj (fun k ↦ -A' k j) = -w j := fun j ↦ by
    change mkProj (-fun k ↦ A' k j) = -mkProj (fun k ↦ A' k j); exact map_neg _ _
  have hj_mem_Sx : ∀ j : Fin e, j ∈ S_x (w j) := fun j ↦ by
    classical
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rw [mem_closedMinSector_of_reps (hw_neg_rep j) (mkProj_normVec x)]
    intro i hij
    have hle := mem_hStarTorusSet_iff.mp hx.1 i j hij
    simp only [m, simplexWeightMatrix_apply] at hle
    linarith
  have hcell_eq : covectorCell V_A S_x = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      have hker := hx_poly.2 (y - x) fun p hp ↦ ?_
      · exact eq_of_sub_eq_zero hker
      · rcases p with ⟨⟨i, j⟩, hij⟩
        have hact : normVec x i - normVec x j = A' i j - A' j j := by
          simpa [hStarDual, m] using TauCeti.mem_activeSet.mp hp
        have hi_Sx : i ∈ S_x (w j) := by
          classical
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          rw [mem_closedMinSector_of_reps (hw_neg_rep j) (mkProj_normVec x)]
          intro k hki
          by_cases hkj : k = j
          · subst hkj; linarith
          · have hkj' := mem_hStarTorusSet_iff.mp hx.1 k j hkj
            simp only [m, simplexWeightMatrix_apply] at hkj'
            linarith
        have hy_j := mem_covectorCell_iff.mp hy (w j) (hw_mem j) j (hj_mem_Sx j)
        have hy_i := mem_covectorCell_iff.mp hy (w j) (hw_mem j) i hi_Sx
        rw [mem_closedMinSector_of_reps (hw_neg_rep j) (mkProj_normVec y)] at hy_j hy_i
        have h1 := hy_j i hij
        have h2 := hy_i j hij.symm
        change (normVec (y - x) i - normVec (y - x) j) = 0
        simp only [map_sub, Pi.sub_apply]
        linarith
    · rw [Set.singleton_subset_iff, mem_covectorCell_iff]
      intro v _ k hk
      classical exact (Finset.mem_filter.mp hk).2
  refine mem_covectorDecomp_iff.mpr ⟨mem_covectorCells_iff.mpr
    ⟨Set.singleton_nonempty x, S_x, hS_ne, hcell_eq.symm⟩, tropDist 0 x, ?_⟩
  rw [Set.singleton_subset_iff, mem_tropBall_iff]

/-- Correctness of tropical-simplex rounding: for any tropical simplex `P_Δ`, a tropical ball
encloses (respectively, is a minimum enclosing ball of) `topTrunk P_Δ` if and only if it encloses
(respectively, is a minimum enclosing ball of) the finite set of classical extreme points of
`topTrunk P_Δ` (or equivalently its tropical convex hull). -/
theorem isMinEnclosingBall_topTrunk_iff_extremePoints {e : ℕ} [NeZero e]
    {P : Set (TropProjTorus e)} (hP : IsTropicalSimplex P)
    (y₀ : TropProjTorus e) (k : ℝ) :
    let E := (convexHull_extremePoints_topTrunk_of_isTropicalSimplex hP).1.toFinset
    (topTrunk P ⊆ tropBall y₀ k ↔ Set.extremePoints ℝ (topTrunk P) ⊆ tropBall y₀ k) ∧
      (IsMinEnclosingBall (topTrunk P) y₀ k ↔
        IsMinEnclosingBall (Set.extremePoints ℝ (topTrunk P)) y₀ k) ∧
      (IsMinEnclosingBall (topTrunk P) y₀ k ↔
        IsMinEnclosingBall (tconv E) y₀ k) := by
  intro E
  have hch := (convexHull_extremePoints_topTrunk_of_isTropicalSimplex hP).2
  have hsub_iff : ∀ (y : TropProjTorus e) (r : ℝ),
      topTrunk P ⊆ tropBall y r ↔ Set.extremePoints ℝ (topTrunk P) ⊆ tropBall y r := fun y r ↦
    ⟨fun h ↦ extremePoints_subset.trans h,
      fun h ↦ hch ▸ convexHull_min h (convex_tropBall y r)⟩
  have hE_coe : (E : Set (TropProjTorus e)) = Set.extremePoints ℝ (topTrunk P) :=
    Set.Finite.coe_toFinset _
  have htconv_iff : ∀ (y : TropProjTorus e) (r : ℝ),
      tconv E ⊆ tropBall y r ↔ Set.extremePoints ℝ (topTrunk P) ⊆ tropBall y r := fun y r ↦ by
    rw [tconv_subset_tropBall_iff, hE_coe]
  refine ⟨hsub_iff y₀ k, ?_, ?_⟩
  · simp only [isMinEnclosingBall_iff, hsub_iff]
  · simp only [isMinEnclosingBall_iff, hsub_iff, htconv_iff]

/-! ### 5. Worked Rounding Benchmark (`ex410PseudoVertices` and `topTrunk (tconv ex311Vertices)`) -/

private def ex410Vec : Fin 8 → Fin 4 → ℝ
  | 0 => ![0, 0, 1, 4]
  | 1 => ![0, 0, 2, 4]
  | 2 => ![0, 0, 1, 6]
  | 3 => ![0, 0, 2, 7]
  | 4 => ![0, 1, 2, 5]
  | 5 => ![0, 1, 2, 7]
  | 6 => ![0, 1, 3, 5]
  | 7 => ![0, 1, 3, 8]

/-- The `8` classical vertices (`0`-dimensional covector cells) of `topTrunk (tconv ex311Vertices)`
enumerated by double description from `hStarTorusSet` in `TropProjTorus 4`. -/
noncomputable def ex410PseudoVertices : Finset (TropProjTorus 4) := by
  classical
  exact {mkProj ![0, 0, 1, 4], mkProj ![0, 0, 2, 4], mkProj ![0, 0, 1, 6], mkProj ![0, 0, 2, 7],
    mkProj ![0, 1, 2, 5], mkProj ![0, 1, 2, 7], mkProj ![0, 1, 3, 5], mkProj ![0, 1, 3, 8]}

private lemma ex410PseudoVertices_eq_image [DecidableEq (TropProjTorus 4)] :
    ex410PseudoVertices = Finset.univ.image (fun m : Fin 8 ↦ mkProj (ex410Vec m)) := by
  ext y
  have hex : (∃ m : Fin 8, mkProj (ex410Vec m) = y) ↔
      y ∈ ({mkProj ![0, 0, 1, 4], mkProj ![0, 0, 2, 4], mkProj ![0, 0, 1, 6],
        mkProj ![0, 0, 2, 7], mkProj ![0, 1, 2, 5], mkProj ![0, 1, 2, 7],
        mkProj ![0, 1, 3, 5], mkProj ![0, 1, 3, 8]} : Finset (TropProjTorus 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩
      fin_cases m <;> simp [ex410Vec]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  simpa [ex410PseudoVertices] using hex.symm

/-- Exact cardinality `ex410PseudoVertices.card = 8`. -/
theorem card_ex410PseudoVertices : ex410PseudoVertices.card = 8 := by
  classical
  rw [ex410PseudoVertices_eq_image, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 := congr_arg (fun z ↦ normVec z 1) hab
    have h2 := congr_arg (fun z ↦ normVec z 2) hab
    have h3 := congr_arg (fun z ↦ normVec z 3) hab
    fin_cases a <;> fin_cases b <;>
      simp only [ex410Vec, normVec_mkProj_apply, Matrix.cons_val, sub_zero] at h1 h2 h3 <;>
      first | rfl | linarith

private lemma mem_topTrunk_ex311_iff {x : TropProjTorus 4} :
    x ∈ topTrunk (tconv ex311Vertices) ↔
      0 ≤ normVec x 1 ∧ normVec x 1 ≤ 1 ∧
        normVec x 1 + 1 ≤ normVec x 2 ∧ normVec x 2 ≤ normVec x 1 + 2 ∧
        normVec x 1 + 4 ≤ normVec x 3 ∧ normVec x 3 ≤ normVec x 2 + 5 := by
  classical
  rw [ex311Verts_eq, topTrunk_def, ← hStarTorusSet_eq_closure_interior_simplex ex311_realTropDet.1,
    ex311_weightMatrix, mem_hStarTorusSet_iff]
  have h0 : normVec x 0 = 0 := normVec_zero_apply x
  constructor
  · intro hall
    have h10 := hall 1 0 (by decide)
    have h01 := hall 0 1 (by decide)
    have h21 := hall 2 1 (by decide)
    have h12 := hall 1 2 (by decide)
    have h31 := hall 3 1 (by decide)
    have h23 := hall 2 3 (by decide)
    simp only [h0, Matrix.of_apply, Matrix.cons_val] at h10 h01 h21 h12 h31 h23
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.of_apply] <;> linarith

/-- `topTrunk (tconv ex311Vertices)` equals the classical convex hull of `ex410PseudoVertices`. -/
theorem topTrunk_ex311_eq_convexHull_ex410PseudoVertices :
    topTrunk (tconv ex311Vertices) =
      convexHull ℝ (ex410PseudoVertices : Set (TropProjTorus 4)) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hu0, hu1, hv0', hv1', ht0', ht1'⟩ := mem_topTrunk_ex311_iff.mp hx
    let u : ℝ := normVec x 1
    let v : ℝ := normVec x 2 - normVec x 1 - 1
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv1 : v ≤ 1 := by dsimp [v]; linarith
    have hden_pos : 0 < v + 2 := by linarith
    let t : ℝ := (normVec x 3 - (u + 4)) / (v + 2)
    have ht0 : 0 ≤ t := div_nonneg (by dsimp [u]; linarith) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by dsimp [u, v]; linarith)
    let w : Fin 8 → ℝ :=
      ![(1 - u) * (1 - v) * (1 - t),
        (1 - u) * v * (1 - t),
        (1 - u) * (1 - v) * t,
        (1 - u) * v * t,
        u * (1 - v) * (1 - t),
        u * (1 - v) * t,
        u * v * (1 - t),
        u * v * t]
    have hw_nonneg : ∀ m : Fin 8, 0 ≤ w m := fun m ↦ by
      have hu1' : 0 ≤ 1 - u := by dsimp [u]; linarith
      have hv1'' : 0 ≤ 1 - v := by linarith
      have ht1'' : 0 ≤ 1 - t := by linarith
      fin_cases m <;> dsimp [w] <;> positivity
    have hw_sum : ∑ m : Fin 8, w m = 1 := by
      rw [Fin.sum_univ_eight]; dsimp [w]; ring
    have hx_eq : ∑ m : Fin 8, w m • mkProj (ex410Vec m) = x := by
      apply normVec_injective
      ext k
      rw [map_sum, Finset.sum_apply, Fin.sum_univ_eight]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, ex410Vec, normVec_mkProj_apply,
        Matrix.cons_val, sub_zero]
      fin_cases k
      · simp [normVec_zero_apply]
      · dsimp [w, u]; ring
      · dsimp [w, u, v]; ring
      · dsimp [w, u, v, t]
        have hne : normVec x 2 - normVec x 1 - 1 + 2 ≠ 0 := hden_pos.ne'
        field_simp [hne]; ring
    rw [← hx_eq]
    refine (convex_convexHull ℝ _).sum_mem (fun m _ ↦ hw_nonneg m) hw_sum fun m _ ↦
      subset_convexHull ℝ _ ?_
    rw [Finset.mem_coe, ex410PseudoVertices_eq_image]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
  · have htr_conv : Convex ℝ (topTrunk (tconv ex311Vertices)) := by
      rw [ex311Verts_eq, topTrunk_def,
        ← hStarTorusSet_eq_closure_interior_simplex ex311_realTropDet.1]
      exact convex_hStarTorusSet _
    refine convexHull_min (fun p hp ↦ ?_) htr_conv
    rw [Finset.mem_coe, ex410PseudoVertices_eq_image] at hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_topTrunk_ex311_iff]
    fin_cases m <;> norm_num [ex410Vec, normVec_mkProj_apply]

private lemma combo_eq_low {a b y z L : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hy : L ≤ y) (hz : L ≤ z) (hc : a * y + b * z = L) : y = L ∧ z = L := by
  have hsum : a * (y - L) + b * (z - L) = 0 := by
    calc a * (y - L) + b * (z - L) = (a * y + b * z) - (a + b) * L := by ring
      _ = L - 1 * L := by rw [hc, hab]
      _ = 0 := by ring
  refine ⟨le_antisymm ?_ hy, le_antisymm ?_ hz⟩
  · by_contra hlt; push Not at hlt
    linarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hz)]
  · by_contra hlt; push Not at hlt
    linarith [mul_nonneg ha.le (sub_nonneg.mpr hy), mul_pos hb (sub_pos.mpr hlt)]

private lemma combo_eq_high {a b y z U : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hy : y ≤ U) (hz : z ≤ U) (hc : a * y + b * z = U) : y = U ∧ z = U := by
  have hlow := combo_eq_low ha hb hab (neg_le_neg hy) (neg_le_neg hz) (L := -U) (by linarith)
  exact ⟨by linarith [hlow.1], by linarith [hlow.2]⟩

/-- The classical extreme points of `topTrunk (tconv ex311Vertices)` are precisely the `8` elements
of `ex410PseudoVertices`. -/
theorem extremePoints_topTrunk_ex311_eq :
    Set.extremePoints ℝ (topTrunk (tconv ex311Vertices)) =
      (ex410PseudoVertices : Set (TropProjTorus 4)) := by
  classical
  apply Set.Subset.antisymm
  · rw [topTrunk_ex311_eq_convexHull_ex410PseudoVertices]
    exact extremePoints_convexHull_subset
  · intro p hp
    rw [Finset.mem_coe, ex410PseudoVertices_eq_image] at hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_extremePoints_iff_left]
    refine ⟨?_, fun y hy z hz hseg ↦ ?_⟩
    · rw [topTrunk_ex311_eq_convexHull_ex410PseudoVertices]
      apply subset_convexHull ℝ
      rw [Finset.mem_coe, ex410PseudoVertices_eq_image]
      exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
    · obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
      obtain ⟨hy1a, hy1b, hy2a, hy2b, hy3a, hy3b⟩ := mem_topTrunk_ex311_iff.mp hy
      obtain ⟨hz1a, hz1b, hz2a, hz2b, hz3a, hz3b⟩ := mem_topTrunk_ex311_iff.mp hz
      have hc1 := congr_arg (fun q ↦ normVec q 1) heq
      have hc2 := congr_arg (fun q ↦ normVec q 2) heq
      have hc3 := congr_arg (fun q ↦ normVec q 3) heq
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        normVec_mkProj_apply] at hc1 hc2 hc3
      have hcoords : normVec y 1 = ex410Vec m 1 ∧ normVec y 2 = ex410Vec m 2 ∧
          normVec y 3 = ex410Vec m 3 := by
        fin_cases m
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_low ha hb hab hy1a hz1a hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_low ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_low ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_low ha hb hab hy1a hz1a hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_high ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_low ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_low ha hb hab hy1a hz1a hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_low ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_high ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_low ha hb hab hy1a hz1a hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_high ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_high ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_high ha hb hab hy1b hz1b hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_low ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_low ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_high ha hb hab hy1b hz1b hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_low ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_high ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_high ha hb hab hy1b hz1b hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_high ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_low ha hb hab (by linarith) (by linarith) hc3).1⟩
        · simp only [ex410Vec, Matrix.cons_val, sub_zero] at hc1 hc2 hc3 ⊢
          obtain ⟨ey1, ez1⟩ := combo_eq_high ha hb hab hy1b hz1b hc1
          obtain ⟨ey2, ez2⟩ := combo_eq_high ha hb hab (by linarith) (by linarith) hc2
          exact ⟨ey1, ey2, (combo_eq_high ha hb hab (by linarith) (by linarith) hc3).1⟩
      have hm0 : ex410Vec m 0 = 0 := by fin_cases m <;> rfl
      apply normVec_injective
      ext k
      fin_cases k
      · simp
      · simp [normVec_mkProj_apply, hm0, hcoords.1]
      · simp [normVec_mkProj_apply, hm0, hcoords.2.1]
      · simp [normVec_mkProj_apply, hm0, hcoords.2.2]

/-- Every point of `ex410PseudoVertices` is a `0`-dimensional covector cell `{p}` in
`covectorDecomp ex311Vertices`. -/
theorem ex410PseudoVertices_singleton_mem_covectorDecomp :
    ∀ p ∈ ex410PseudoVertices, ({p} : Set (TropProjTorus 4)) ∈ covectorDecomp ex311Vertices := by
  classical
  intro p hp
  have hp_ext : p ∈ Set.extremePoints ℝ (topTrunk (tconv ex311Vertices)) := by
    rw [extremePoints_topTrunk_ex311_eq]; exact hp
  rw [ex311Verts_eq] at hp_ext ⊢
  exact singleton_mem_covectorDecomp_of_mem_extremePoints_topTrunk ex311_realTropDet.1 hp_ext

private lemma not_mem_minTropHyperplane_of_strict_min {e : ℕ} {w u : Fin e → ℝ} (k₀ : Fin e)
    (hstrict : ∀ k : Fin e, k ≠ k₀ → w k₀ + u k₀ < w k + u k) :
    mkProj u ∉ minTropHyperplane (mkProj w) := by
  rw [mem_minTropHyperplane_of_reps rfl rfl]
  rintro ⟨i, j, hij, hi, hj⟩
  by_cases hik : i = k₀
  · subst hik; linarith [hj i, hstrict j hij.symm]
  · linarith [hi k₀, hstrict i hik]

private lemma ex311_strict_min (c d k₀ : Fin 4)
    (h0 : (0 : Fin 4) ≠ k₀ →
      -ex311Matrix k₀ d + ex311Matrix k₀ c < -ex311Matrix 0 d + ex311Matrix 0 c)
    (h1 : (1 : Fin 4) ≠ k₀ →
      -ex311Matrix k₀ d + ex311Matrix k₀ c < -ex311Matrix 1 d + ex311Matrix 1 c)
    (h2 : (2 : Fin 4) ≠ k₀ →
      -ex311Matrix k₀ d + ex311Matrix k₀ c < -ex311Matrix 2 d + ex311Matrix 2 c)
    (h3 : (3 : Fin 4) ≠ k₀ →
      -ex311Matrix k₀ d + ex311Matrix k₀ c < -ex311Matrix 3 d + ex311Matrix 3 c) :
    mkProj (fun j ↦ ex311Matrix j c) ∉ minTropHyperplane (mkProj (-fun j ↦ ex311Matrix j d)) :=
  not_mem_minTropHyperplane_of_strict_min k₀ fun k hk ↦ by
    fin_cases k
    exacts [h0 hk, h1 hk, h2 hk, h3 hk]

private lemma minTropHyperplane_ex311_distinct (a b : Fin 4)
    (heq : minTropHyperplane (-mkProj fun j ↦ ex311Matrix j a) =
      minTropHyperplane (-mkProj fun j ↦ ex311Matrix j b)) : a = b := by
  have hmem_self : mkProj (fun j ↦ ex311Matrix j a) ∈
      minTropHyperplane (-mkProj fun j ↦ ex311Matrix j a) := by
    rw [← map_neg, mem_minTropHyperplane_of_reps rfl rfl]
    exact ⟨0, 1, by decide, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have h_in := heq ▸ hmem_self
  rw [← map_neg] at h_in
  by_contra hne
  fin_cases a <;> fin_cases b
  all_goals try exact hne rfl
  · exact ex311_strict_min 0 1 2 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num) h_in
  · exact ex311_strict_min 0 2 3 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (fun h ↦ absurd rfl h) h_in
  · exact ex311_strict_min 0 3 3 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (fun h ↦ absurd rfl h) h_in
  · exact ex311_strict_min 1 0 0 (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num) h_in
  · exact ex311_strict_min 1 2 3 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (fun h ↦ absurd rfl h) h_in
  · exact ex311_strict_min 1 3 3 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (fun h ↦ absurd rfl h) h_in
  · exact ex311_strict_min 2 0 0 (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num) h_in
  · exact ex311_strict_min 2 1 2 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num) h_in
  · exact ex311_strict_min 2 3 3 (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (fun h ↦ absurd rfl h) h_in
  · exact ex311_strict_min 3 0 0 (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num) h_in
  · exact ex311_strict_min 3 1 0 (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num) h_in
  · exact ex311_strict_min 3 2 0 (fun h ↦ absurd rfl h) (by rw [ex311Mat_eq]; norm_num)
      (by rw [ex311Mat_eq]; norm_num) (by rw [ex311Mat_eq]; norm_num) h_in

/-- The four points `(0, 0, 2, 4)`, `(0, 0, 1, 6)`, `(0, 0, 2, 7)`, and `(0, 1, 3, 8)` of
`ex410PseudoVertices` each lie on `3 = e - 1` distinct hyperplanes of
`minHyperplaneArrangement ex311Vertices` (`IsPseudoVertex ex311Vertices`). -/
theorem ex410_isPseudoVertex_four :
    IsPseudoVertex ex311Vertices (mkProj ![0, 0, 2, 4]) ∧
      IsPseudoVertex ex311Vertices (mkProj ![0, 0, 1, 6]) ∧
      IsPseudoVertex ex311Vertices (mkProj ![0, 0, 2, 7]) ∧
      IsPseudoVertex ex311Vertices (mkProj ![0, 1, 3, 8]) := by
  classical
  let H : Fin 4 → Set (TropProjTorus 4) :=
    fun c ↦ minTropHyperplane (-mkProj fun j ↦ ex311Matrix j c)
  have hH_mem : ∀ c : Fin 4, H c ∈ minHyperplaneArrangement ex311Vertices := fun c ↦ by
    rw [minHyperplaneArrangement_def]
    refine Finset.mem_image.mpr ⟨mkProj (fun j ↦ ex311Matrix j c), ?_, rfl⟩
    rw [ex311Verts_eq]; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
  have hH_inj : Function.Injective H := minTropHyperplane_ex311_distinct
  have check_pt : ∀ (m : Fin 8) (s : Finset (Fin 4)),
      s.card = 3 → (∀ c ∈ s, mkProj (ex410Vec m) ∈ H c) →
      IsPseudoVertex ex311Vertices (mkProj (ex410Vec m)) := by
    intro m s hcard hinc
    rw [isPseudoVertex_iff]
    have htr_sub : topTrunk (tconv ex311Vertices) ⊆ tconv ex311Vertices :=
      (closure_mono interior_subset).trans (isClosed_tconv _).closure_eq.subset
    have hm_in : mkProj (ex410Vec m) ∈ tconv ex311Vertices := by
      apply htr_sub
      rw [topTrunk_ex311_eq_convexHull_ex410PseudoVertices]
      apply subset_convexHull ℝ
      rw [Finset.mem_coe, ex410PseudoVertices_eq_image]
      exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
    refine ⟨hm_in, ?_⟩
    have hsub_f : s.image H ⊆
        (minHyperplaneArrangement ex311Vertices).filter (fun K ↦ mkProj (ex410Vec m) ∈ K) := by
      intro K hK
      obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp hK
      exact Finset.mem_filter.mpr ⟨hH_mem c, hinc c hcs⟩
    have hle := Finset.card_le_card hsub_f
    rw [Finset.card_image_of_injective _ hH_inj, hcard] at hle
    exact hle
  have mk_mem_H : ∀ (u : Fin 4 → ℝ) (c i j : Fin 4), i ≠ j →
      (∀ k : Fin 4, -ex311Matrix i c + u i ≤ -ex311Matrix k c + u k) →
      (∀ k : Fin 4, -ex311Matrix j c + u j ≤ -ex311Matrix k c + u k) →
      mkProj u ∈ H c := fun u c i j hij hi hj ↦ by
    dsimp [H]; rw [← map_neg, mem_minTropHyperplane_of_reps rfl rfl]
    exact ⟨i, j, hij, hi, hj⟩
  refine ⟨check_pt 1 {0, 1, 2} (by decide) ?_,
    check_pt 2 {0, 2, 3} (by decide) ?_,
    check_pt 3 {0, 1, 3} (by decide) ?_,
    check_pt 7 {1, 2, 3} (by decide) ?_⟩
  · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact mk_mem_H _ 0 0 1 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 1 1 2 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 2 1 3 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
  · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact mk_mem_H _ 0 0 1 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 2 1 2 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 3 2 3 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
  · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact mk_mem_H _ 0 0 1 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 1 1 2 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 3 2 3 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
  · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact mk_mem_H _ 1 0 1 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 2 0 1 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
    · exact mk_mem_H _ 3 2 3 (by decide)
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])
        (fun k ↦ by rw [ex311Mat_eq]; fin_cases k <;> norm_num [ex410Vec])

/-- Although `mkProj ![0, 1, 2, 5] ∈ ex410PseudoVertices` is a classical extreme point and
`0`-dimensional covector cell of `topTrunk (tconv ex311Vertices)`, it lies in only `1` min-tropical
hyperplane of `minHyperplaneArrangement ex311Vertices` (its own apex) rather than `e - 1 = 3`, so
`¬ IsPseudoVertex ex311Vertices (mkProj ![0, 1, 2, 5])`. -/
theorem ex410_not_all_isPseudoVertex :
    mkProj ![0, 1, 2, 5] ∈ ex410PseudoVertices ∧
      ¬ IsPseudoVertex ex311Vertices (mkProj ![0, 1, 2, 5]) ∧
      ¬ (∀ p ∈ ex410PseudoVertices, IsPseudoVertex ex311Vertices p) := by
  classical
  have hmem : mkProj ![0, 1, 2, 5] ∈ ex410PseudoVertices := by
    rw [ex410PseudoVertices_eq_image]
    exact Finset.mem_image.mpr ⟨4, Finset.mem_univ 4, rfl⟩
  have hnot : ¬ IsPseudoVertex ex311Vertices (mkProj ![0, 1, 2, 5]) := by
    rw [isPseudoVertex_iff]
    rintro ⟨_, hcard⟩
    let H2 : Set (TropProjTorus 4) := minTropHyperplane (-mkProj fun j ↦ ex311Matrix j 2)
    have hsub : (minHyperplaneArrangement ex311Vertices).filter
        (fun K ↦ mkProj ![0, 1, 2, 5] ∈ K) ⊆ {H2} := by
      intro K hK
      obtain ⟨hK_arr, hK_in⟩ := Finset.mem_filter.mp hK
      rw [minHyperplaneArrangement_def] at hK_arr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hK_arr
      rw [ex311Verts_eq] at hv
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
      fin_cases c
      · exfalso
        rw [← map_neg] at hK_in
        exact not_mem_minTropHyperplane_of_strict_min 0
          (fun k hk ↦ by rw [ex311Mat_eq]; fin_cases k <;> simp_all) hK_in
      · exfalso
        rw [← map_neg] at hK_in
        exact not_mem_minTropHyperplane_of_strict_min 2
          (fun k hk ↦ by rw [ex311Mat_eq]; fin_cases k <;> simp_all <;> norm_num) hK_in
      · exact Finset.mem_singleton_self H2
      · exfalso
        rw [← map_neg] at hK_in
        exact not_mem_minTropHyperplane_of_strict_min 3
          (fun k hk ↦ by rw [ex311Mat_eq]; fin_cases k <;> simp_all <;> norm_num) hK_in
    have hle1 := (Finset.card_le_card hsub).trans (by simp : ({H2} : Finset _).card ≤ 1)
    omega
  exact ⟨hmem, hnot, fun hall ↦ hnot (hall _ hmem)⟩

/-- Minimum enclosing tropical ball of `topTrunk (tconv ex311Vertices)`:
`tropBall (mkProj ![0, 1 / 2, 2, 6]) 2` is a minimum enclosing tropical ball (`k = 2`), reducing
the enclosing-ball volume from `500` to `32` and raising the guaranteed acceptance-rate lower bound
from `1 / 1000` to `1 / 64`. -/
theorem ex410_isMinEnclosingBall_topTrunk :
    tropDist (mkProj (![0, 0, 1, 4] : Fin 4 → ℝ)) (mkProj ![0, 1, 3, 8]) = 4 ∧
      IsMinEnclosingBall (topTrunk (tconv ex311Vertices)) (mkProj ![0, 1 / 2, 2, 6]) 2 ∧
      minEnclosingRadius (topTrunk (tconv ex311Vertices)) = 2 ∧
      tropVol (tropBall (mkProj (![0, 1 / 2, 2, 6] : Fin 4 → ℝ)) 2) = 32 ∧
      1 / 64 ≤ acceptanceRate (topTrunk (tconv ex311Vertices)) (mkProj ![0, 1 / 2, 2, 6]) 2 := by
  classical
  have hpair : tropDist (mkProj (![0, 0, 1, 4] : Fin 4 → ℝ)) (mkProj ![0, 1, 3, 8]) = 4 := by
    rw [tropDist_mkProj, rawTropDist_fin4_eq]; norm_num
  have hp_enc : ∀ p ∈ ex410PseudoVertices, tropDist (mkProj ![0, 1 / 2, 2, 6]) p ≤ 2 := by
    intro p hp
    rw [ex410PseudoVertices_eq_image] at hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    fin_cases m <;> (rw [tropDist_mkProj, rawTropDist_fin4_eq]; norm_num [ex410Vec])
  have hsub_tr : topTrunk (tconv ex311Vertices) ⊆ tropBall (mkProj ![0, 1 / 2, 2, 6]) 2 := by
    rw [topTrunk_ex311_eq_convexHull_ex410PseudoVertices]
    exact convexHull_min (fun p hp ↦ mem_tropBall_iff.mpr (hp_enc p hp))
      (convex_tropBall _ _)
  have h0_in : mkProj (![0, 0, 1, 4] : Fin 4 → ℝ) ∈ topTrunk (tconv ex311Vertices) := by
    rw [topTrunk_ex311_eq_convexHull_ex410PseudoVertices]
    apply subset_convexHull ℝ
    rw [Finset.mem_coe, ex410PseudoVertices_eq_image]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have h7_in : mkProj (![0, 1, 3, 8] : Fin 4 → ℝ) ∈ topTrunk (tconv ex311Vertices) := by
    rw [topTrunk_ex311_eq_convexHull_ex410PseudoVertices]
    apply subset_convexHull ℝ
    rw [Finset.mem_coe, ex410PseudoVertices_eq_image]
    exact Finset.mem_image.mpr ⟨7, Finset.mem_univ 7, rfl⟩
  have hmin : IsMinEnclosingBall (topTrunk (tconv ex311Vertices))
      (mkProj ![0, 1 / 2, 2, 6]) 2 := by
    rw [isMinEnclosingBall_iff]
    refine ⟨by norm_num, hsub_tr, fun _ r' _ hsub' ↦ ?_⟩
    linarith [half_tropDist_le_of_subset_tropBall hsub' h0_in h7_in]
  have hinsc_tr : IsMaxInscribedBall (topTrunk (tconv ex311Vertices))
      (mkProj ![0, 1 / 2, 2, 6]) (1 / 2) := by
    have hP : IsTropicalPolytope (tconv ex311Vertices) := by
      refine ⟨ex311Vertices, ⟨mkProj (fun j ↦ ex311Matrix j 0), ?_⟩, rfl⟩
      rw [ex311Verts_eq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    exact (tropVol_ge_of_isMaxInscribedBall hP
      ((ex311_isMaxInscribedBall_iff 6).mpr (by norm_num))).1
  have hacc := (acceptanceRate_ge_pow_div (d := 3) (by decide) hmin hinsc_tr).2.1
  exact ⟨hpair, hmin, hmin.eq_minEnclosingRadius.symm, tropVol_tropBall_dim4_rad2 _,
    by norm_num at hacc; exact hacc⟩

end Papers.arxiv_2303_02539
