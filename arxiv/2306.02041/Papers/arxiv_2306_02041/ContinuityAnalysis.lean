module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.Measures

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Measure

/-!
# Continuity Analysis of Auxiliary Operators and Catalogued Convexity Measures

This module formalizes Section 4.3 (lines 369–431) of Abel Douzal and Ferdinand Jacobé de
Naurois, *Continuous Convexity Measures* (arXiv:2306.02041v1), establishing which auxiliary
operators and catalogued convexity measures are continuous or discontinuous with respect to the
Hausdorff metric, together with sharp domain restrictions for `ce` and `volume.real`.

## Main declarations

- **Auxiliary Hausdorff continuity & counterexamples (lines 370–395)**:
  - `ConvexityMeasure.continuous_closedBall_compacts`,
    `ConvexityMeasure.continuous_convexHull_compacts`,
    `ConvexityMeasure.continuous_volumeReal_convexBody`
  - `ConvexityMeasure.not_continuous_volumeReal_compacts`,
    `ConvexityMeasure.not_continuous_volumeReal_nontrivialCompacts`,
    `ConvexityMeasure.not_continuous_sSup_convex_diam`
- **Continuity & discontinuity of `maxdist`, `prob`, `env`, `ci`**:
  - `ConvexityMeasure.continuous_maxdist`,
    `ConvexityMeasure.continuous_maxdist_nontrivial`
  - `ConvexityMeasure.not_continuous_prob`,
    `ConvexityMeasure.not_continuous_prob_nontrivial`
  - `ConvexityMeasure.not_continuousOn_env_pos_hull_volume`,
    `ConvexityMeasure.not_continuous_env`,
    `ConvexityMeasure.not_continuous_env_nontrivial`
  - `ConvexityMeasure.not_continuousOn_ci_pos_volume`,
    `ConvexityMeasure.not_continuous_ci`,
    `ConvexityMeasure.not_continuous_ci_nontrivial`
- **Continuity & dimension-2 discontinuity of `ce`**:
  - `ConvexityMeasure.continuousOn_ce_pos_hull_volume`,
    `ConvexityMeasure.continuous_ce_nontrivial_of_finrank_eq_one`,
    `ConvexityMeasure.continuous_ce_nontrivial_real`,
    `ConvexityMeasure.continuous_ce_nontrivial_euclidean_one`
  - `ConvexityMeasure.not_continuous_ce`,
    `ConvexityMeasure.not_continuous_ce_nontrivial`

## Source correspondence

References to `main_eng.tex` (`arXiv:2306.02041v1`):
- Section 4.3 (lines 370–395): auxiliary continuity claims for balls, convex hulls, Lebesgue
  volume, distance, and suprema over convex subsets.
- Section 4.3 (lines 396–431, summary table at lines 417–431): continuity and discontinuity
  classification of `cihi`, `prob`, `env`, `maxdist`, `ce`, and `ci`.

## Formalization Notes

- Section 4.3 (line 375): the ball map prints `{y ∈ ℝ^n | d(x, y) < r}` (an open ball, which is
  neither compact nor nonempty at `r = 0`), whereas the Hausdorff-continuous compact ball operator
  is the closed ball `NonemptyCompacts.closedBall` (`continuous_closedBall_compacts`).
- Section 4.3 (line 385): Lebesgue volume `volume.real` is claimed to be continuous on
  `NonemptyCompacts`; for `n ≥ 1` it is discontinuous on both `NonemptyCompacts` and
  `NontrivialCompacts` along finite nets converging to `[0, 1]^n`
  (`not_continuous_volumeReal_compacts`, `not_continuous_volumeReal_nontrivialCompacts`), whereas
  it is continuous when restricted to `ConvexBody E` (`continuous_volumeReal_convexBody`).
- Section 4.3 (lines 387–394): the supremum functional `A ↦ sSup (φ '' {E convex ⊆ A})` for a
  continuous real function `φ` is claimed to be continuous on `NontrivialCompacts`; for `n ≥ 1`
  and `φ = Metric.diam` it vanishes on finite sets while equaling `Metric.diam [0, 1]^n ≥ 1` on
  `[0, 1]^n` (`not_continuous_sSup_convex_diam`).
- Section 4.3 (line 407 & line 421): `env` is claimed to be continuous on `NontrivialCompacts`;
  for `n ≥ 1` it is discontinuous on `NonemptyCompacts`, `NontrivialCompacts`, and even on
  `{A | 0 < volume.real (convexHull ℝ A)}` (`not_continuous_env`, `not_continuous_env_nontrivial`,
  `not_continuousOn_env_pos_hull_volume`).
- Section 4.3 (line 411 & line 421): `ce` is claimed to be continuous on `NontrivialCompacts`;
  for `n ≥ 2` it is discontinuous on `NontrivialCompacts` and `NonemptyCompacts` along shrinking
  box boundaries converging to a unit segment (`not_continuous_ce`,
  `not_continuous_ce_nontrivial`), whereas it is continuous on `{A | 0 < volume.real
  (convexHull ℝ A)}` in every dimension (`continuousOn_ce_pos_hull_volume`) and on all of
  `NontrivialCompacts` in dimension `1` (`continuous_ce_nontrivial_real`,
  `continuous_ce_nontrivial_euclidean_one`).
- Section 4.3 (line 413 & line 421): `ci` is claimed to be continuous on sets of positive volume;
  for `n ≥ 1` it is discontinuous on `NonemptyCompacts`, `NontrivialCompacts`, and
  `{A | 0 < volume.real A}` along two half-cubes converging to a full slab
  (`not_continuous_ci`, `not_continuous_ci_nontrivial`, `not_continuousOn_ci_pos_volume`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Part 1: Closed Ball, Convex Hull, and `ConvexBody` Volume Continuity -/

section AuxiliaryContinuity

/-- The closed-ball operator `(x, r) ↦ NonemptyCompacts.closedBall x r` is continuous from
`E × ℝ≥0` to `NonemptyCompacts E` for any proper real normed space `E`. Note that line 375 of
arXiv:2306.02041v1 prints the open ball `{y | dist x y < r}`, which is neither compact nor
nonempty when `r = 0`. -/
theorem continuous_closedBall_compacts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] :
    Continuous (fun p : E × ℝ≥0 ↦ NonemptyCompacts.closedBall p.1 p.2) :=
  NonemptyCompacts.continuous_closedBall

/-- The convex-hull operator `CompactsOps.convexHullCompacts` is continuous on
`NonemptyCompacts E` in finite dimensions. -/
theorem continuous_convexHull_compacts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Continuous (CompactsOps.convexHullCompacts (E := E)) :=
  CompactsOps.continuous_convexHullCompacts

end AuxiliaryContinuity

section ConvexBodyVolumeContinuity

private lemma not_continuous_of_seq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {u : ℕ → X} {x₀ : X} (hu : Tendsto u atTop (𝓝 x₀))
    (hnot : ¬ Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x₀))) : ¬ Continuous f :=
  fun hf ↦ hnot ((hf.tendsto x₀).comp hu)

lemma not_continuous_const_seq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {u : ℕ → X} {x₀ : X} {c : ℝ} (hu : Tendsto u atTop (𝓝 x₀)) (hfu : ∀ k, f (u k) = c)
    (hne : c ≠ f x₀) : ¬ Continuous f :=
  not_continuous_of_seq hu fun hlim ↦ by
    rw [show (fun k ↦ f (u k)) = fun _ ↦ c from funext hfu, tendsto_const_nhds_iff] at hlim
    exact hne hlim

private lemma not_continuousOn_const_seq {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → ℝ} {u : ℕ → X} {x₀ : X} {c : ℝ} (huS : ∀ k, u k ∈ S) (hx₀S : x₀ ∈ S)
    (hu : Tendsto u atTop (𝓝 x₀)) (hfu : ∀ k, f (u k) = c) (hne : c ≠ f x₀) :
    ¬ ContinuousOn f S := fun hf ↦ by
  have hlim : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x₀)) :=
    (hf x₀ hx₀S).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huS⟩)
  rw [show (fun k ↦ f (u k)) = fun _ ↦ c from funext hfu, tendsto_const_nhds_iff] at hlim
  exact hne hlim

private lemma convex_homothety_subset_of_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S L : Set E} (hS : Convex ℝ S) (hL_conv : Convex ℝ L)
    (hL_cl : IsClosed L) (hL_ne : L.Nonempty) {x₀ : E} {r ε δ : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ : δ < ε * r)
    (hball : Metric.ball x₀ r ⊆ S) (happrox : ∀ s ∈ S, ∃ z ∈ L, dist s z < δ) :
    AffineMap.homothety x₀ (1 - ε) '' S ⊆ L := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hyL
  obtain ⟨f, u, hfy, hfz⟩ := geometric_hahn_banach_point_closed hL_conv hL_cl hyL
  obtain ⟨z₀, hz₀⟩ := hL_ne
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hlt := hfy.trans (hfz z₀ hz₀); simp [hf0] at hlt
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  obtain ⟨w, hw_norm, hw_val⟩ := f.exists_lt_apply_of_lt_opNorm
    (mul_lt_of_lt_one_left hfnorm_pos ((div_lt_one (mul_pos hε0 hr)).mpr hδ))
  let w' : E := if 0 ≤ f w then -w else w
  have hw'_norm : ‖w'‖ < 1 := by dsimp only [w']; split_ifs <;> simpa [norm_neg] using hw_norm
  have hw'_val : f w' < -((δ / (ε * r)) * ‖f‖) := by
    have hfw_abs : (δ / (ε * r)) * ‖f‖ < |f w| := by simpa [Real.norm_eq_abs] using hw_val
    dsimp only [w']; split_ifs with hfw
    · rw [map_neg, abs_of_nonneg hfw] at *; linarith
    · push Not at hfw; rw [abs_of_neg hfw] at hfw_abs; linarith
  let y : E := AffineMap.homothety x₀ (1 - ε) x
  let s : E := y + (ε * r) • w'
  have hs_eq : s = (1 - ε) • x + ε • (x₀ + r • w') := by
    dsimp only [s, y]; rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
  have hball_pt : x₀ + r • w' ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hw'_norm
  obtain ⟨z, hzL, hsz⟩ := happrox s (hs_eq ▸ hS hx (hball hball_pt) (sub_nonneg.mpr hε1.le) hε0.le
    (by ring))
  have hf_s : f s < u - δ * ‖f‖ := by
    have hmul := mul_lt_mul_of_pos_left hw'_val (mul_pos hε0 hr)
    have hcancel : (ε * r) * (-((δ / (ε * r)) * ‖f‖)) = -(δ * ‖f‖) := by
      have hne : ε * r ≠ 0 := (mul_pos hε0 hr).ne'; field_simp [hne]
    have hfs_eq : f s = f y + (ε * r) * f w' := by simp [s, y, map_add, map_smul, smul_eq_mul]
    linarith
  have hf_diff : f (z - s) ≤ ‖f‖ * δ := calc
    f (z - s) ≤ |f (z - s)| := le_abs_self _
    _ = ‖f (z - s)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z - s‖ := f.le_opNorm (z - s)
    _ = ‖f‖ * dist s z := by rw [dist_comm, dist_eq_norm]
    _ ≤ ‖f‖ * δ := mul_le_mul_of_nonneg_left hsz.le hfnorm_pos.le
  have hf_z : f z = f s + f (z - s) := by rw [map_sub]; ring
  linarith [hfz z hzL]

lemma ball_half_subset_of_ball_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S L : Set E} (hS : Convex ℝ S) (hL_conv : Convex ℝ L) (hL_cl : IsClosed L)
    (hL_ne : L.Nonempty) {x₀ : E} {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ : δ < (1 / 2) * r)
    (hball : Metric.ball x₀ r ⊆ S) (happrox : ∀ s ∈ S, ∃ z ∈ L, dist s z < δ) :
    Metric.ball x₀ (r / 2) ⊆ L := by
  have him := convex_homothety_subset_of_ball_subset hS hL_conv hL_cl hL_ne hr (by norm_num)
    (by norm_num) hδ0 hδ hball happrox
  intro z hz
  refine him ⟨x₀ + (2 : ℝ) • (z - x₀), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by norm_num), ← dist_eq_norm]; linarith [Metric.mem_ball.mp hz]
  · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    simp only [add_sub_cancel_left, smul_smul]; norm_num

lemma convexBody_subset_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K B : ℕ → ConvexBody E} {K₀ B₀ : ConvexBody E} (hK : Tendsto K atTop (𝓝 K₀))
    (hB : Tendsto B atTop (𝓝 B₀)) (hsub : ∀ k, (K k : Set E) ⊆ (B k : Set E)) :
    (K₀ : Set E) ⊆ (B₀ : Set E) := by
  intro x hx; rw [B₀.isClosed.mem_iff_infDist_zero B₀.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hK) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hB) (ε / 2) (half_pos hε)
  let N := max N₁ N₂
  obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
    (by rw [Metric.hausdorffDist_comm, ConvexBody.hausdorffDist_coe]; exact hN₁ N (le_max_left _ _))
    ConvexBody.hausdorffEDist_ne_top
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (hsub N hy)
    (by rw [ConvexBody.hausdorffDist_coe]; exact hN₂ N (le_max_right _ _))
    ConvexBody.hausdorffEDist_ne_top
  exact (Metric.infDist_le_dist_of_mem hz).trans ((dist_triangle x y z).trans (by linarith))

lemma exists_homothety_shrink_params {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (K₀ : ConvexBody E) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      volume.real (K₀ : Set E) - ε < (1 - η) ^ Module.finrank ℝ E * volume.real (K₀ : Set E) := by
  let d := Module.finrank ℝ E
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ d * volume.real (K₀ : Set E)) 0 := by fun_prop
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.tendsto_nhds_nhds.mp
    (by simpa using hcont.tendsto : Tendsto (fun t : ℝ ↦ (1 - t) ^ d * volume.real (K₀ : Set E))
      (𝓝 0) (𝓝 (volume.real (K₀ : Set E)))) ε hε
  let η : ℝ := min (1 / 2) (η₀ / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (half_pos hη₀_pos)
  have h1 := hη₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
                     exact (min_le_right _ _).trans_lt (half_lt_self hη₀_pos))
  rw [Real.dist_eq, abs_lt] at h1
  exact ⟨η, hη0, (min_le_left _ _).trans_lt (by norm_num), by linarith⟩

lemma volumeReal_homothety_convexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (s : Set E) :
    volume.real (AffineMap.homothety x₀ r '' s) = r ^ Module.finrank ℝ E * volume.real s := by
  rw [Measure.real, MeasureTheory.Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hr _)]; rfl

/-- Real-valued additive Haar volume `volume.real` is continuous on `ConvexBody E` with respect to
the Hausdorff metric in any finite-dimensional real normed space `E`. -/
@[continuity, fun_prop]
theorem continuous_volumeReal_convexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    Continuous (fun K : ConvexBody E ↦ volume.real (K : Set E)) := by
  rw [continuous_iff_continuousAt]
  intro K₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp
    ((ENNReal.tendsto_toReal (K₀.isCompact.measure_lt_top (μ := volume)).ne).comp
      (tendsto_measure_cthickening_of_isCompact (μ := volume) K₀.isCompact)) ε hε
  have hup_δ : ∃ δ > 0, ∀ K : ConvexBody E, dist K K₀ < δ →
      volume.real (K : Set E) < volume.real (K₀ : Set E) + ε := by
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, fun K hK ↦ ?_⟩
    have hcth_bound : volume.real (Metric.cthickening (δ₁ / 2) (K₀ : Set E)) <
        volume.real (K₀ : Set E) + ε := by
      have h1 := hδ₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; linarith)
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : volume.real (Metric.cthickening (δ₁ / 2) (K₀ : Set E)) -
          volume.real (K₀ : Set E) < ε := h1.2
      linarith
    have hsub : (K : Set E) ⊆ Metric.cthickening (δ₁ / 2) (K₀ : Set E) := fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
        (by rwa [ConvexBody.hausdorffDist_coe]) ConvexBody.hausdorffEDist_ne_top
      exact Metric.mem_cthickening_of_dist_le x y (δ₁ / 2) K₀ hy hxy.le
    exact (measureReal_mono hsub
      (K₀.isBounded.cthickening.measure_lt_top (μ := volume)).ne).trans_lt hcth_bound
  have hlo_δ : ∃ δ > 0, ∀ K : ConvexBody E, dist K K₀ < δ →
      volume.real (K₀ : Set E) - ε < volume.real (K : Set E) := by
    by_cases hint : (interior (K₀ : Set E)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
      obtain ⟨η, hη0, hη1, hη_bound⟩ := exists_homothety_shrink_params K₀ hε
      let δ := (η * r) / 2
      refine ⟨δ, half_pos (mul_pos hη0 hr), fun K hK ↦ ?_⟩
      have hhom := convex_homothety_subset_of_ball_subset K₀.convex K.convex K.isClosed K.nonempty
        hr hη0 hη1 (half_pos (mul_pos hη0 hr)) (half_lt_self (mul_pos hη0 hr)) hball
        fun s hs ↦ Metric.exists_dist_lt_of_hausdorffDist_lt hs
          (by rw [ConvexBody.hausdorffDist_coe, dist_comm]; exact hK)
          ConvexBody.hausdorffEDist_ne_top
      have hle_K : (1 - η) ^ Module.finrank ℝ E * volume.real (K₀ : Set E) ≤
          volume.real (K : Set E) := by
        rw [← volumeReal_homothety_convexBody x₀ (sub_nonneg.mpr hη1.le) (K₀ : Set E)]
        exact measureReal_mono hhom (K.isCompact.measure_lt_top (μ := volume)).ne
      exact hη_bound.trans_le hle_K
    · have hzero : volume.real (K₀ : Set E) = 0 := by
        have hvol0 := (K₀.convex.addHaar_eq_zero_iff_interior_eq_empty (μ := volume)).mpr
          (Set.not_nonempty_iff_eq_empty.mp hint)
        simp [Measure.real, hvol0]
      exact ⟨1, zero_lt_one, fun K _ ↦ by
        linarith [measureReal_nonneg (μ := volume) (s := (K : Set E))]⟩
  obtain ⟨δ_up, hδ_up_pos, hup⟩ := hup_δ
  obtain ⟨δ_lo, hδ_lo_pos, hlo⟩ := hlo_δ
  refine ⟨min δ_up δ_lo, lt_min hδ_up_pos hδ_lo_pos, fun {K} hK ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlo K (hK.trans_le (min_le_right _ _))],
    by linarith [hup K (hK.trans_le (min_le_left _ _))]⟩

lemma continuous_volumeReal_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    Continuous (fun A : NonemptyCompacts E ↦ volume.real (convexHull ℝ (A : Set E))) := by
  have hfn : (fun A : NonemptyCompacts E ↦ volume.real (convexHull ℝ (A : Set E))) =
      fun A : NonemptyCompacts E ↦ volume.real (A.convexHullBody : Set E) := by
    ext A; simp only [NonemptyCompacts.coe_convexHullBody]
  rw [hfn]
  exact continuous_volumeReal_convexBody.comp
    NonemptyCompacts.lipschitzWith_one_convexHullBody.continuous

end ConvexBodyVolumeContinuity

/-! ### Part 2: Euclidean Boxes, Finite Nets, and Discontinuity of `volume.real`, `sSup`, `env` -/

section EuclideanBoxesAndNets

/-- First standard basis vector in `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
noncomputable def e0 {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

/-- Definitional unfolding of `e0`. -/
theorem e0_def {n : ℕ} (hn : 1 ≤ n) : e0 hn = EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := rfl

lemma e0_ne_zero {n : ℕ} (hn : 1 ≤ n) : e0 hn ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h; simp [e0] at h0

private lemma e0_norm {n : ℕ} (hn : 1 ≤ n) : ‖e0 hn‖ = 1 := by
  have hsq : ‖e0 hn‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e0]
  nlinarith [norm_nonneg (e0 hn)]

/-- Closed coordinate box `∏ᵢ [aᵢ, bᵢ]` in `EuclideanSpace ℝ (Fin n)`. -/
def eBox (n : ℕ) (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.Icc a b

lemma mem_eBox {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eBox n a b ↔ ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i) := by
  simp only [eBox, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

lemma eBox_isCompact (n : ℕ) (a b : Fin n → ℝ) : IsCompact (eBox n a b) := by
  have hpre : eBox n a b = (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)) ⁻¹'
      (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
    ext x; simp only [mem_eBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
  rw [hpre]
  exact (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

lemma eBox_convex (n : ℕ) (a b : Fin n → ℝ) : Convex ℝ (eBox n a b) :=
  fun _ hx _ hy _ _ hu hv huv ↦ mem_eBox.mpr fun i ↦
    convex_Icc (a i) (b i) (mem_eBox.mp hx i) (mem_eBox.mp hy i) hu hv huv

lemma eBox_volumeReal {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    volume.real (eBox n a b) = ∏ i : Fin n, (b i - a i) := by
  rw [eBox, Measure.real,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  exact Real.volume_Icc_pi_toReal hab

private lemma eBox_volumeReal_single_axis {n : ℕ} (i₀ : Fin n) {l u : ℝ} (hlu : l ≤ u) :
    volume.real (eBox n (fun i ↦ if i = i₀ then l else 0) (fun i ↦ if i = i₀ then u else 1)) =
      u - l := by
  have hle : (fun i ↦ if i = i₀ then l else 0) ≤ (fun i ↦ if i = i₀ then u else 1) := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [hi, hlu]
  rw [eBox_volumeReal hle, ← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (if i = i₀ then u else 1) - (if i = i₀ then l else 0)) (Finset.mem_univ i₀)]
  rw [Finset.prod_eq_one (fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]), mul_one]; simp

/-- Closed coordinate box `∏ᵢ [aᵢ, bᵢ]` bundled in `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`
when `a ≤ b`. -/
noncomputable def boxCompacts (n : ℕ) (a b : Fin n → ℝ) (hab : a ≤ b) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨eBox n a b, eBox_isCompact n a b⟩, ⟨WithLp.toLp 2 a, mem_eBox.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩⟩

private lemma mem_boxCompacts_single_axis {n : ℕ} (i₀ : Fin n) {l u : ℝ} (hlu : l ≤ u)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxCompacts n (fun i ↦ if i = i₀ then l else 0) (fun i ↦ if i = i₀ then u else 1)
      (fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, hlu]) ↔
      x i₀ ∈ Set.Icc l u ∧ ∀ i : Fin n, i ≠ i₀ → x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← SetLike.mem_coe]
  change x ∈ eBox n _ _ ↔ _
  rw [mem_eBox]
  refine ⟨fun h ↦ ⟨by simpa using h i₀, fun i hi ↦ by simpa [hi] using h i⟩, fun ⟨h0, hrest⟩ i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; simpa using h0
  · simpa [hi] using hrest i hi

/-- Open coordinate box `∏ᵢ (aᵢ, bᵢ)` in `EuclideanSpace ℝ (Fin n)`. -/
def eOpenBox (n : ℕ) (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i))

lemma mem_eOpenBox {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eOpenBox n a b ↔ ∀ i : Fin n, x i ∈ Set.Ioo (a i) (b i) := by
  simp only [eOpenBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]

lemma eOpenBox_convex (n : ℕ) (a b : Fin n → ℝ) : Convex ℝ (eOpenBox n a b) :=
  fun _ hx _ hy _ _ hu hv huv ↦ mem_eOpenBox.mpr fun i ↦
    convex_Ioo (a i) (b i) (mem_eOpenBox.mp hx i) (mem_eOpenBox.mp hy i) hu hv huv

lemma eOpenBox_volumeReal {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    volume.real (eOpenBox n a b) = ∏ i : Fin n, (b i - a i) := by
  rw [eOpenBox, Measure.real,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet]
  exact Real.volume_pi_Ioo_toReal hab

/-- Corner vertex set `∏ᵢ {aᵢ, bᵢ}` of a coordinate box in `EuclideanSpace ℝ (Fin n)`. -/
def boxCorners (n : ℕ) (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ ({a i, b i} : Set ℝ))

lemma convexHull_boxCorners {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    convexHull ℝ (boxCorners n a b) = eBox n a b := by
  let f : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have him : ∀ s : Set (Fin n → ℝ), f '' s = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' s := fun s ↦ by
    ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  have hpi : Set.Icc a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
    ext y; simp only [Set.mem_Icc, Pi.le_def, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hpi_hull : convexHull ℝ (Set.univ.pi fun i ↦ ({a i, b i} : Set ℝ)) = Set.Icc a b := by
    rw [convexHull_pi, hpi]
    exact congr_arg Set.univ.pi (funext fun i ↦ by rw [convexHull_pair, segment_eq_Icc (hab i)])
  rw [boxCorners, ← him, ← f.image_convexHull, hpi_hull, him, eBox]

private noncomputable def unitCube (n : ℕ) : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  boxCompacts n 0 1 (fun _ ↦ zero_le_one)

private lemma volumeReal_unitCube (n : ℕ) :
    volume.real (unitCube n : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  change volume.real (eBox n 0 1) = 1
  rw [eBox_volumeReal (a := 0) (b := 1) (fun _ ↦ zero_le_one)]; simp

private lemma unitCube_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    (unitCube n : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  refine ⟨0, mem_eBox.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, e0 hn, mem_eBox.mpr fun i ↦ ?_,
    (e0_ne_zero hn).symm⟩
  by_cases hi : i = ⟨0, hn⟩ <;> simp [e0, hi]

private noncomputable def unitCornersFinset (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image fun c : Fin n → Bool ↦ WithLp.toLp 2 fun i ↦ if c i then (1 : ℝ) else 0

private lemma coe_unitCornersFinset (n : ℕ) :
    (unitCornersFinset n : Set (EuclideanSpace ℝ (Fin n))) = boxCorners n 0 1 := by
  ext x
  simp only [unitCornersFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range, boxCorners, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    Pi.zero_apply, Pi.one_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, hc⟩ i ↦ by cases hci : c i <;> simp [← hc, hci], fun h ↦ ?_⟩
  classical
  refine ⟨fun i ↦ decide (x i = 1), ?_⟩
  ext i; rcases h i with hi0 | hi1 <;> simp [*, zero_ne_one]

private lemma zero_mem_unitCornersFinset (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCornersFinset n := by
  rw [← Finset.mem_coe, coe_unitCornersFinset]; intro i _; simp

private noncomputable def cubeNetFinset (n : ℕ) (k : ℕ) :
    {F : Finset (EuclideanSpace ℝ (Fin n)) // F.Nonempty} := by
  classical
  let hspec := NonemptyCompacts.exists_finset_subset_dist_lt (unitCube n)
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨hspec.choose ∪ unitCornersFinset n,
    ⟨0, Finset.mem_union_right _ (zero_mem_unitCornersFinset n)⟩⟩

private noncomputable def cubeNetCompacts (n : ℕ) (k : ℕ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  NonemptyCompacts.ofFinset (cubeNetFinset n k).1 (cubeNetFinset n k).2

private lemma cubeNetCompacts_subset_unitCube (n : ℕ) (k : ℕ) :
    (cubeNetCompacts n k : Set (EuclideanSpace ℝ (Fin n))) ⊆ (unitCube n : Set _) := by
  classical
  let hspec := NonemptyCompacts.exists_finset_subset_dist_lt (unitCube n)
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  intro x hx
  rw [cubeNetCompacts, NonemptyCompacts.coe_ofFinset, cubeNetFinset] at hx
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxG | hxC
  · exact hspec.choose_spec.2.1 (Finset.mem_coe.mpr hxG)
  · rw [← Finset.mem_coe, coe_unitCornersFinset] at hxC
    change x ∈ eBox n 0 1
    rw [← convexHull_boxCorners (a := 0) (b := 1) (fun _ ↦ zero_le_one)]
    exact subset_convexHull ℝ (boxCorners n 0 1) hxC

private lemma cubeNetCompacts_nontrivial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (cubeNetCompacts n k : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  have he0_mem : e0 hn ∈ unitCornersFinset n := by
    rw [← Finset.mem_coe, coe_unitCornersFinset]; intro i _
    by_cases hi : i = ⟨0, hn⟩ <;> simp [e0, hi]
  refine ⟨0, ?_, e0 hn, ?_, (e0_ne_zero hn).symm⟩
  · rw [cubeNetCompacts, NonemptyCompacts.coe_ofFinset, Finset.mem_coe, cubeNetFinset]
    exact Finset.mem_union_right _ (zero_mem_unitCornersFinset n)
  · rw [cubeNetCompacts, NonemptyCompacts.coe_ofFinset, Finset.mem_coe, cubeNetFinset]
    exact Finset.mem_union_right _ he0_mem

private lemma cubeNetCompacts_volumeReal {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume.real (cubeNetCompacts n k : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e0 hn, 0, e0_ne_zero hn⟩⟩
  have hvol0 : volume (cubeNetCompacts n k : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    (cubeNetFinset n k).1.finite_toSet.measure_zero volume
  simp [Measure.real, hvol0]

private lemma convexHull_cubeNetCompacts (n : ℕ) (k : ℕ) :
    convexHull ℝ (cubeNetCompacts n k : Set (EuclideanSpace ℝ (Fin n))) = (unitCube n : Set _) := by
  refine Set.Subset.antisymm (convexHull_min (cubeNetCompacts_subset_unitCube n k)
    (eBox_convex n 0 1)) ?_
  change eBox n 0 1 ⊆ _
  rw [← convexHull_boxCorners (a := 0) (b := 1) (fun _ ↦ zero_le_one), ← coe_unitCornersFinset]
  refine convexHull_mono fun x hx ↦ ?_
  rw [cubeNetCompacts, NonemptyCompacts.coe_ofFinset, Finset.mem_coe, cubeNetFinset]
  exact Finset.mem_union_right _ hx

private lemma tendsto_cubeNetCompacts (n : ℕ) :
    Tendsto (cubeNetCompacts n) atTop (𝓝 (unitCube n)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hspec := NonemptyCompacts.exists_finset_subset_dist_lt (unitCube n)
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hk_lt : 1 / ((k : ℝ) + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hN
  refine lt_trans ?_ hk_lt
  rw [NonemptyCompacts.dist_lt_iff_exists]
  refine ⟨fun a ha ↦ ⟨a, cubeNetCompacts_subset_unitCube n k ha,
    by rw [dist_self]; positivity⟩, fun b hb ↦ ?_⟩
  have hG_dist' : dist (NonemptyCompacts.ofFinset hspec.choose hspec.choose_spec.1)
      (unitCube n) < 1 / ((k : ℝ) + 1) := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_ofFinset]
    exact hspec.choose_spec.2.2
  obtain ⟨a, haG, hab⟩ := (NonemptyCompacts.dist_lt_iff_exists.mp hG_dist').2 b hb
  refine ⟨a, ?_, hab⟩
  rw [cubeNetCompacts, NonemptyCompacts.mem_ofFinset, cubeNetFinset]
  exact Finset.mem_union_left _ haG

private noncomputable def cubeNetNontrivial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨cubeNetCompacts n k, cubeNetCompacts_nontrivial hn k⟩

private lemma tendsto_cubeNetNontrivial {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (cubeNetNontrivial hn) atTop (𝓝 ⟨unitCube n, unitCube_nontrivial hn⟩) :=
  tendsto_subtype_rng.mpr (tendsto_cubeNetCompacts n)

/-- For every `n ≥ 1`, real-valued Lebesgue volume `volume.real` is discontinuous on
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))` (refuting the claim at line 385 of
arXiv:2306.02041v1). -/
theorem not_continuous_volumeReal_compacts {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (fun A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) ↦
      volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :=
  not_continuous_const_seq (tendsto_cubeNetCompacts n) (cubeNetCompacts_volumeReal hn)
    (by rw [volumeReal_unitCube]; exact zero_ne_one)

/-- For every `n ≥ 1`, real-valued Lebesgue volume `volume.real` is discontinuous on
`NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_continuous_volumeReal_nontrivialCompacts {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦
      volume.real (A.1 : Set (EuclideanSpace ℝ (Fin n)))) :=
  not_continuous_const_seq (tendsto_cubeNetNontrivial hn) (cubeNetCompacts_volumeReal hn)
    (by rw [volumeReal_unitCube]; exact zero_ne_one)

private lemma infinite_segment_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : (segment ℝ x y).Infinite := by
  have hinj : Function.Injective (fun t : Set.Icc (0 : ℝ) 1 ↦ AffineMap.lineMap x y t.1) := by
    intro t₁ t₂ ht; dsimp only at ht
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at ht
    have hdiff : (t₁.1 - t₂.1) • (y - x) = 0 := by
      calc (t₁.1 - t₂.1) • (y - x)
          = ((1 - t₁.1) • x + t₁.1 • y) - ((1 - t₂.1) • x + t₂.1 • y) := by module
        _ = 0 := by rw [ht, sub_self]
    exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right
      (sub_ne_zero.mpr hxy.symm)))
  refine ((Set.Icc_infinite zero_lt_one).image fun a _ b _ h ↦ hinj h).mono ?_
  rintro _ ⟨t, ht, rfl⟩; rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩

/-- Refutation of lines 387–394 of arXiv:2306.02041v1: for `n ≥ 1`, even with the continuous
functional `φ K := Metric.diam (K : Set _)`, the map `A ↦ sSup (φ '' {K convex ⊆ A})` is
discontinuous on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))` (it vanishes identically on finite
nontrivial approximations of `[0, 1]^n`, while equaling `Metric.diam [0, 1]^n ≥ 1` at `[0, 1]^n`).
-/
theorem not_continuous_sSup_convex_diam {n : ℕ} (hn : 1 ≤ n) :
    let φ : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun K ↦ Metric.diam (K : Set (EuclideanSpace ℝ (Fin n)))
    Continuous φ ∧
      ¬ Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦
        sSup (φ '' {K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
          Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
            (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A.1 : Set (EuclideanSpace ℝ (Fin n)))})) := by
  intro φ
  refine ⟨NonemptyCompacts.continuous_diam, not_continuous_of_seq (tendsto_cubeNetNontrivial hn)
    fun hlim ↦ ?_⟩
  have hzero : ∀ k : ℕ, sSup (φ '' {K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
      Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
        (K : Set (EuclideanSpace ℝ (Fin n))) ⊆
          ((cubeNetNontrivial hn k).1 : Set (EuclideanSpace ℝ (Fin n)))}) = 0 := fun k ↦ by
    have him : φ '' {K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
        Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
          (K : Set (EuclideanSpace ℝ (Fin n))) ⊆
            ((cubeNetNontrivial hn k).1 : Set (EuclideanSpace ℝ (Fin n)))} = {0} := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro ⟨K, ⟨hK_conv, hK_sub⟩, rfl⟩
        have hsubsing : (K : Set (EuclideanSpace ℝ (Fin n))).Subsingleton := by
          by_contra hnt; rw [Set.not_subsingleton_iff] at hnt
          obtain ⟨x, hx, y, hy, hxy⟩ := hnt
          exact infinite_segment_of_ne hxy ((cubeNetFinset n k).1.finite_toSet.subset
            ((hK_conv.segment_subset hx hy).trans hK_sub))
        exact Set.mem_singleton_iff.mpr (Metric.diam_subsingleton hsubsing)
      · rintro rfl
        refine ⟨{(0 : EuclideanSpace ℝ (Fin n))}, ⟨by simp [convex_singleton], ?_⟩, by simp [φ]⟩
        intro x hx; rw [NonemptyCompacts.coe_singleton, Set.mem_singleton_iff] at hx; subst hx
        dsimp only [cubeNetNontrivial, cubeNetCompacts]
        rw [NonemptyCompacts.coe_ofFinset, Finset.mem_coe, cubeNetFinset]
        exact Finset.mem_union_right _ (zero_mem_unitCornersFinset n)
    rw [him, csSup_singleton]
  have hge_one : 1 ≤ sSup (φ '' {K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
      Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
        (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (unitCube n : Set (EuclideanSpace ℝ (Fin n)))}) := by
    have hbdd : BddAbove (φ '' {K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
        Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
          (K : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (unitCube n : Set (EuclideanSpace ℝ (Fin n)))}) := by
      refine ⟨Metric.diam (unitCube n : Set (EuclideanSpace ℝ (Fin n))), ?_⟩
      rintro _ ⟨K, ⟨-, hK_sub⟩, rfl⟩
      exact Metric.diam_mono hK_sub (unitCube n).isCompact.isBounded
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (unitCube n : Set _) :=
      mem_eBox.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have he0 : e0 hn ∈ (unitCube n : Set _) := mem_eBox.mpr fun i ↦ by
      by_cases hi : i = ⟨0, hn⟩ <;> simp [e0, hi]
    have h1_le_diam : 1 ≤ Metric.diam (unitCube n : Set (EuclideanSpace ℝ (Fin n))) :=
      (by rw [dist_zero_left, e0_norm hn] : (1 : ℝ) = dist 0 (e0 hn)).trans_le
        (Metric.dist_le_diam_of_mem (unitCube n).isCompact.isBounded h0 he0)
    exact h1_le_diam.trans (le_csSup hbdd ⟨unitCube n, ⟨eBox_convex n 0 1, Set.Subset.rfl⟩, rfl⟩)
  simp_rw [hzero] at hlim; rw [tendsto_const_nhds_iff] at hlim; linarith

/-- For every `n ≥ 1`, `env` is discontinuous even on the positive convex-hull-volume domain
`{A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) | 0 < volume.real (convexHull ℝ (A : Set _))}`
(refuting line 407 and Table 1 at line 421 of arXiv:2306.02041v1). -/
theorem not_continuousOn_env_pos_hull_volume {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousOn (env (E := EuclideanSpace ℝ (Fin n)))
      {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
        0 < volume.real (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin n))))} :=
  not_continuousOn_const_seq
    (fun k ↦ by
      rw [Set.mem_ofPred_eq, convexHull_cubeNetCompacts n k, volumeReal_unitCube]
      exact zero_lt_one)
    (by
      rw [Set.mem_ofPred_eq,
        show (unitCube n : Set (EuclideanSpace ℝ (Fin n))) = eBox n 0 1 from rfl,
        (eBox_convex n 0 1).convexHull_eq]
      change 0 < volume.real (unitCube n : Set (EuclideanSpace ℝ (Fin n)))
      rw [volumeReal_unitCube]; exact zero_lt_one)
    (tendsto_cubeNetCompacts n)
    (fun k ↦ by rw [env_def, cubeNetCompacts_volumeReal hn k, zero_div])
    (by
      rw [env_eq_one_of_convex (eBox_convex n 0 1) (by rw [volumeReal_unitCube]; exact zero_lt_one)]
      exact zero_ne_one)

/-- For every `n ≥ 1`, `env` is discontinuous on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`.
-/
theorem not_continuous_env {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (env (E := EuclideanSpace ℝ (Fin n))) :=
  fun hc ↦ not_continuousOn_env_pos_hull_volume hn hc.continuousOn

/-- For every `n ≥ 1`, `env` is discontinuous on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`.
-/
theorem not_continuous_env_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ env A.1) :=
  not_continuous_const_seq (c := (0 : ℝ)) (tendsto_cubeNetNontrivial hn)
    (fun k ↦ by
      rw [env_def]
      change volume.real (cubeNetCompacts n k : Set (EuclideanSpace ℝ (Fin n))) / _ = 0
      rw [cubeNetCompacts_volumeReal hn k, zero_div])
    (by
      rw [env_eq_one_of_convex (eBox_convex n 0 1) (by rw [volumeReal_unitCube]; exact zero_lt_one)]
      exact zero_ne_one)

end EuclideanBoxesAndNets

/-! ### Part 3: Continuity of `maxdist` -/

section MaxdistContinuity

/-- `maxdist` is continuous on `NonemptyCompacts E` for every finite-dimensional real normed space
`E`. -/
@[continuity, fun_prop]
theorem continuous_maxdist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (maxdist (E := E)) := by
  have hfn : (maxdist (E := E)) =
      fun A : NonemptyCompacts E ↦ 1 / (1 + dist A (CompactsOps.convexHullCompacts A)) :=
    funext maxdist_def
  rw [hfn]
  exact Continuous.div continuous_const
    (continuous_const.add (continuous_id.dist continuous_convexHull_compacts))
    fun A ↦ (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg).ne'

/-- `maxdist` is continuous on `NontrivialCompacts E` for every finite-dimensional real normed
space `E`. -/
@[continuity, fun_prop]
theorem continuous_maxdist_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (fun A : NontrivialCompacts E ↦ maxdist A.1) :=
  continuous_maxdist.comp continuous_subtype_val

end MaxdistContinuity

/-! ### Part 4: Discontinuity of `prob` and `ci` via Two Half-Cubes -/

section HalfCubesDiscontinuity

private noncomputable def halfGap (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

private lemma halfGap_pos (k : ℕ) : 0 < halfGap k := by unfold halfGap; positivity

private lemma halfGap_le_half (k : ℕ) : halfGap k ≤ 1 / 2 := by
  unfold halfGap; rw [one_div_le_one_div (by positivity) (by positivity)]; linarith

private noncomputable def halfLeftBox {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  boxCompacts n (fun i ↦ if i = ⟨0, hn⟩ then -1 else 0)
    (fun i ↦ if i = ⟨0, hn⟩ then -halfGap k else 1)
    fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]; linarith [halfGap_le_half k]

private noncomputable def halfRightBox {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  boxCompacts n (fun i ↦ if i = ⟨0, hn⟩ then halfGap k else 0)
    (fun i ↦ if i = ⟨0, hn⟩ then 1 else 1)
    fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]; linarith [halfGap_le_half k]

private noncomputable def halfCubePair {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  halfLeftBox hn k ⊔ halfRightBox hn k

private noncomputable def fullSlab {n : ℕ} (hn : 1 ≤ n) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  boxCompacts n (fun i ↦ if i = ⟨0, hn⟩ then -1 else 0)
    (fun i ↦ if i = ⟨0, hn⟩ then 1 else 1)
    fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]

private lemma mem_halfLeftBox {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfLeftBox hn k ↔
      x ⟨0, hn⟩ ∈ Set.Icc (-1 : ℝ) (-halfGap k) ∧
        ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x i ∈ Set.Icc (0 : ℝ) 1 :=
  mem_boxCompacts_single_axis ⟨0, hn⟩ (by linarith [halfGap_le_half k])

private lemma mem_halfRightBox {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfRightBox hn k ↔
      x ⟨0, hn⟩ ∈ Set.Icc (halfGap k) 1 ∧
        ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x i ∈ Set.Icc (0 : ℝ) 1 :=
  mem_boxCompacts_single_axis ⟨0, hn⟩ (by linarith [halfGap_le_half k])

private lemma mem_fullSlab {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fullSlab hn ↔
      x ⟨0, hn⟩ ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x i ∈ Set.Icc (0 : ℝ) 1 :=
  mem_boxCompacts_single_axis ⟨0, hn⟩ (by norm_num)

private lemma mem_halfCubePair {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfCubePair hn k ↔ x ∈ halfLeftBox hn k ∨ x ∈ halfRightBox hn k := by
  rw [← SetLike.mem_coe, halfCubePair, NonemptyCompacts.coe_sup, Set.mem_union]; rfl

private lemma disjoint_halfLeft_halfRight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Disjoint (halfLeftBox hn k : Set (EuclideanSpace ℝ (Fin n)))
      (halfRightBox hn k : Set (EuclideanSpace ℝ (Fin n))) :=
  Set.disjoint_left.mpr fun _ hxL hxR ↦ by
    linarith [((mem_halfLeftBox hn k).mp hxL).1.2, ((mem_halfRightBox hn k).mp hxR).1.1,
      halfGap_pos k]

private lemma volumeReal_halfLeft {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume.real (halfLeftBox hn k : Set (EuclideanSpace ℝ (Fin n))) = 1 - halfGap k := by
  change volume.real (eBox n _ _) = _
  rw [eBox_volumeReal_single_axis ⟨0, hn⟩ (by linarith [halfGap_le_half k])]; ring

private lemma volumeReal_halfRight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume.real (halfRightBox hn k : Set (EuclideanSpace ℝ (Fin n))) = 1 - halfGap k := by
  change volume.real (eBox n _ _) = _
  exact eBox_volumeReal_single_axis ⟨0, hn⟩ (by linarith [halfGap_le_half k])

private lemma volumeReal_fullSlab {n : ℕ} (hn : 1 ≤ n) :
    volume.real (fullSlab hn : Set (EuclideanSpace ℝ (Fin n))) = 2 := by
  change volume.real (eBox n _ _) = _
  rw [eBox_volumeReal_single_axis ⟨0, hn⟩ (by norm_num)]; ring

private lemma volumeReal_halfCubePair {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume.real (halfCubePair hn k : Set (EuclideanSpace ℝ (Fin n))) = 2 * (1 - halfGap k) := by
  rw [halfCubePair, NonemptyCompacts.coe_sup, measureReal_union (disjoint_halfLeft_halfRight hn k)
    (halfRightBox hn k).isCompact.isClosed.measurableSet
    (halfLeftBox hn k).isCompact.measure_lt_top.ne
    (halfRightBox hn k).isCompact.measure_lt_top.ne,
    volumeReal_halfLeft hn k, volumeReal_halfRight hn k]; ring

private lemma volumeReal_halfCubePair_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 < volume.real (halfCubePair hn k : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [volumeReal_halfCubePair hn k]; linarith [halfGap_le_half k]

private lemma halfCubePair_nontrivial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (halfCubePair hn k : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  refine ⟨(-1 : ℝ) • e0 hn, (mem_halfCubePair hn k).mpr (Or.inl ((mem_halfLeftBox hn k).mpr
    ⟨?_, fun i hi ↦ ?_⟩)), e0 hn, (mem_halfCubePair hn k).mpr (Or.inr ((mem_halfRightBox hn k).mpr
    ⟨?_, fun i hi ↦ ?_⟩)), fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h
      simp [e0] at h0; linarith⟩
  · simp [e0]; linarith [halfGap_le_half k]
  · simp [e0, hi]
  · simp [e0]; linarith [halfGap_le_half k]
  · simp [e0, hi]

private lemma fullSlab_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    (fullSlab hn : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  refine ⟨0, (mem_fullSlab hn).mpr ⟨⟨by norm_num, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
    e0 hn, (mem_fullSlab hn).mpr ⟨?_, fun i hi ↦ ?_⟩, (e0_ne_zero hn).symm⟩ <;> simp [e0, *]

private lemma tendsto_halfCubePair {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (halfCubePair hn) atTop (𝓝 (fullSlab hn)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hr_lt : halfGap k < ε := by
    rw [halfGap]
    exact (one_div_le_one_div_of_le (by positivity)
      (by have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith)).trans_lt hN
  refine lt_of_le_of_lt ?_ hr_lt
  rw [NonemptyCompacts.dist_le_iff_exists (halfGap_pos k).le]
  refine ⟨fun a ha ↦ ⟨a, ?_, by simp [(halfGap_pos k).le]⟩, fun b hb ↦ ?_⟩
  · rcases (mem_halfCubePair hn k).mp ha with haL | haR
    · obtain ⟨h0, hrest⟩ := (mem_halfLeftBox hn k).mp haL
      exact (mem_fullSlab hn).mpr ⟨⟨h0.1, by linarith [h0.2, halfGap_pos k]⟩, hrest⟩
    · obtain ⟨h0, hrest⟩ := (mem_halfRightBox hn k).mp haR
      exact (mem_fullSlab hn).mpr ⟨⟨by linarith [h0.1, halfGap_pos k], h0.2⟩, hrest⟩
  · obtain ⟨hb0, hbrest⟩ := (mem_fullSlab hn).mp hb
    by_cases hbL : b ⟨0, hn⟩ ≤ -halfGap k
    · exact ⟨b, (mem_halfCubePair hn k).mpr (Or.inl ((mem_halfLeftBox hn k).mpr
        ⟨⟨hb0.1, hbL⟩, hbrest⟩)), by simp [(halfGap_pos k).le]⟩
    · by_cases hbR : halfGap k ≤ b ⟨0, hn⟩
      · exact ⟨b, (mem_halfCubePair hn k).mpr (Or.inr ((mem_halfRightBox hn k).mpr
          ⟨⟨hbR, hb0.2⟩, hbrest⟩)), by simp [(halfGap_pos k).le]⟩
      · push Not at hbL hbR
        by_cases hb_neg : b ⟨0, hn⟩ ≤ 0
        · let a : EuclideanSpace ℝ (Fin n) := b + (-halfGap k - b ⟨0, hn⟩) • e0 hn
          refine ⟨a, (mem_halfCubePair hn k).mpr (Or.inl ((mem_halfLeftBox hn k).mpr
            ⟨⟨by simp [a, e0]; linarith [halfGap_le_half k], by simp [a, e0]⟩, fun i hi ↦ ?_⟩)), ?_⟩
          · simpa [a, e0, hi] using hbrest i hi
          · rw [dist_eq_norm, show a - b = (-halfGap k - b ⟨0, hn⟩) • e0 hn by simp [a],
              norm_smul, Real.norm_eq_abs, e0_norm hn, mul_one, abs_le]
            exact ⟨by linarith, by linarith⟩
        · push Not at hb_neg
          let a : EuclideanSpace ℝ (Fin n) := b + (halfGap k - b ⟨0, hn⟩) • e0 hn
          refine ⟨a, (mem_halfCubePair hn k).mpr (Or.inr ((mem_halfRightBox hn k).mpr
            ⟨⟨by simp [a, e0], by simp [a, e0]; linarith [halfGap_le_half k]⟩, fun i hi ↦ ?_⟩)), ?_⟩
          · simpa [a, e0, hi] using hbrest i hi
          · rw [dist_eq_norm, show a - b = (halfGap k - b ⟨0, hn⟩) • e0 hn by simp [a],
              norm_smul, Real.norm_eq_abs, e0_norm hn, mul_one, abs_le]
            exact ⟨by linarith, by linarith⟩

private lemma segment_not_subset_halfCubePair {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfLeftBox hn k) (hy : y ∈ halfRightBox hn k) :
    ¬ segment ℝ x y ⊆ (halfCubePair hn k : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hseg
  have hx0 := ((mem_halfLeftBox hn k).mp hx).1.2
  have hy0 := ((mem_halfRightBox hn k).mp hy).1.1
  have hr := halfGap_pos k
  have hden : 0 < y ⟨0, hn⟩ - x ⟨0, hn⟩ := by linarith
  let t : ℝ := (-x ⟨0, hn⟩) / (y ⟨0, hn⟩ - x ⟨0, hn⟩)
  let z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • y
  have hz_seg : z ∈ segment ℝ x y :=
    ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
      div_nonneg (by linarith) hden.le, by ring, rfl⟩
  have hz0 : z ⟨0, hn⟩ = 0 := by
    simp only [z, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hden.ne']; ring
  rcases hseg hz_seg with hzL | hzR
  · linarith [((mem_halfLeftBox hn k).mp hzL).1.2]
  · linarith [((mem_halfRightBox hn k).mp hzR).1.1]

private lemma convex_subset_halfCubePair_cases {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hsub : S ⊆ (halfCubePair hn k : Set (EuclideanSpace ℝ (Fin n)))) :
    S ⊆ (halfLeftBox hn k : Set (EuclideanSpace ℝ (Fin n))) ∨
      S ⊆ (halfRightBox hn k : Set (EuclideanSpace ℝ (Fin n))) := by
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨y, hyS, hy_notL⟩ := Set.not_subset.mp hnot.1
  obtain ⟨x, hxS, hx_notR⟩ := Set.not_subset.mp hnot.2
  exact segment_not_subset_halfCubePair hn k ((hsub hxS).resolve_right hx_notR)
    ((hsub hyS).resolve_left hy_notL) ((hS.segment_subset hxS hyS).trans hsub)

private lemma prob_halfCubePair {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    prob (halfCubePair hn k) = 1 / 2 := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := (halfCubePair hn k : Set _)
  let L : Set (EuclideanSpace ℝ (Fin n)) := (halfLeftBox hn k : Set _)
  let R : Set (EuclideanSpace ℝ (Fin n)) := (halfRightBox hn k : Set _)
  have hseg_eq : segmentPairSet A ∩ (A ×ˢ A) = (L ×ˢ L) ∪ (R ×ˢ R) := by
    ext ⟨x, y⟩; simp only [Set.mem_inter_iff, mem_segmentPairSet, Set.mem_prod, Set.mem_union]
    constructor
    · rintro ⟨hseg, hxA, hyA⟩
      rcases hxA with hxL | hxR <;> rcases hyA with hyL | hyR
      · exact Or.inl ⟨hxL, hyL⟩
      · exact absurd hseg (segment_not_subset_halfCubePair hn k hxL hyR)
      · exact absurd (by rwa [segment_symm] : segment ℝ y x ⊆ A)
          (segment_not_subset_halfCubePair hn k hyL hxR)
      · exact Or.inr ⟨hxR, hyR⟩
    · rintro (⟨hxL, hyL⟩ | ⟨hxR, hyR⟩)
      · exact ⟨(eBox_convex n _ _).segment_subset hxL hyL |>.trans Set.subset_union_left,
          Or.inl hxL, Or.inl hyL⟩
      · exact ⟨(eBox_convex n _ _).segment_subset hxR hyR |>.trans Set.subset_union_right,
          Or.inr hxR, Or.inr hyR⟩
  have hdisj : Disjoint (L ×ˢ L) (R ×ˢ R) :=
    Set.disjoint_left.mpr fun _ hpL hpR ↦ (disjoint_halfLeft_halfRight hn k).le_bot ⟨hpL.1, hpR.1⟩
  have hnum : ((volume.restrict A).prod (volume.restrict A)).real (segmentPairSet A) =
      (volume.real L) ^ 2 + (volume.real R) ^ 2 := by
    rw [Measure.real, Measure.prod_restrict,
      Measure.restrict_apply (measurableSet_segmentPairSet (halfCubePair hn k).isCompact.isClosed),
      hseg_eq, measure_union hdisj
        ((halfRightBox hn k).isCompact.isClosed.measurableSet.prod
          (halfRightBox hn k).isCompact.isClosed.measurableSet),
      Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_add (ENNReal.mul_ne_top (halfLeftBox hn k).isCompact.measure_lt_top.ne
        (halfLeftBox hn k).isCompact.measure_lt_top.ne)
        (ENNReal.mul_ne_top (halfRightBox hn k).isCompact.measure_lt_top.ne
          (halfRightBox hn k).isCompact.measure_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, sq, sq]; rfl
  rw [prob_def, hnum, volumeReal_halfLeft hn k, volumeReal_halfRight hn k,
    volumeReal_halfCubePair hn k]
  have hu : 1 - halfGap k ≠ 0 := by linarith [halfGap_le_half k]
  field_simp [hu]; ring

private lemma ci_halfCubePair {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ci (halfCubePair hn k) = 1 / 2 := by
  have hsup : sSup ((fun S : Set (EuclideanSpace ℝ (Fin n)) ↦ volume.real S) ''
      {S : Set (EuclideanSpace ℝ (Fin n)) |
        Convex ℝ S ∧ S ⊆ (halfCubePair hn k : Set _)}) = 1 - halfGap k := by
    refine le_antisymm (csSup_le (ci_num_nonempty _) ?_) ?_
    · rintro _ ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩
      rcases convex_subset_halfCubePair_cases hn k hS_conv hS_sub with hL | hR
      · rw [← volumeReal_halfLeft hn k]
        exact measureReal_mono hL (halfLeftBox hn k).isCompact.measure_lt_top.ne
      · rw [← volumeReal_halfRight hn k]
        exact measureReal_mono hR (halfRightBox hn k).isCompact.measure_lt_top.ne
    · refine le_csSup (ci_num_bddAbove _) ⟨(halfLeftBox hn k : Set _),
        ⟨eBox_convex n _ _, ?_⟩, volumeReal_halfLeft hn k⟩
      rw [halfCubePair, NonemptyCompacts.coe_sup]; exact Set.subset_union_left
  rw [ci_def, hsup, volumeReal_halfCubePair hn k]
  have hu : 1 - halfGap k ≠ 0 := by linarith [halfGap_le_half k]
  field_simp [hu]

private lemma tendsto_halfCubePair_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k ↦ (⟨halfCubePair hn k, halfCubePair_nontrivial hn k⟩ :
      NontrivialCompacts (EuclideanSpace ℝ (Fin n)))) atTop
      (𝓝 ⟨fullSlab hn, fullSlab_nontrivial hn⟩) :=
  tendsto_subtype_rng.mpr (tendsto_halfCubePair hn)

private lemma prob_fullSlab {n : ℕ} (hn : 1 ≤ n) : prob (fullSlab hn) = 1 :=
  prob_eq_one_of_convex (eBox_convex n _ _) (by rw [volumeReal_fullSlab hn]; norm_num)

private lemma ci_fullSlab {n : ℕ} (hn : 1 ≤ n) : ci (fullSlab hn) = 1 :=
  ci_eq_one_of_convex (eBox_convex n _ _) (by rw [volumeReal_fullSlab hn]; norm_num)

/-- For every `n ≥ 1`, `prob` is discontinuous on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`,
witnessed by two half-cubes converging to a full slab (`prob B_k = 1 / 2 → 1 / 2 ≠ 1 = prob B`).
-/
theorem not_continuous_prob {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (prob (E := EuclideanSpace ℝ (Fin n))) :=
  not_continuous_const_seq (tendsto_halfCubePair hn) (prob_halfCubePair hn)
    (by rw [prob_fullSlab hn]; norm_num)

/-- For every `n ≥ 1`, `prob` is discontinuous on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`.
-/
theorem not_continuous_prob_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ prob A.1) :=
  not_continuous_const_seq (tendsto_halfCubePair_nontrivial hn) (prob_halfCubePair hn)
    (by rw [prob_fullSlab hn]; norm_num)

/-- For every `n ≥ 1`, `ci` is discontinuous even when restricted to the positive-volume domain
`{A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) | 0 < volume.real (A : Set _)}` (refuting line
413 and Table 1 at line 421 of arXiv:2306.02041v1). -/
theorem not_continuousOn_ci_pos_volume {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousOn (ci (E := EuclideanSpace ℝ (Fin n)))
      {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
        0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))} :=
  not_continuousOn_const_seq (fun k ↦ volumeReal_halfCubePair_pos hn k)
    (by rw [Set.mem_ofPred_eq, volumeReal_fullSlab hn]; norm_num) (tendsto_halfCubePair hn)
    (ci_halfCubePair hn) (by rw [ci_fullSlab hn]; norm_num)

/-- For every `n ≥ 1`, `ci` is discontinuous on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_continuous_ci {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (ci (E := EuclideanSpace ℝ (Fin n))) :=
  fun hc ↦ not_continuousOn_ci_pos_volume hn hc.continuousOn

/-- For every `n ≥ 1`, `ci` is discontinuous on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`.
-/
theorem not_continuous_ci_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    ¬ Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ ci A.1) :=
  not_continuous_const_seq (tendsto_halfCubePair_nontrivial hn) (ci_halfCubePair hn)
    (by rw [ci_fullSlab hn]; norm_num)

end HalfCubesDiscontinuity


end ConvexityMeasure

end Papers.arxiv_2306_02041
