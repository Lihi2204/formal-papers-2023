module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08055.Defs

import PaperLib.MeasureTheory.Geometric.GolabSemicontinuity
import PaperLib.MeasureTheory.Geometric.WazewskiContinuum
import PaperLib.Topology.Hyperspace.ConnectedLimits
import PaperLib.Topology.Path.ArcConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.Monotone
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Maximum Distance Minimizers and the Analyst's Traveling Salesman Problem

This module formalizes the existence and uniform boundedness of `r`-maximum distance minimizers and
Analyst's Traveling Salesman Problem (ATSP) minimizers in `EuclideanSpace ℝ (Fin n)`, the monotone
small-radius limits of `Λ(B(E, r), r)` and `Λ(E, r)` to `atspInfimum E`, Hausdorff convergence of
`r`-maximum distance minimizers to ATSP minimizers as `r → 0⁺` via Blaschke selection and Gołąb's
lower semicontinuity theorem, full-sequence Hausdorff convergence when the ATSP minimizer is unique
(in particular for every rectifiable curve `E` and for two-point sets `{a, b}`), and the
un-thickened target counterparts.

## Main declarations

- `subset_closedBall_of_isMaxDistMinimizer`, `exists_isMaxDistMinimizer`: uniform ball confinement
  and direct-method existence of `r`-maximum distance minimizers for bounded `E ⊆ ℝⁿ` and `0 < r`.
- `IsAtspMinimizer`, `exists_isAtspMinimizer`: minimal-length rectifiable curves containing `E` and
  their direct-method existence whenever `E` is contained in a rectifiable curve.
- `tendsto_mdpInfimum_cthickening_nhdsGT`, `tendsto_mdpInfimum_nhdsGT`: right-hand convergence of
  `mdpInfimum (Metric.cthickening r E) r` and `mdpInfimum E r` to `atspInfimum E` as `r → 0⁺`.
- `isAtspMinimizer_of_tendsto_hausdorffDist_cthickening`,
  `exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp`,
  `exists_seq_isMaxDistMinimizer_cthickening_tendsto_atsp`: cluster-point optimality,
  Blaschke-subsequence convergence, and sequential existence of `r_j`-minimizers of `B(E, r_j)`
  converging in Hausdorff distance and `1`-dimensional Hausdorff measure to an ATSP minimizer.
- `tendsto_hausdorffDist_of_unique_isAtspMinimizer_cthickening`,
  `eq_of_isAtspMinimizer_of_isRectifiableCurve`,
  `exists_isMaxDistMinimizer_cthickening_tendsto_self_of_isRectifiableCurve`:
  full-sequence Hausdorff convergence without passing to a subsequence under ATSP uniqueness, and
  unconditional full-sequence convergence to `E` whenever `E` is itself a rectifiable curve.
- `exists_subseq_isMaxDistMinimizer_tendsto_atsp`,
  `exists_seq_isMaxDistMinimizer_tendsto_atsp`,
  `exists_isMaxDistMinimizer_tendsto_atsp_of_unique`,
  `exists_isMaxDistMinimizer_tendsto_self_of_isRectifiableCurve`:
  un-thickened counterparts for `r_j`-minimizers of `E`.
- `eq_segment_of_isAtspMinimizer_pair`,
  `tendsto_hausdorffDist_segment_of_isMaxDistMinimizer_pair_planar`:
  uniqueness of `segment ℝ a b` as the ATSP minimizer of `{a, b}` and unconditional full-sequence
  convergence on a disconnected planar two-point set.

## Source correspondence

Formalizes Section 2 and the associated introductory statements of `arXiv:2309.08055`
(`AsymptoticsPaper.tex`):
- Section 1 (`\label{sec: intro}`, lines 327, 344, 353–365, 386): existence of `r`-maximum distance
  minimizers, definition of ATSP solutions, and summary of `r → 0⁺` convergence.
- Section 2 (`\label{sec: MDP_ATP}`, lines 416–470):
  `tendsto_mdpInfimum_cthickening_nhdsGT`,
  `isAtspMinimizer_of_tendsto_hausdorffDist_cthickening`,
  `exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp`,
  `exists_seq_isMaxDistMinimizer_cthickening_tendsto_atsp`.
- Section 2 (`\label{rem:neigh MDP to ATSP B(E,r) to E}`, lines 472–479):
  `tendsto_mdpInfimum_nhdsGT`, `isAtspMinimizer_of_tendsto_hausdorffDist`,
  `exists_subseq_isMaxDistMinimizer_tendsto_atsp`, `exists_seq_isMaxDistMinimizer_tendsto_atsp`.
- Note on Blaschke subsequence extraction (`\label{thm: neigh MDP to ATSP}`, lines 356–363 and
  428–470): the proof starts from an arbitrary sequence `r_i → 0⁺` (line 444) and applies Blaschke
  selection to extract a convergent subsequence denoted again by `r_j` (line 450). Measure
  convergence `(μH[1] (Γ_i)).toReal → atspInfimum E` holds along the full sequence `r_i → 0⁺`
  (`tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer_cthickening`), while Hausdorff
  convergence holds along a Blaschke subsequence for every `r_i → 0⁺`
  (`exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp`) and along the full sequence
  whenever the ATSP minimizer is unique
  (`tendsto_hausdorffDist_of_unique_isAtspMinimizer_cthickening`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08055

open Set Filter Metric MeasureTheory MeasureTheory.Measure Bornology TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace unitInterval

/-! ### Directed Hausdorff excess and closed-thickening convergence -/

private theorem bddAbove_image_infDist_of_isBounded {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsBounded A) (hB : B.Nonempty) :
    BddAbove ((fun x ↦ infDist x B) '' A) := by
  rcases hB with ⟨p, hp⟩
  obtain ⟨R, hR⟩ := hA.subset_closedBall p
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (infDist_le_dist_of_mem hp).trans ((mem_closedBall.mp (hR hx)).trans (le_max_left R 0))

/-- For bounded `A ⊆ ℝⁿ`, nonempty `B ⊆ ℝⁿ`, and `x ∈ A`,
`Metric.infDist x B ≤ Metric.directedHausdorffDist A B`. -/
theorem infDist_le_directedHausdorffDist_of_isBounded {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsBounded A) (hB : B.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) :
    infDist x B ≤ directedHausdorffDist A B := by
  rw [directedHausdorffDist_def]
  exact le_csSup (bddAbove_image_infDist_of_isBounded hA hB) ⟨x, hx, rfl⟩

/-- If `A ⊆ B` in `ℝⁿ`, then `Metric.directedHausdorffDist A B = 0`. -/
theorem directedHausdorffDist_eq_zero_of_subset {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    directedHausdorffDist A B = 0 := by
  refine le_antisymm ?_ directedHausdorffDist_nonneg
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · rw [directedHausdorffDist_def]
    refine csSup_le (hAne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (infDist_zero_of_mem (hAB hx)).le

/-- If `A ⊆ ℝⁿ` is bounded, `B ⊆ ℝⁿ` is closed and nonempty, and
`Metric.directedHausdorffDist A B = 0`, then `A ⊆ B`. -/
theorem subset_of_directedHausdorffDist_eq_zero {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsBounded A) (hB_closed : IsClosed B)
    (hB_ne : B.Nonempty) (hzero : directedHausdorffDist A B = 0) :
    A ⊆ B := by
  intro x hx
  rw [hB_closed.mem_iff_infDist_zero hB_ne]
  exact le_antisymm
    ((infDist_le_directedHausdorffDist_of_isBounded hA hB_ne hx).trans hzero.le) infDist_nonneg

/-- Directed triangle inequality for `Metric.directedHausdorffDist` on bounded sets `A, B ⊆ ℝⁿ`
with `B` nonempty (requiring no compactness of `A`, `B`, or `C`). -/
theorem directedHausdorffDist_triangle_of_isBounded {n : ℕ}
    {A B C : Set (EuclideanSpace ℝ (Fin n))} (hA : IsBounded A) (hB : IsBounded B)
    (hBne : B.Nonempty) :
    directedHausdorffDist A C ≤ directedHausdorffDist A B + directedHausdorffDist B C := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [directedHausdorffDist_empty_left, zero_add]
    exact directedHausdorffDist_nonneg
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simpa only [directedHausdorffDist_empty_right, add_zero] using directedHausdorffDist_nonneg
  rw [directedHausdorffDist_def]
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hBne).mp (lt_add_of_pos_right (infDist x B) hε)
  calc
    infDist x C ≤ infDist y C + dist x y := infDist_le_infDist_add_dist
    _ < directedHausdorffDist B C + (infDist x B + ε) :=
      add_lt_add_of_le_of_lt
        (infDist_le_directedHausdorffDist_of_isBounded hB hCne hy) hxy
    _ ≤ directedHausdorffDist B C + (directedHausdorffDist A B + ε) :=
      add_le_add_right
        (add_le_add_left (infDist_le_directedHausdorffDist_of_isBounded hA hBne hx) _) _
    _ = directedHausdorffDist A B + directedHausdorffDist B C + ε := by ring

/-- On nonempty compact subsets `A, B ⊆ ℝⁿ`, `Metric.directedHausdorffDist A B` is bounded above by
`Metric.hausdorffDist A B`. -/
theorem directedHausdorffDist_le_hausdorffDist_of_isCompact {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) :
    directedHausdorffDist A B ≤ hausdorffDist A B := by
  rw [← max_directedHausdorffDist_eq_hausdorffDist hA hAne hB hBne]
  exact le_max_left _ _

/-- For any nonempty set `E ⊆ ℝⁿ` and `0 ≤ r`,
`Metric.hausdorffDist (Metric.cthickening r E) E ≤ r`. -/
theorem hausdorffDist_cthickening_le {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffDist (Metric.cthickening r E) E ≤ r := by
  refine hausdorffDist_le_of_infDist hr ?_ ?_
  · exact fun x hx ↦ (TauCeti.mem_cthickening_iff_infDist_le hE hr).mp hx
  · exact fun x hx ↦ (infDist_zero_of_mem (self_subset_cthickening E hx)).le.trans hr

/-- For any nonempty set `E ⊆ ℝⁿ` and nonnegative radii `r j → 0`,
`Metric.hausdorffDist (Metric.cthickening (r j) E) E → 0`. -/
theorem tendsto_hausdorffDist_cthickening {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E.Nonempty) {r : ℕ → ℝ} (hr_nonneg : ∀ j, 0 ≤ r j)
    (hr_lim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j ↦ hausdorffDist (Metric.cthickening (r j) E) E) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ hausdorffDist_nonneg)
    (fun j ↦ hausdorffDist_cthickening_le hE (hr_nonneg j)) hr_lim

/-! ### Uniform boundedness and direct-method existence of `r`-minimizers and ATSP minimizers -/

/-- Any admissible rectifiable curve `Γ ∈ mdpAdmissible E r` (`0 ≤ r`) for a set `E` containing
`e₀` is confined to `Metric.closedBall e₀ (r + (μH[1] Γ).toReal)`. -/
theorem subset_closedBall_of_mem_mdpAdmissible {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ E)
    {r : ℝ} (hr : 0 ≤ r) (hΓ : Γ ∈ mdpAdmissible E r) :
    Γ ⊆ Metric.closedBall e₀ (r + (μH[1] Γ).toReal) := by
  rcases mem_mdpAdmissible_iff.mp hΓ with ⟨hΓ_curve, hEΓ⟩
  have hp₀ : e₀ ∈ {x | ∃ y ∈ Γ, dist x y ≤ r} :=
    cthickening_eq_setOf_exists_dist_le hΓ_curve.isCompact hr ▸ hEΓ he₀
  rcases hp₀ with ⟨p₀, hp₀Γ, hep₀⟩
  intro x hx
  rw [mem_closedBall]
  calc
    dist x e₀ ≤ dist x p₀ + dist p₀ e₀ := dist_triangle x p₀ e₀
    _ = dist p₀ x + dist e₀ p₀ := by rw [dist_comm x p₀, dist_comm p₀ e₀]
    _ ≤ (μH[1] Γ).toReal + r :=
      add_le_add (hΓ_curve.dist_le_toReal_hausdorffMeasure hp₀Γ hx) hep₀
    _ = r + (μH[1] Γ).toReal := add_comm _ _

/-- Automatic uniform boundedness of `r`-maximum distance minimizers: if `e₀ ∈ E`, `0 ≤ r`, and
`IsMaxDistMinimizer E r Γ`, then `Γ ⊆ Metric.closedBall e₀ (r + (μH[1] Γ).toReal)`. -/
theorem subset_closedBall_of_isMaxDistMinimizer {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ E)
    {r : ℝ} (hr : 0 ≤ r) (hΓ : IsMaxDistMinimizer E r Γ) :
    Γ ⊆ Metric.closedBall e₀ (r + (μH[1] Γ).toReal) :=
  subset_closedBall_of_mem_mdpAdmissible he₀ hr hΓ.mem_mdpAdmissible

/-- Automatic uniform boundedness of `r`-maximum distance minimizers of `Metric.cthickening r E`:
if `e₀ ∈ E`, `0 ≤ r`, and `IsMaxDistMinimizer (Metric.cthickening r E) r Γ`, then
`Γ ⊆ Metric.closedBall e₀ (r + (μH[1] Γ).toReal)`. -/
theorem subset_closedBall_of_isMaxDistMinimizer_cthickening {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ E)
    {r : ℝ} (hr : 0 ≤ r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) :
    Γ ⊆ Metric.closedBall e₀ (r + (μH[1] Γ).toReal) :=
  subset_closedBall_of_isMaxDistMinimizer (self_subset_cthickening E he₀) hr hΓ

/-- Direct-method existence of `r`-maximum distance minimizers: for any bounded set `E ⊆ ℝⁿ` and
`0 < r`, there exists a rectifiable curve `Γ` such that `IsMaxDistMinimizer E r Γ`. -/
theorem exists_isMaxDistMinimizer {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsBounded E) {r : ℝ} (hr : 0 < r) :
    ∃ Γ, IsMaxDistMinimizer E r Γ := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
    refine ⟨{(0 : EuclideanSpace ℝ (Fin n))},
      isMaxDistMinimizer_iff.mpr ⟨isRectifiableCurve_singleton 0, empty_subset _, ?_⟩⟩
    simp
  obtain ⟨R₀, hR₀⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hER : E ⊆ Metric.closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  have hex : ∀ k : ℕ, ∃ Γ', IsRectifiableCurve Γ' ∧ E ⊆ Metric.cthickening r Γ' ∧
      (μH[1] Γ').toReal < mdpInfimum E r + 1 / ((k : ℝ) + 1) := fun k ↦
    (mdpInfimum_lt_iff_of_isBounded hE hr).mp (lt_add_of_pos_right _ (by positivity))
  choose Γ₁ hΓ₁_curve hΓ₁_cov hΓ₁_lt using hex
  let Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ MeasureTheory.closedBallProj 0 R '' Γ₁ k
  have hΓ_curve : ∀ k, IsRectifiableCurve (Γ k) :=
    fun k ↦ (hΓ₁_curve k).image_closedBallProj 0 hR
  have hΓ_sub : ∀ k, Γ k ⊆ Metric.closedBall 0 R :=
    fun k ↦ closedBallProj_image_subset_closedBall 0 hR (Γ₁ k)
  have hΓ_cov : ∀ k, E ⊆ Metric.cthickening r (Γ k) :=
    fun k ↦ subset_cthickening_image_closedBallProj hR hER (hΓ₁_cov k)
  have hΓ_meas : ∀ k, μH[1] (Γ k) ≤ ENNReal.ofReal (mdpInfimum E r + 1 / ((k : ℝ) + 1)) := by
    intro k
    calc
      μH[1] (Γ k) ≤ μH[1] (Γ₁ k) := hausdorffMeasure_image_closedBallProj_le 0 hR (Γ₁ k)
      _ = ENNReal.ofReal (μH[1] (Γ₁ k)).toReal :=
        (ENNReal.ofReal_toReal (hΓ₁_curve k).hausdorffMeasure_ne_top).symm
      _ ≤ ENNReal.ofReal (mdpInfimum E r + 1 / ((k : ℝ) + 1)) :=
        ENNReal.ofReal_le_ofReal (hΓ₁_lt k).le
  let KC : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ⟨⟨Γ k, (hΓ_curve k).isCompact⟩, (hΓ_curve k).nonempty⟩
  obtain ⟨K₀, φ, -, hK₀_conn, hφ_mono, htend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (K := KC) hΓ_sub
      (Eventually.of_forall fun k ↦ (hΓ_curve k).isConnected)
  let Γ₀ : Set (EuclideanSpace ℝ (Fin n)) := K₀
  have htend' : Tendsto (fun j ↦ hausdorffDist (Γ (φ j)) Γ₀) atTop (𝓝 0) := htend
  have hΓ₀_cov : E ⊆ Metric.cthickening r Γ₀ := by
    rw [subset_cthickening_iff_directedHausdorffDist_le hE K₀.nonempty hr.le]
    have hlim : Tendsto (fun j ↦ r + hausdorffDist (Γ (φ j)) Γ₀) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add htend'
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
    calc
      directedHausdorffDist E Γ₀
        ≤ directedHausdorffDist E (Γ (φ j)) + directedHausdorffDist (Γ (φ j)) Γ₀ :=
        directedHausdorffDist_triangle_of_isBounded hE (hΓ_curve (φ j)).isBounded
          (hΓ_curve (φ j)).nonempty
      _ ≤ r + hausdorffDist (Γ (φ j)) Γ₀ :=
        add_le_add
          (directedHausdorffDist_le_of_subset_cthickening (hΓ_curve (φ j)).nonempty hr.le
            (hΓ_cov (φ j)))
          (directedHausdorffDist_le_hausdorffDist_of_isCompact (hΓ_curve (φ j)).isCompact
            (hΓ_curve (φ j)).nonempty K₀.isCompact K₀.nonempty)
  have hgolab := (MeasureTheory.hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist
    K₀.nonempty K₀.isCompact
    (Eventually.of_forall fun j ↦
      ⟨(hΓ_curve (φ j)).nonempty, (hΓ_curve (φ j)).isCompact, (hΓ_curve (φ j)).isConnected⟩)
    htend').2
  have hbound_tend :
      Tendsto (fun j ↦ ENNReal.ofReal (mdpInfimum E r + 1 / ((φ j : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal (mdpInfimum E r))) := by
    have h1 : Tendsto (fun j ↦ mdpInfimum E r + 1 / ((φ j : ℝ) + 1)) atTop
        (𝓝 (mdpInfimum E r + 0)) :=
      tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at h1
    exact ENNReal.tendsto_ofReal h1
  have hle_inf : μH[1] Γ₀ ≤ ENNReal.ofReal (mdpInfimum E r) :=
    hgolab.trans
      ((liminf_le_liminf (Eventually.of_forall fun j ↦ hΓ_meas (φ j))).trans_eq
        hbound_tend.liminf_eq)
  have hΓ₀_curve : IsRectifiableCurve Γ₀ :=
    isRectifiableCurve_iff.mpr
      ⟨K₀.nonempty, K₀.isCompact, hK₀_conn, hle_inf.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨Γ₀, isMaxDistMinimizer_iff.mpr
    ⟨hΓ₀_curve, hΓ₀_cov, le_antisymm ?_ (mdpInfimum_le_of_mem hΓ₀_curve hΓ₀_cov)⟩⟩
  exact ENNReal.toReal_le_of_le_ofReal (mdpInfimum_nonneg E r) hle_inf

/-- Direct-method existence of `r`-maximum distance minimizers of `Metric.cthickening r E` for any
bounded set `E ⊆ ℝⁿ` and `0 < r`. -/
theorem exists_isMaxDistMinimizer_cthickening {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsBounded E) {r : ℝ} (hr : 0 < r) :
    ∃ Γ, IsMaxDistMinimizer (Metric.cthickening r E) r Γ :=
  exists_isMaxDistMinimizer hE.cthickening hr

/-- A set `Γ ⊆ ℝⁿ` is a solution (minimizer) to the Analyst's Traveling Salesman Problem for `E`
if `Γ` is a rectifiable curve containing `E` and `(μH[1] Γ).toReal = atspInfimum E`. -/
def IsAtspMinimizer {n : ℕ} (E Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRectifiableCurve Γ ∧ E ⊆ Γ ∧ (μH[1] Γ).toReal = atspInfimum E

theorem isAtspMinimizer_def {n : ℕ} (E Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsAtspMinimizer E Γ = (IsRectifiableCurve Γ ∧ E ⊆ Γ ∧ (μH[1] Γ).toReal = atspInfimum E) := by
  rfl

@[simp, grind =]
theorem isAtspMinimizer_iff {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsAtspMinimizer E Γ ↔ IsRectifiableCurve Γ ∧ E ⊆ Γ ∧ (μH[1] Γ).toReal = atspInfimum E := by
  rfl

namespace IsAtspMinimizer

section
variable {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))}

theorem isRectifiableCurve (h : IsAtspMinimizer E Γ) : IsRectifiableCurve Γ := h.1
theorem subset (h : IsAtspMinimizer E Γ) : E ⊆ Γ := h.2.1
theorem toReal_hausdorffMeasure_eq (h : IsAtspMinimizer E Γ) :
    (μH[1] Γ).toReal = atspInfimum E := h.2.2
end

end IsAtspMinimizer

/-- Variational characterization of `IsAtspMinimizer`: `Γ` is an ATSP minimizer for `E` if and only
if `Γ` is a rectifiable curve containing `E` and `μH[1] Γ ≤ μH[1] Γ'` for every rectifiable curve
`Γ'` containing `E`. -/
theorem isAtspMinimizer_iff_forall_le {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsAtspMinimizer E Γ ↔
      IsRectifiableCurve Γ ∧ E ⊆ Γ ∧
        ∀ Γ', IsRectifiableCurve Γ' → E ⊆ Γ' → μH[1] Γ ≤ μH[1] Γ' := by
  refine ⟨fun ⟨hΓ, hE, heq⟩ ↦ ⟨hΓ, hE, fun Γ' hΓ' hEΓ' ↦ ?_⟩,
    fun ⟨hΓ, hE, hle⟩ ↦ ⟨hΓ, hE, ?_⟩⟩
  · rw [← ENNReal.toReal_le_toReal hΓ.hausdorffMeasure_ne_top hΓ'.hausdorffMeasure_ne_top, heq]
    exact atspInfimum_le_of_subset hΓ' hEΓ'
  · refine le_antisymm ?_ (atspInfimum_le_of_subset hΓ hE)
    rw [le_atspInfimum_iff ⟨Γ, hΓ, hE⟩]
    intro Γ' hΓ' hEΓ'
    exact (ENNReal.toReal_le_toReal hΓ.hausdorffMeasure_ne_top hΓ'.hausdorffMeasure_ne_top).mpr
      (hle Γ' hΓ' hEΓ')

/-- Direct-method existence of ATSP minimizers: whenever `E ⊆ ℝⁿ` can be covered by a rectifiable
curve, there exists a rectifiable curve `Γ₀` such that `IsAtspMinimizer E Γ₀`. -/
theorem exists_isAtspMinimizer {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    ∃ Γ₀, IsAtspMinimizer E Γ₀ := by
  rcases hE with ⟨Γ₁, hΓ₁, hE₁⟩
  obtain ⟨R₀, hR₀⟩ := hΓ₁.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hΓ₁R : Γ₁ ⊆ Metric.closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨Γ₀, hΓ₀_mem, hΓ₀_min⟩ :=
    MeasureTheory.exists_isCompact_isConnected_superset_hausdorffMeasure_eq_iInf
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
      ⟨Γ₁, hΓ₁.nonempty, hΓ₁.isCompact, hΓ₁.isConnected, hE₁, hΓ₁R⟩
  have hle_all : ∀ Γ', IsRectifiableCurve Γ' → E ⊆ Γ' → μH[1] Γ₀ ≤ μH[1] Γ' := by
    intro Γ' hΓ' hEΓ'
    let K' := MeasureTheory.closedBallProj 0 R '' Γ'
    have hK'_curve : IsRectifiableCurve K' := hΓ'.image_closedBallProj 0 hR
    have hEK' : E ⊆ K' := by
      intro x hx
      refine ⟨x, hEΓ' hx, MeasureTheory.closedBallProj_eq_self_of_mem (hΓ₁R (hE₁ hx))⟩
    have hK'_mem : K'.Nonempty ∧ IsCompact K' ∧ IsConnected K' ∧ E ⊆ K' ∧
        K' ⊆ Metric.closedBall 0 R :=
      ⟨hK'_curve.nonempty, hK'_curve.isCompact, hK'_curve.isConnected, hEK',
        closedBallProj_image_subset_closedBall 0 hR Γ'⟩
    calc
      μH[1] Γ₀ ≤ μH[1] K' := hΓ₀_min ▸ iInf₂_le K' hK'_mem
      _ ≤ μH[1] Γ' := hausdorffMeasure_image_closedBallProj_le 0 hR Γ'
  have hΓ₀_curve : IsRectifiableCurve Γ₀ :=
    isRectifiableCurve_iff.mpr ⟨hΓ₀_mem.1, hΓ₀_mem.2.1, hΓ₀_mem.2.2.1,
      (hle_all Γ₁ hΓ₁ hE₁).trans_lt hΓ₁.hausdorffMeasure_lt_top⟩
  exact ⟨Γ₀, isAtspMinimizer_iff_forall_le.mpr ⟨hΓ₀_curve, hΓ₀_mem.2.2.2.1, hle_all⟩⟩

/-! ### Cluster-point optimality and monotone small-radius limits of MDP infima -/

private theorem isBounded_of_subset_isRectifiableCurve {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    IsBounded E := by
  rcases hE with ⟨Γ, hΓ, hsub⟩
  exact hΓ.isBounded.subset hsub

private theorem subset_of_tendsto_hausdorffDist_cthickening {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hE_bdd : IsBounded E)
    {r : ℕ → ℝ} (hr_nonneg : ∀ j, 0 ≤ r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_comp : ∀ j, (Γ j).Nonempty ∧ IsCompact (Γ j))
    (hΓ_cov : ∀ j, Metric.cthickening (r j) E ⊆ Metric.cthickening (r j) (Γ j))
    (hΓ₀_ne : Γ₀.Nonempty) (hΓ₀_comp : IsCompact Γ₀)
    (htend : Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀) atTop (𝓝 0)) :
    E ⊆ Γ₀ := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact empty_subset Γ₀
  refine subset_of_directedHausdorffDist_eq_zero hE_bdd hΓ₀_comp.isClosed hΓ₀_ne ?_
  refine le_antisymm ?_ directedHausdorffDist_nonneg
  have hzero : ∀ j, directedHausdorffDist E (Metric.cthickening (r j) E) = 0 :=
    fun j ↦ directedHausdorffDist_eq_zero_of_subset (self_subset_cthickening E)
  have hlim0 : Tendsto (fun j ↦ (0 : ℝ) + r j + hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (0 : ℝ)).add hr_lim).add htend
    simpa using h1
  have hlim : Tendsto (fun j ↦ directedHausdorffDist E (Metric.cthickening (r j) E) + r j +
      hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) :=
    hlim0.congr fun j ↦ by rw [hzero j]
  refine ge_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
  have hct_ne : (Metric.cthickening (r j) E).Nonempty := hE_ne.mono (self_subset_cthickening E)
  calc
    directedHausdorffDist E Γ₀
      ≤ directedHausdorffDist E (Metric.cthickening (r j) E) +
          directedHausdorffDist (Metric.cthickening (r j) E) Γ₀ :=
      directedHausdorffDist_triangle_of_isBounded hE_bdd hE_bdd.cthickening hct_ne
    _ ≤ directedHausdorffDist E (Metric.cthickening (r j) E) +
          (directedHausdorffDist (Metric.cthickening (r j) E) (Γ j) +
            directedHausdorffDist (Γ j) Γ₀) :=
      add_le_add_right
        (directedHausdorffDist_triangle_of_isBounded hE_bdd.cthickening (hΓ_comp j).2.isBounded
          (hΓ_comp j).1) _
    _ = directedHausdorffDist E (Metric.cthickening (r j) E) +
          directedHausdorffDist (Metric.cthickening (r j) E) (Γ j) +
            directedHausdorffDist (Γ j) Γ₀ := by ring
    _ ≤ directedHausdorffDist E (Metric.cthickening (r j) E) + r j +
          hausdorffDist (Γ j) Γ₀ :=
      add_le_add
        (add_le_add_right
          (directedHausdorffDist_le_of_subset_cthickening (hΓ_comp j).1 (hr_nonneg j) (hΓ_cov j))
          _)
        (directedHausdorffDist_le_hausdorffDist_of_isCompact (hΓ_comp j).2 (hΓ_comp j).1
          hΓ₀_comp hΓ₀_ne)

private theorem subset_of_tendsto_hausdorffDist {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hE_bdd : IsBounded E)
    {r : ℕ → ℝ} (hr_nonneg : ∀ j, 0 ≤ r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_comp : ∀ j, (Γ j).Nonempty ∧ IsCompact (Γ j))
    (hΓ_cov : ∀ j, E ⊆ Metric.cthickening (r j) (Γ j))
    (hΓ₀_ne : Γ₀.Nonempty) (hΓ₀_comp : IsCompact Γ₀)
    (htend : Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀) atTop (𝓝 0)) :
    E ⊆ Γ₀ := by
  refine subset_of_directedHausdorffDist_eq_zero hE_bdd hΓ₀_comp.isClosed hΓ₀_ne ?_
  refine le_antisymm ?_ directedHausdorffDist_nonneg
  have hlim : Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀ + r j) atTop (𝓝 (0 + 0)) :=
    htend.add hr_lim
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
  calc
    directedHausdorffDist E Γ₀
      ≤ directedHausdorffDist E (Γ j) + directedHausdorffDist (Γ j) Γ₀ :=
      directedHausdorffDist_triangle_of_isBounded hE_bdd (hΓ_comp j).2.isBounded (hΓ_comp j).1
    _ = directedHausdorffDist (Γ j) Γ₀ + directedHausdorffDist E (Γ j) := add_comm _ _
    _ ≤ hausdorffDist (Γ j) Γ₀ + r j :=
      add_le_add
        (directedHausdorffDist_le_hausdorffDist_of_isCompact (hΓ_comp j).2 (hΓ_comp j).1
          hΓ₀_comp hΓ₀_ne)
        (directedHausdorffDist_le_of_subset_cthickening (hΓ_comp j).1 (hr_nonneg j) (hΓ_cov j))

private theorem isAtspMinimizer_of_tendsto_hausdorffDist_of_subset {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hsub : E ⊆ Γ₀)
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_curve : ∀ j, IsRectifiableCurve (Γ j))
    (hM_real : ∀ j, (μH[1] (Γ j)).toReal ≤ atspInfimum E)
    (hΓ₀_ne : Γ₀.Nonempty) (hΓ₀_comp : IsCompact Γ₀)
    (htend : Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀) atTop (𝓝 0)) :
    IsAtspMinimizer E Γ₀ := by
  have hM : ∀ j, μH[1] (Γ j) ≤ ENNReal.ofReal (atspInfimum E) := fun j ↦ by
    rw [← ENNReal.ofReal_toReal (hΓ_curve j).hausdorffMeasure_ne_top]
    exact ENNReal.ofReal_le_ofReal (hM_real j)
  obtain ⟨hΓ₀_conn, hle⟩ := MeasureTheory.hausdorffMeasure_le_of_tendsto_hausdorffDist
    hΓ₀_ne hΓ₀_comp
    (Eventually.of_forall fun j ↦
      ⟨(hΓ_curve j).nonempty, (hΓ_curve j).isCompact, (hΓ_curve j).isConnected⟩)
    (Eventually.of_forall hM) htend
  have hΓ₀_curve : IsRectifiableCurve Γ₀ :=
    isRectifiableCurve_iff.mpr
      ⟨hΓ₀_ne, hΓ₀_comp, hΓ₀_conn, hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hΓ₀_curve, hsub, le_antisymm ?_ (atspInfimum_le_of_subset hΓ₀_curve hsub)⟩
  exact ENNReal.toReal_le_of_le_ofReal (atspInfimum_nonneg E) hle

/-- Cluster-point optimality for `B(E, r_j)`-minimizers: if `E` is contained in a rectifiable curve,
`0 < r j`, `r j → 0`, each `Γ j` is an `r j`-maximum distance minimizer of
`Metric.cthickening (r j) E`, and `Γ j` converges in Hausdorff distance to a nonempty compact set
`Γ₀`, then `IsAtspMinimizer E Γ₀`. -/
theorem isAtspMinimizer_of_tendsto_hausdorffDist_cthickening {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j))
    (hΓ₀_ne : Γ₀.Nonempty) (hΓ₀_comp : IsCompact Γ₀)
    (htend : Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀) atTop (𝓝 0)) :
    IsAtspMinimizer E Γ₀ :=
  isAtspMinimizer_of_tendsto_hausdorffDist_of_subset
    (subset_of_tendsto_hausdorffDist_cthickening
      (isBounded_of_subset_isRectifiableCurve hE) (fun j ↦ (hr_pos j).le) hr_lim
      (fun j ↦ ⟨(hΓ j).isRectifiableCurve.nonempty, (hΓ j).isRectifiableCurve.isCompact⟩)
      (fun j ↦ (hΓ j).subset_cthickening) hΓ₀_ne hΓ₀_comp htend)
    (fun j ↦ (hΓ j).isRectifiableCurve)
    (fun j ↦ (hΓ j).toReal_hausdorffMeasure_eq.trans_le
      (mdpInfimum_cthickening_le_atspInfimum hE (r j)))
    hΓ₀_ne hΓ₀_comp htend

/-- Cluster-point optimality for un-thickened `E`-minimizers: if `E` is contained in a rectifiable
curve, `0 < r j`, `r j → 0`, each `Γ j` is an `r j`-maximum distance minimizer of `E`, and `Γ j`
converges in Hausdorff distance to a nonempty compact set `Γ₀`, then `IsAtspMinimizer E Γ₀`. -/
theorem isAtspMinimizer_of_tendsto_hausdorffDist {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ j, IsMaxDistMinimizer E (r j) (Γ j))
    (hΓ₀_ne : Γ₀.Nonempty) (hΓ₀_comp : IsCompact Γ₀)
    (htend : Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀) atTop (𝓝 0)) :
    IsAtspMinimizer E Γ₀ :=
  isAtspMinimizer_of_tendsto_hausdorffDist_of_subset
    (subset_of_tendsto_hausdorffDist
      (isBounded_of_subset_isRectifiableCurve hE) (fun j ↦ (hr_pos j).le) hr_lim
      (fun j ↦ ⟨(hΓ j).isRectifiableCurve.nonempty, (hΓ j).isRectifiableCurve.isCompact⟩)
      (fun j ↦ (hΓ j).subset_cthickening) hΓ₀_ne hΓ₀_comp htend)
    (fun j ↦ (hΓ j).isRectifiableCurve)
    (fun j ↦ (hΓ j).toReal_hausdorffMeasure_eq.trans_le (mdpInfimum_le_atspInfimum hE (r j)))
    hΓ₀_ne hΓ₀_comp htend

private theorem exists_radius_upper_bound {r : ℕ → ℝ} (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, r i ≤ M := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_lim) 1 zero_lt_one
  refine ⟨1 + ∑ k ∈ Finset.range N, |r k|, by positivity, fun i ↦ ?_⟩
  rcases lt_or_ge i N with hi | hi
  · have hsum : |r i| ≤ ∑ k ∈ Finset.range N, |r k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (r k)) (Finset.mem_range.mpr hi)
    linarith [le_abs_self (r i)]
  · have hdist : |r i| < 1 := by simpa [Real.dist_eq] using hN i hi
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |r k| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg (r k)
    linarith [le_abs_self (r i)]

private theorem exists_projected_subseq_cthickening {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ i, IsMaxDistMinimizer (Metric.cthickening (r i) E) (r i) (Γ i)) :
    ∃ (R : ℝ) (φ : ℕ → ℕ) (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ R ∧ StrictMono φ ∧
        (∀ i, IsMaxDistMinimizer (Metric.cthickening (r i) E) (r i)
          (MeasureTheory.closedBallProj 0 R '' Γ i)) ∧
        IsAtspMinimizer E Γ₀ ∧
        Tendsto (fun j ↦ hausdorffDist (MeasureTheory.closedBallProj 0 R '' Γ (φ j)) Γ₀)
          atTop (𝓝 0) := by
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  obtain ⟨M, -, hM⟩ := exists_radius_upper_bound hr_lim
  obtain ⟨R₀, hR₀⟩ :=
    (hE_bdd.cthickening (δ := M)).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hER : ∀ i, Metric.cthickening (r i) E ⊆ Metric.closedBall 0 R := fun i ↦
    (cthickening_mono (hM i) E).trans
      (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0)))
  let Γp : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ MeasureTheory.closedBallProj 0 R '' Γ i
  have hΓp_min : ∀ i, IsMaxDistMinimizer (Metric.cthickening (r i) E) (r i) (Γp i) :=
    fun i ↦ (hΓ i).image_closedBallProj hR (hER i)
  let KC : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⟨⟨Γp i, (hΓp_min i).isRectifiableCurve.isCompact⟩,
      (hΓp_min i).isRectifiableCurve.nonempty⟩
  obtain ⟨K₀, φ, -, -, hφ_mono, htend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (K := KC)
      (fun i ↦ closedBallProj_image_subset_closedBall 0 hR (Γ i))
      (Eventually.of_forall fun i ↦ (hΓp_min i).isRectifiableCurve.isConnected)
  have hK₀_atsp : IsAtspMinimizer E (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    isAtspMinimizer_of_tendsto_hausdorffDist_cthickening hE
      (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hΓp_min (φ j)) K₀.nonempty K₀.isCompact htend
  exact ⟨R, φ, K₀, hR, hφ_mono, hΓp_min, hK₀_atsp, htend⟩

private theorem exists_projected_subseq {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ i, IsMaxDistMinimizer E (r i) (Γ i)) :
    ∃ (R : ℝ) (φ : ℕ → ℕ) (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ R ∧ StrictMono φ ∧
        (∀ i, IsMaxDistMinimizer E (r i) (MeasureTheory.closedBallProj 0 R '' Γ i)) ∧
        IsAtspMinimizer E Γ₀ ∧
        Tendsto (fun j ↦ hausdorffDist (MeasureTheory.closedBallProj 0 R '' Γ (φ j)) Γ₀)
          atTop (𝓝 0) := by
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  obtain ⟨R₀, hR₀⟩ := hE_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hER : E ⊆ Metric.closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  let Γp : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ MeasureTheory.closedBallProj 0 R '' Γ i
  have hΓp_min : ∀ i, IsMaxDistMinimizer E (r i) (Γp i) :=
    fun i ↦ (hΓ i).image_closedBallProj hR hER
  let KC : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⟨⟨Γp i, (hΓp_min i).isRectifiableCurve.isCompact⟩,
      (hΓp_min i).isRectifiableCurve.nonempty⟩
  obtain ⟨K₀, φ, -, -, hφ_mono, htend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (K := KC)
      (fun i ↦ closedBallProj_image_subset_closedBall 0 hR (Γ i))
      (Eventually.of_forall fun i ↦ (hΓp_min i).isRectifiableCurve.isConnected)
  have hK₀_atsp : IsAtspMinimizer E (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    isAtspMinimizer_of_tendsto_hausdorffDist hE
      (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hΓp_min (φ j)) K₀.nonempty K₀.isCompact htend
  exact ⟨R, φ, K₀, hR, hφ_mono, hΓp_min, hK₀_atsp, htend⟩

private theorem tendsto_nhdsGT_atspInfimum_of_antitoneOn {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nonneg : 0 ≤ f 1)
    (hf_le : ∀ r, f r ≤ atspInfimum E)
    (hex : ∀ r₀ : ℕ → ℝ, (∀ i, 0 < r₀ i) → Tendsto r₀ atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)))
        (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
        StrictMono φ ∧ (∀ j, IsRectifiableCurve (Γ j) ∧ (μH[1] (Γ j)).toReal = f (r₀ (φ j))) ∧
          IsAtspMinimizer E Γ₀ ∧ Tendsto (fun j ↦ hausdorffDist (Γ j) Γ₀) atTop (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 (atspInfimum E)) := by
  have hf_bdd : BddAbove (f '' Ioi 0) := by
    refine ⟨atspInfimum E, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    exact hf_le r
  set L : ℝ := sSup (f '' Ioi 0)
  have htend_L : Tendsto f (𝓝[>] 0) (𝓝 L) := hf_anti.tendsto_nhdsGT hf_bdd
  have hL_le : L ≤ atspInfimum E := by
    refine csSup_le (nonempty_Ioi.image f) ?_
    rintro _ ⟨r, _, rfl⟩
    exact hf_le r
  have hL_nonneg : 0 ≤ L := hf_nonneg.trans (le_csSup hf_bdd ⟨1, zero_lt_one, rfl⟩)
  let r₀ : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hr₀_pos : ∀ i, 0 < r₀ i := fun i ↦ by dsimp [r₀]; positivity
  have hr₀_lim : Tendsto r₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr₀_gt : Tendsto r₀ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr₀_lim, Eventually.of_forall hr₀_pos⟩
  obtain ⟨φ, Γ, Γ₀, hφ_mono, hΓ, hΓ₀_atsp, htend_hd⟩ := hex r₀ hr₀_pos hr₀_lim
  have hgolab := (MeasureTheory.hausdorffMeasure_le_liminf_of_tendsto_hausdorffDist
    hΓ₀_atsp.isRectifiableCurve.nonempty hΓ₀_atsp.isRectifiableCurve.isCompact
    (Eventually.of_forall fun j ↦
      ⟨(hΓ j).1.nonempty, (hΓ j).1.isCompact, (hΓ j).1.isConnected⟩) htend_hd).2
  have hmeas_eq : ∀ j, μH[1] (Γ j) = ENNReal.ofReal (f (r₀ (φ j))) := fun j ↦ by
    rw [← (hΓ j).2, ENNReal.ofReal_toReal (hΓ j).1.hausdorffMeasure_ne_top]
  have hf_sub : Tendsto (fun j ↦ ENNReal.ofReal (f (r₀ (φ j)))) atTop (𝓝 (ENNReal.ofReal L)) :=
    ENNReal.tendsto_ofReal ((htend_L.comp hr₀_gt).comp hφ_mono.tendsto_atTop)
  have hle_L : μH[1] Γ₀ ≤ ENNReal.ofReal L := by
    refine hgolab.trans ?_
    simpa only [hmeas_eq] using hf_sub.liminf_eq.le
  have hatsp_le_L : atspInfimum E ≤ L := by
    rw [← hΓ₀_atsp.toReal_hausdorffMeasure_eq]
    exact ENNReal.toReal_le_of_le_ofReal hL_nonneg hle_L
  rwa [le_antisymm hL_le hatsp_le_L] at htend_L

/-- Monotone small-radius convergence of neighborhood MDP infima: whenever `E ⊆ ℝⁿ` is contained in
a rectifiable curve, `mdpInfimum (Metric.cthickening r E) r` converges to `atspInfimum E` as
`r → 0⁺`. -/
theorem tendsto_mdpInfimum_cthickening_nhdsGT {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    Tendsto (fun r ↦ mdpInfimum (Metric.cthickening r E) r) (𝓝[>] 0) (𝓝 (atspInfimum E)) := by
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  refine tendsto_nhdsGT_atspInfimum_of_antitoneOn
    (fun _ hr₁ _ _ hle ↦ mdpInfimum_cthickening_antitone hE_bdd hr₁ hle)
    (mdpInfimum_nonneg _ 1) (mdpInfimum_cthickening_le_atspInfimum hE) ?_
  intro r₀ hr₀_pos hr₀_lim
  choose Γ_raw hΓ_raw using fun i ↦ exists_isMaxDistMinimizer_cthickening hE_bdd (hr₀_pos i)
  obtain ⟨R, φ, Γ₀, -, hφ_mono, hΓp_min, hΓ₀_atsp, htend_hd⟩ :=
    exists_projected_subseq_cthickening hE hr₀_pos hr₀_lim hΓ_raw
  exact ⟨φ, fun j ↦ MeasureTheory.closedBallProj 0 R '' Γ_raw (φ j), Γ₀, hφ_mono,
    fun j ↦ ⟨(hΓp_min (φ j)).isRectifiableCurve, (hΓp_min (φ j)).toReal_hausdorffMeasure_eq⟩,
    hΓ₀_atsp, htend_hd⟩

/-- Monotone small-radius convergence of un-thickened MDP infima: whenever `E ⊆ ℝⁿ` is contained in
a rectifiable curve, `mdpInfimum E r` converges to `atspInfimum E` as `r → 0⁺`. -/
theorem tendsto_mdpInfimum_nhdsGT {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    Tendsto (fun r ↦ mdpInfimum E r) (𝓝[>] 0) (𝓝 (atspInfimum E)) := by
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  refine tendsto_nhdsGT_atspInfimum_of_antitoneOn
    (fun _ hr₁ _ _ hle ↦ mdpInfimum_antitone_radius hr₁ hle hE_bdd)
    (mdpInfimum_nonneg E 1) (mdpInfimum_le_atspInfimum hE) ?_
  intro r₀ hr₀_pos hr₀_lim
  choose Γ_raw hΓ_raw using fun i ↦ exists_isMaxDistMinimizer hE_bdd (hr₀_pos i)
  obtain ⟨R, φ, Γ₀, -, hφ_mono, hΓp_min, hΓ₀_atsp, htend_hd⟩ :=
    exists_projected_subseq hE hr₀_pos hr₀_lim hΓ_raw
  exact ⟨φ, fun j ↦ MeasureTheory.closedBallProj 0 R '' Γ_raw (φ j), Γ₀, hφ_mono,
    fun j ↦ ⟨(hΓp_min (φ j)).isRectifiableCurve, (hΓp_min (φ j)).toReal_hausdorffMeasure_eq⟩,
    hΓ₀_atsp, htend_hd⟩

/-- Full-sequence measure convergence for neighborhood MDP minimizers: for any `E ⊆ ℝⁿ` contained
in a rectifiable curve, any sequence `r i → 0` with `0 < r i`, and any choice of `r i`-minimizers
`Γ i` of `Metric.cthickening (r i) E`, `(μH[1] (Γ i)).toReal → atspInfimum E`. -/
theorem tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer_cthickening {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ i, IsMaxDistMinimizer (Metric.cthickening (r i) E) (r i) (Γ i)) :
    Tendsto (fun i ↦ (μH[1] (Γ i)).toReal) atTop (𝓝 (atspInfimum E)) := by
  have hr_gt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr_pos⟩
  have heq : (fun i ↦ (μH[1] (Γ i)).toReal) =
      fun i ↦ mdpInfimum (Metric.cthickening (r i) E) (r i) :=
    funext fun i ↦ (hΓ i).toReal_hausdorffMeasure_eq
  rw [heq]
  exact (tendsto_mdpInfimum_cthickening_nhdsGT hE).comp hr_gt

/-- Full-sequence measure convergence for un-thickened MDP minimizers: for any `E ⊆ ℝⁿ` contained
in a rectifiable curve, any sequence `r i → 0` with `0 < r i`, and any choice of `r i`-minimizers
`Γ i` of `E`, `(μH[1] (Γ i)).toReal → atspInfimum E`. -/
theorem tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ i, IsMaxDistMinimizer E (r i) (Γ i)) :
    Tendsto (fun i ↦ (μH[1] (Γ i)).toReal) atTop (𝓝 (atspInfimum E)) := by
  have hr_gt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr_pos⟩
  have heq : (fun i ↦ (μH[1] (Γ i)).toReal) = fun i ↦ mdpInfimum E (r i) :=
    funext fun i ↦ (hΓ i).toReal_hausdorffMeasure_eq
  rw [heq]
  exact (tendsto_mdpInfimum_nhdsGT hE).comp hr_gt

/-! ### Subsequential and sequential Hausdorff convergence to ATSP minimizers -/

/-- For any nonempty `E ⊆ ℝⁿ` contained in a rectifiable curve, any sequence `r i → 0` with
`0 < r i`, and any given sequence `Γ i` of `r i`-maximum distance minimizers of
`Metric.cthickening (r i) E` (without ball-projection modification), there exist a strictly
increasing `φ : ℕ → ℕ` and an ATSP minimizer `Γ₀` of `E` such that `Γ ∘ φ` converges to `Γ₀` in
Hausdorff distance and `1`-dimensional Hausdorff measure. -/
theorem exists_subseq_tendsto_atsp_of_isMaxDistMinimizer_cthickening {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    (hE_ne : E.Nonempty) {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hr_lim : Tendsto r atTop (𝓝 0)) {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ i, IsMaxDistMinimizer (Metric.cthickening (r i) E) (r i) (Γ i)) :
    ∃ (φ : ℕ → ℕ) (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsAtspMinimizer E Γ₀ ∧
        Tendsto (fun j ↦ hausdorffDist (Γ (φ j)) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ (φ j))).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) := by
  rcases hE_ne with ⟨e₀, he₀⟩
  obtain ⟨M, -, hM⟩ := exists_radius_upper_bound hr_lim
  set R : ℝ := M + atspInfimum E
  have hsub : ∀ i, Γ i ⊆ Metric.closedBall e₀ R := by
    intro i
    refine (subset_closedBall_of_isMaxDistMinimizer_cthickening he₀ (hr_pos i).le (hΓ i)).trans
      (closedBall_subset_closedBall ?_)
    rw [(hΓ i).toReal_hausdorffMeasure_eq]
    exact add_le_add (hM i) (mdpInfimum_cthickening_le_atspInfimum hE (r i))
  let KC : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⟨⟨Γ i, (hΓ i).isRectifiableCurve.isCompact⟩, (hΓ i).isRectifiableCurve.nonempty⟩
  obtain ⟨K₀, φ, -, -, hφ_mono, htend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist
      (isCompact_closedBall e₀ R) (K := KC) hsub
      (Eventually.of_forall fun i ↦ (hΓ i).isRectifiableCurve.isConnected)
  have hK₀_atsp : IsAtspMinimizer E (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    isAtspMinimizer_of_tendsto_hausdorffDist_cthickening hE
      (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hΓ (φ j)) K₀.nonempty K₀.isCompact htend
  have htend_meas :
      Tendsto (fun j ↦ (μH[1] (Γ (φ j))).toReal) atTop
        (𝓝 (μH[1] (K₀ : Set (EuclideanSpace ℝ (Fin n)))).toReal) := by
    rw [hK₀_atsp.toReal_hausdorffMeasure_eq]
    exact (tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer_cthickening hE hr_pos hr_lim
      hΓ).comp hφ_mono.tendsto_atTop
  exact ⟨φ, K₀, hφ_mono, hK₀_atsp, htend, htend_meas⟩

/-- Blaschke-subsequence convergence of `B(E, r_i)`-minimizers to an ATSP minimizer: if `E ⊆ ℝⁿ`
can be covered by a rectifiable curve and `r i → 0` with `0 < r i`, there exist a strictly
increasing `φ : ℕ → ℕ`, a sequence `Γ` of `r (φ j)`-maximum distance minimizers of
`Metric.cthickening (r (φ j)) E`, and a rectifiable curve `Γ₀ ⊇ E` such that
`Metric.hausdorffDist (Γ j) Γ₀ → 0` and
`(μH[1] (Γ j)).toReal → (μH[1] Γ₀).toReal = atspInfimum E`. -/
theorem exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧
        (∀ j, IsMaxDistMinimizer (Metric.cthickening (r (φ j)) E) (r (φ j)) (Γ j)) ∧
        IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀ ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) ∧
        (μH[1] Γ₀).toReal = atspInfimum E := by
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  choose Γ_raw hΓ_raw using fun i ↦ exists_isMaxDistMinimizer_cthickening hE_bdd (hr_pos i)
  obtain ⟨R, φ, Γ₀, -, hφ_mono, hΓp_min, hΓ₀_atsp, htend_hd⟩ :=
    exists_projected_subseq_cthickening hE hr_pos hr_lim hΓ_raw
  let Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ MeasureTheory.closedBallProj 0 R '' Γ_raw (φ j)
  have hΓ_min : ∀ j, IsMaxDistMinimizer (Metric.cthickening (r (φ j)) E) (r (φ j)) (Γ j) :=
    fun j ↦ hΓp_min (φ j)
  have htend_meas : Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) := by
    rw [hΓ₀_atsp.toReal_hausdorffMeasure_eq]
    exact tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer_cthickening hE
      (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ_mono.tendsto_atTop) hΓ_min
  exact ⟨φ, Γ, Γ₀, hφ_mono, hΓ_min, hΓ₀_atsp.isRectifiableCurve, hΓ₀_atsp.subset, htend_hd,
    htend_meas, hΓ₀_atsp.toReal_hausdorffMeasure_eq⟩

/-- Sequential existence of `B(E, r_j)`-minimizers converging to an ATSP minimizer: whenever
`E ⊆ ℝⁿ` can be covered by a rectifiable curve, there exist positive radii `r j → 0`,
`r j`-maximum distance minimizers `Γ j` of `Metric.cthickening (r j) E`, and a rectifiable curve
`Γ₀ ⊇ E` such that `Metric.hausdorffDist (Γ j) Γ₀ → 0` and
`(μH[1] (Γ j)).toReal → (μH[1] Γ₀).toReal = atspInfimum E`. -/
theorem exists_seq_isMaxDistMinimizer_cthickening_tendsto_atsp {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    ∃ (r : ℕ → ℝ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j)) ∧
        IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀ ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) ∧
        (μH[1] Γ₀).toReal = atspInfimum E := by
  let r₀ : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hr₀_pos : ∀ i, 0 < r₀ i := fun i ↦ by dsimp [r₀]; positivity
  obtain ⟨φ, Γ, Γ₀, hφ, hΓ, hΓ₀_curve, hEΓ₀, hhd, hmeas, heq⟩ :=
    exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp hE hr₀_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨fun j ↦ r₀ (φ j), Γ, Γ₀, fun j ↦ hr₀_pos (φ j),
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop,
    hΓ, hΓ₀_curve, hEΓ₀, hhd, hmeas, heq⟩

/-! ### Full-sequence Hausdorff convergence under uniqueness and for rectifiable curves -/

private theorem subsingleton_of_unique_isAtspMinimizer_empty {n : ℕ}
    {Γ₀ : Set (EuclideanSpace ℝ (Fin n))}
    (huniq : ∀ Γ', IsAtspMinimizer (∅ : Set (EuclideanSpace ℝ (Fin n))) Γ' → Γ' = Γ₀) :
    ∀ x : EuclideanSpace ℝ (Fin n), x = 0 := by
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  have hatsp0 : atspInfimum (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    rw [← mdpInfimum_zero, mdpInfimum_empty]
  have hmin : ∀ x : EuclideanSpace ℝ (Fin n), IsAtspMinimizer ∅ {x} := fun x ↦
    ⟨isRectifiableCurve_singleton x, empty_subset _, by simp [hatsp0]⟩
  intro x
  have hx0 : ({x} : Set (EuclideanSpace ℝ (Fin n))) = {0} :=
    (huniq {x} (hmin x)).trans (huniq {0} (hmin 0)).symm
  exact mem_singleton_iff.mp (hx0 ▸ mem_singleton x)

private theorem tendsto_hausdorffDist_of_unique_aux {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hΓ₀ : IsAtspMinimizer E Γ₀)
    (huniq : ∀ Γ', IsAtspMinimizer E Γ' → Γ' = Γ₀)
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hΓ_ne : ∀ j, (Γ j).Nonempty)
    (hsubseq : E.Nonempty → ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ (φ : ℕ → ℕ) (Γ₁ : Set (EuclideanSpace ℝ (Fin n))),
        IsAtspMinimizer E Γ₁ ∧ Tendsto (fun k ↦ hausdorffDist (Γ (ns (φ k))) Γ₁) atTop (𝓝 0)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · have hzero := subsingleton_of_unique_isAtspMinimizer_empty huniq
    have hset_eq : ∀ S : Set (EuclideanSpace ℝ (Fin n)), S.Nonempty → S = {0} := by
      intro S ⟨x, hx⟩
      ext y
      exact ⟨fun _ ↦ mem_singleton_iff.mpr (hzero y),
        fun hy ↦ (mem_singleton_iff.mp hy).symm ▸ (hzero x ▸ hx)⟩
    have hΓ_eq : ∀ j, Γ j = Γ₀ := fun j ↦
      (hset_eq (Γ j) (hΓ_ne j)).trans (hset_eq Γ₀ hΓ₀.isRectifiableCurve.nonempty).symm
    simp [hΓ_eq]
  · refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ, Γ₁, hΓ₁, htend⟩ := hsubseq hE_ne ns hns
    exact ⟨φ, huniq Γ₁ hΓ₁ ▸ htend⟩

/-- Full-sequence Hausdorff convergence without passing to a subsequence when `E` admits a unique
ATSP minimizer `Γ₀`: for any sequence `r j → 0` with `0 < r j` and any `r j`-minimizers `Γ j` of
`Metric.cthickening (r j) E`, `Metric.hausdorffDist (Γ j) Γ₀ → 0`. -/
theorem tendsto_hausdorffDist_of_unique_isAtspMinimizer_cthickening {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hΓ₀ : IsAtspMinimizer E Γ₀)
    (huniq : ∀ Γ', IsAtspMinimizer E Γ' → Γ' = Γ₀)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) :=
  tendsto_hausdorffDist_of_unique_aux hΓ₀ huniq
    (fun j ↦ (hΓ j).isRectifiableCurve.nonempty) fun hE_ne ns hns ↦ by
      obtain ⟨φ, Γ₁, -, hΓ₁, htend, -⟩ :=
        exists_subseq_tendsto_atsp_of_isMaxDistMinimizer_cthickening
          ⟨Γ₀, hΓ₀.isRectifiableCurve, hΓ₀.subset⟩ hE_ne
          (fun k ↦ hr_pos (ns k)) (hr_lim.comp hns) (fun k ↦ hΓ (ns k))
      exact ⟨φ, Γ₁, hΓ₁, htend⟩

/-- Full-sequence existence and Hausdorff convergence of `B(E, r_j)`-minimizers when `E` admits a
unique ATSP minimizer `Γ₀`. -/
theorem exists_isMaxDistMinimizer_cthickening_tendsto_atsp_of_unique {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hΓ₀ : IsAtspMinimizer E Γ₀)
    (huniq : ∀ Γ', IsAtspMinimizer E Γ' → Γ' = Γ₀)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) := by
  have hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ := ⟨Γ₀, hΓ₀.isRectifiableCurve, hΓ₀.subset⟩
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  choose Γ hΓ using fun j ↦ exists_isMaxDistMinimizer_cthickening hE_bdd (hr_pos j)
  refine ⟨Γ, hΓ, tendsto_hausdorffDist_of_unique_isAtspMinimizer_cthickening hΓ₀ huniq hr_pos
    hr_lim hΓ, ?_⟩
  rw [hΓ₀.toReal_hausdorffMeasure_eq]
  exact tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer_cthickening hE hr_pos hr_lim hΓ

/-- Any nonempty compact connected set `E ⊆ ℝⁿ` contained in a rectifiable curve is itself a
rectifiable curve. -/
theorem isRectifiableCurve_of_subset {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE_ne : E.Nonempty) (hE_comp : IsCompact E) (hE_conn : IsConnected E)
    (hcov : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    IsRectifiableCurve E := by
  rcases hcov with ⟨Γ, hΓ, hsub⟩
  exact isRectifiableCurve_iff.mpr
    ⟨hE_ne, hE_comp, hE_conn, (measure_mono hsub).trans_lt hΓ.hausdorffMeasure_lt_top⟩

/-- For any rectifiable curve `E ⊆ ℝⁿ`, `atspInfimum E = (μH[1] E).toReal`. -/
theorem atspInfimum_eq_of_isRectifiableCurve {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsRectifiableCurve E) :
    atspInfimum E = (μH[1] E).toReal := by
  refine le_antisymm (atspInfimum_le_of_subset hE Subset.rfl) ?_
  rw [le_atspInfimum_iff ⟨E, hE, Subset.rfl⟩]
  intro Γ hΓ hsub
  exact (ENNReal.toReal_le_toReal hE.hausdorffMeasure_ne_top hΓ.hausdorffMeasure_ne_top).mpr
    (measure_mono hsub)

/-- Every rectifiable curve `E ⊆ ℝⁿ` is an ATSP minimizer of itself. -/
theorem isAtspMinimizer_self_of_isRectifiableCurve {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsRectifiableCurve E) :
    IsAtspMinimizer E E :=
  ⟨hE, Subset.rfl, (atspInfimum_eq_of_isRectifiableCurve hE).symm⟩

/-- Every rectifiable curve `E ⊆ ℝⁿ` is its own unique ATSP minimizer: if `IsRectifiableCurve E`
and `IsAtspMinimizer E Γ₀`, then `Γ₀ = E`. -/
theorem eq_of_isAtspMinimizer_of_isRectifiableCurve {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hE : IsRectifiableCurve E)
    (hΓ₀ : IsAtspMinimizer E Γ₀) :
    Γ₀ = E := by
  refine Subset.antisymm ?_ hΓ₀.subset
  intro p hpΓ₀
  by_contra hpE
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ infDist x E
  have hlip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    have h1 : infDist x E ≤ infDist y E + dist x y := infDist_le_infDist_add_dist
    have h2 : infDist y E ≤ infDist x E + dist y x := infDist_le_infDist_add_dist
    exact ⟨by linarith, by linarith [dist_comm x y]⟩
  rcases hE.nonempty with ⟨e₀, he₀⟩
  obtain ⟨q, hqE, hpq⟩ := hE.isCompact.exists_infDist_eq_dist hE.nonempty p
  have hpq_ne : p ≠ q := fun h ↦ hpE (h ▸ hqE)
  have hd_pos : 0 < f p := by
    dsimp [f]
    rw [hpq]
    exact dist_pos.mpr hpq_ne
  have hfe₀ : f e₀ = 0 := infDist_zero_of_mem he₀
  have hIoc_sub : Ioc 0 (f p) ⊆ f '' (Γ₀ \ E) := by
    intro t ⟨ht0, htp⟩
    have ht_mem : t ∈ f '' Γ₀ :=
      (hΓ₀.isRectifiableCurve.isPreconnected.image f hlip.continuous.continuousOn).Icc_subset
        (mem_image_of_mem f (hΓ₀.subset he₀)) (mem_image_of_mem f hpΓ₀) ⟨hfe₀ ▸ ht0.le, htp⟩
    rcases ht_mem with ⟨x, hxΓ₀, hfx⟩
    refine ⟨x, ⟨hxΓ₀, fun hxE ↦ ?_⟩, hfx⟩
    have hfx0 : f x = 0 := infDist_zero_of_mem hxE
    linarith
  have hdiff_pos : 0 < μH[1] (Γ₀ \ E) := by
    refine (ENNReal.ofReal_pos.mpr hd_pos).trans_le ?_
    calc
      ENNReal.ofReal (f p) = volume (Ioc 0 (f p)) := by simp [Real.volume_Ioc]
      _ = μH[1] (Ioc 0 (f p)) := hausdorffMeasure_real.symm ▸ rfl
      _ ≤ μH[1] (f '' (Γ₀ \ E)) := measure_mono hIoc_sub
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Γ₀ \ E) :=
        hlip.hausdorffMeasure_image_le zero_le_one (Γ₀ \ E)
      _ = μH[1] (Γ₀ \ E) := by simp
  have hmeas_diff : MeasurableSet (Γ₀ \ E) :=
    hΓ₀.isRectifiableCurve.isClosed.measurableSet.diff hE.isClosed.measurableSet
  have hunion : μH[1] Γ₀ = μH[1] E + μH[1] (Γ₀ \ E) := by
    conv_lhs => rw [← union_sdiff_cancel hΓ₀.subset]
    exact measure_union disjoint_sdiff_self_right hmeas_diff
  have hlt : μH[1] E < μH[1] Γ₀ := by
    rw [hunion]
    exact ENNReal.lt_add_right hE.hausdorffMeasure_ne_top hdiff_pos.ne'
  have hle : μH[1] Γ₀ ≤ μH[1] E :=
    (isAtspMinimizer_iff_forall_le.mp hΓ₀).2.2 E hE Subset.rfl
  exact hlt.not_ge hle

/-- Unconditional full-sequence Hausdorff convergence to `E` for `B(E, r_j)`-minimizers whenever
`E` is a rectifiable curve. -/
theorem tendsto_hausdorffDist_self_of_isRectifiableCurve_cthickening {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsRectifiableCurve E)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) :=
  tendsto_hausdorffDist_of_unique_isAtspMinimizer_cthickening
    (isAtspMinimizer_self_of_isRectifiableCurve hE)
    (fun _ h ↦ eq_of_isAtspMinimizer_of_isRectifiableCurve hE h) hr_pos hr_lim hΓ

/-- Unconditional full-sequence existence and Hausdorff convergence to `E` for
`B(E, r_j)`-minimizers whenever `E` is a rectifiable curve. -/
theorem exists_isMaxDistMinimizer_cthickening_tendsto_self_of_isRectifiableCurve {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsRectifiableCurve E)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] E).toReal) :=
  exists_isMaxDistMinimizer_cthickening_tendsto_atsp_of_unique
    (isAtspMinimizer_self_of_isRectifiableCurve hE)
    (fun _ h ↦ eq_of_isAtspMinimizer_of_isRectifiableCurve hE h) hr_pos hr_lim

/-! ### Un-thickened target counterparts (`E` in place of `B(E, r)`) -/

/-- For any nonempty `E ⊆ ℝⁿ` contained in a rectifiable curve, any sequence `r i → 0` with
`0 < r i`, and any given sequence `Γ i` of `r i`-maximum distance minimizers of `E`, there exist a
strictly increasing `φ : ℕ → ℕ` and an ATSP minimizer `Γ₀` of `E` such that `Γ ∘ φ` converges to
`Γ₀` in Hausdorff distance and `1`-dimensional Hausdorff measure. -/
theorem exists_subseq_tendsto_atsp_of_isMaxDistMinimizer {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    (hE_ne : E.Nonempty) {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hr_lim : Tendsto r atTop (𝓝 0)) {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ i, IsMaxDistMinimizer E (r i) (Γ i)) :
    ∃ (φ : ℕ → ℕ) (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsAtspMinimizer E Γ₀ ∧
        Tendsto (fun j ↦ hausdorffDist (Γ (φ j)) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ (φ j))).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) := by
  rcases hE_ne with ⟨e₀, he₀⟩
  obtain ⟨M, -, hM⟩ := exists_radius_upper_bound hr_lim
  set R : ℝ := M + atspInfimum E
  have hsub : ∀ i, Γ i ⊆ Metric.closedBall e₀ R := by
    intro i
    refine (subset_closedBall_of_isMaxDistMinimizer he₀ (hr_pos i).le (hΓ i)).trans
      (closedBall_subset_closedBall ?_)
    rw [(hΓ i).toReal_hausdorffMeasure_eq]
    exact add_le_add (hM i) (mdpInfimum_le_atspInfimum hE (r i))
  let KC : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⟨⟨Γ i, (hΓ i).isRectifiableCurve.isCompact⟩, (hΓ i).isRectifiableCurve.nonempty⟩
  obtain ⟨K₀, φ, -, -, hφ_mono, htend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist
      (isCompact_closedBall e₀ R) (K := KC) hsub
      (Eventually.of_forall fun i ↦ (hΓ i).isRectifiableCurve.isConnected)
  have hK₀_atsp : IsAtspMinimizer E (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    isAtspMinimizer_of_tendsto_hausdorffDist hE
      (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hΓ (φ j)) K₀.nonempty K₀.isCompact htend
  have htend_meas :
      Tendsto (fun j ↦ (μH[1] (Γ (φ j))).toReal) atTop
        (𝓝 (μH[1] (K₀ : Set (EuclideanSpace ℝ (Fin n)))).toReal) := by
    rw [hK₀_atsp.toReal_hausdorffMeasure_eq]
    exact (tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer hE hr_pos hr_lim hΓ).comp
      hφ_mono.tendsto_atTop
  exact ⟨φ, K₀, hφ_mono, hK₀_atsp, htend, htend_meas⟩

/-- Blaschke-subsequence convergence of un-thickened `E`-minimizers to an ATSP minimizer: if
`E ⊆ ℝⁿ` can be covered by a rectifiable curve and `r i → 0` with `0 < r i`, there exist a strictly
increasing `φ : ℕ → ℕ`, a sequence `Γ` of `r (φ j)`-maximum distance minimizers of `E`, and a
rectifiable curve `Γ₀ ⊇ E` such that `Metric.hausdorffDist (Γ j) Γ₀ → 0` and
`(μH[1] (Γ j)).toReal → (μH[1] Γ₀).toReal = atspInfimum E`. -/
theorem exists_subseq_isMaxDistMinimizer_tendsto_atsp {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧
        (∀ j, IsMaxDistMinimizer E (r (φ j)) (Γ j)) ∧
        IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀ ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) ∧
        (μH[1] Γ₀).toReal = atspInfimum E := by
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  choose Γ_raw hΓ_raw using fun i ↦ exists_isMaxDistMinimizer hE_bdd (hr_pos i)
  obtain ⟨R, φ, Γ₀, -, hφ_mono, hΓp_min, hΓ₀_atsp, htend_hd⟩ :=
    exists_projected_subseq hE hr_pos hr_lim hΓ_raw
  let Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ MeasureTheory.closedBallProj 0 R '' Γ_raw (φ j)
  have hΓ_min : ∀ j, IsMaxDistMinimizer E (r (φ j)) (Γ j) := fun j ↦ hΓp_min (φ j)
  have htend_meas : Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) := by
    rw [hΓ₀_atsp.toReal_hausdorffMeasure_eq]
    exact tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer hE
      (fun j ↦ hr_pos (φ j)) (hr_lim.comp hφ_mono.tendsto_atTop) hΓ_min
  exact ⟨φ, Γ, Γ₀, hφ_mono, hΓ_min, hΓ₀_atsp.isRectifiableCurve, hΓ₀_atsp.subset, htend_hd,
    htend_meas, hΓ₀_atsp.toReal_hausdorffMeasure_eq⟩

/-- Sequential existence of un-thickened `E`-minimizers converging to an ATSP minimizer. -/
theorem exists_seq_isMaxDistMinimizer_tendsto_atsp {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    ∃ (r : ℕ → ℝ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (Γ₀ : Set (EuclideanSpace ℝ (Fin n))),
      (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ j, IsMaxDistMinimizer E (r j) (Γ j)) ∧
        IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀ ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) ∧
        (μH[1] Γ₀).toReal = atspInfimum E := by
  let r₀ : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hr₀_pos : ∀ i, 0 < r₀ i := fun i ↦ by dsimp [r₀]; positivity
  obtain ⟨φ, Γ, Γ₀, hφ, hΓ, hΓ₀_curve, hEΓ₀, hhd, hmeas, heq⟩ :=
    exists_subseq_isMaxDistMinimizer_tendsto_atsp hE hr₀_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨fun j ↦ r₀ (φ j), Γ, Γ₀, fun j ↦ hr₀_pos (φ j),
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop,
    hΓ, hΓ₀_curve, hEΓ₀, hhd, hmeas, heq⟩

/-- Full-sequence Hausdorff convergence for un-thickened `E`-minimizers whenever `E` admits a
unique ATSP minimizer `Γ₀`. -/
theorem tendsto_hausdorffDist_of_unique_isAtspMinimizer {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hΓ₀ : IsAtspMinimizer E Γ₀)
    (huniq : ∀ Γ', IsAtspMinimizer E Γ' → Γ' = Γ₀)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ j, IsMaxDistMinimizer E (r j) (Γ j)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) :=
  tendsto_hausdorffDist_of_unique_aux hΓ₀ huniq
    (fun j ↦ (hΓ j).isRectifiableCurve.nonempty) fun hE_ne ns hns ↦ by
      obtain ⟨φ, Γ₁, -, hΓ₁, htend, -⟩ :=
        exists_subseq_tendsto_atsp_of_isMaxDistMinimizer
          ⟨Γ₀, hΓ₀.isRectifiableCurve, hΓ₀.subset⟩ hE_ne
          (fun k ↦ hr_pos (ns k)) (hr_lim.comp hns) (fun k ↦ hΓ (ns k))
      exact ⟨φ, Γ₁, hΓ₁, htend⟩

/-- Full-sequence existence and Hausdorff convergence of un-thickened `E`-minimizers when `E`
admits a unique ATSP minimizer `Γ₀`. -/
theorem exists_isMaxDistMinimizer_tendsto_atsp_of_unique {n : ℕ}
    {E Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hΓ₀ : IsAtspMinimizer E Γ₀)
    (huniq : ∀ Γ', IsAtspMinimizer E Γ' → Γ' = Γ₀)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsMaxDistMinimizer E (r j) (Γ j)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) Γ₀) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] Γ₀).toReal) := by
  have hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ := ⟨Γ₀, hΓ₀.isRectifiableCurve, hΓ₀.subset⟩
  have hE_bdd := isBounded_of_subset_isRectifiableCurve hE
  choose Γ hΓ using fun j ↦ exists_isMaxDistMinimizer hE_bdd (hr_pos j)
  refine ⟨Γ, hΓ, tendsto_hausdorffDist_of_unique_isAtspMinimizer hΓ₀ huniq hr_pos hr_lim hΓ, ?_⟩
  rw [hΓ₀.toReal_hausdorffMeasure_eq]
  exact tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer hE hr_pos hr_lim hΓ

/-- Unconditional full-sequence Hausdorff convergence to `E` for un-thickened `E`-minimizers
whenever `E` is a rectifiable curve. -/
theorem tendsto_hausdorffDist_self_of_isRectifiableCurve {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsRectifiableCurve E)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : ∀ j, IsMaxDistMinimizer E (r j) (Γ j)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) :=
  tendsto_hausdorffDist_of_unique_isAtspMinimizer
    (isAtspMinimizer_self_of_isRectifiableCurve hE)
    (fun _ h ↦ eq_of_isAtspMinimizer_of_isRectifiableCurve hE h) hr_pos hr_lim hΓ

/-- Unconditional full-sequence existence and Hausdorff convergence to `E` for un-thickened
`E`-minimizers whenever `E` is a rectifiable curve. -/
theorem exists_isMaxDistMinimizer_tendsto_self_of_isRectifiableCurve {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsRectifiableCurve E)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsMaxDistMinimizer E (r j) (Γ j)) ∧
        Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 (μH[1] E).toReal) :=
  exists_isMaxDistMinimizer_tendsto_atsp_of_unique
    (isAtspMinimizer_self_of_isRectifiableCurve hE)
    (fun _ h ↦ eq_of_isAtspMinimizer_of_isRectifiableCurve hE h) hr_pos hr_lim

/-! ### Two-point sets `{a, b}` and non-degenerate planar disconnected example -/

private theorem mem_segment_of_dist_add_dist_eq {n : ℕ}
    {a b x : EuclideanSpace ℝ (Fin n)} (hab : a ≠ b)
    (hdist : dist a x + dist x b = dist a b) :
    x ∈ segment ℝ a b := by
  let u : EuclideanSpace ℝ (Fin n) := x - a
  let v : EuclideanSpace ℝ (Fin n) := b - x
  have huv : u + v = b - a := sub_add_sub_cancel' x a b
  have hnorm_pos : 0 < ‖u + v‖ := by
    rw [huv, ← dist_eq_norm]
    exact dist_pos.mpr hab.symm
  have hnorm_sum : ‖u‖ + ‖v‖ = ‖u + v‖ := by
    dsimp only [u, v]
    rw [huv, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm x a, dist_comm b x,
      dist_comm b a]
    exact hdist
  have hinner_uv : ⟪u, v⟫ = ‖u‖ * ‖v‖ := by
    have hsq1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real u v
    have hsq2 : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [hnorm_sum]
    linarith
  let s : ℝ := ‖u‖ / ‖u + v‖
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg u) hnorm_pos.le
  have hs1 : s ≤ 1 := (div_le_one hnorm_pos).mpr (by linarith [norm_nonneg v])
  have hmul : s * ‖u + v‖ = ‖u‖ := div_mul_cancel₀ ‖u‖ hnorm_pos.ne'
  have hdiff_sq : ‖s • (u + v) - u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs0, hmul, real_inner_smul_left,
      inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm u v, hinner_uv]
    have hcalc : s * (‖u‖ ^ 2 + ‖u‖ * ‖v‖) = s * ‖u + v‖ * ‖u‖ := by
      rw [← hnorm_sum]
      ring
    rw [hcalc, hmul]
    ring
  have hdiff_zero : s • (u + v) - u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  rw [segment_eq_image]
  refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
  dsimp only
  have hx_eq : x = a + s • (b - a) := by
    have h1 : s • (b - a) = x - a := by simpa only [u, v, huv] using sub_eq_zero.mp hdiff_zero
    rw [h1, add_sub_cancel]
  rw [hx_eq, sub_smul, one_smul, smul_sub]
  abel

/-- Any two distinct points `a ≠ b` in `ℝⁿ` form a disconnected two-point set `{a, b}`. -/
theorem not_isConnected_pair_of_ne {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} (hab : a ≠ b) :
    ¬ IsConnected ({a, b} : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hconn
  have hd : 0 < dist a b := dist_pos.mpr hab
  have hcont : Continuous (dist a) := continuous_const.dist continuous_id
  have hmem : dist a b / 2 ∈ (dist a) '' ({a, b} : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (hconn.isPreconnected.image (dist a) hcont.continuousOn).Icc_subset
      ⟨a, mem_insert a {b}, dist_self a⟩
      ⟨b, mem_insert_of_mem a (mem_singleton b), rfl⟩ ?_
    exact ⟨by positivity, by linarith⟩
  rcases hmem with ⟨z, hz, hzd⟩
  rcases mem_insert_iff.mp hz with rfl | hzb
  · rw [dist_self] at hzd
    linarith
  · rw [mem_singleton_iff.mp hzb] at hzd
    linarith

/-- For any `a, b ∈ ℝⁿ`, the closed segment `segment ℝ a b` is an ATSP minimizer of `{a, b}`. -/
theorem isAtspMinimizer_segment_pair {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsAtspMinimizer ({a, b} : Set (EuclideanSpace ℝ (Fin n))) (segment ℝ a b) := by
  rw [isAtspMinimizer_iff_forall_le]
  refine ⟨isRectifiableCurve_segment a b,
    pair_subset_iff.mpr ⟨left_mem_segment ℝ a b, right_mem_segment ℝ a b⟩,
    fun Γ' hΓ' hsub ↦ ?_⟩
  rw [hausdorffMeasure_segment]
  exact hΓ'.edist_le_hausdorffMeasure (hsub (mem_insert a {b}))
    (hsub (mem_insert_of_mem a (mem_singleton b)))

/-- For any `a, b ∈ ℝⁿ`, `atspInfimum {a, b} = dist a b`. -/
theorem atspInfimum_pair {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    atspInfimum ({a, b} : Set (EuclideanSpace ℝ (Fin n))) = dist a b := by
  rw [← (isAtspMinimizer_segment_pair a b).toReal_hausdorffMeasure_eq, hausdorffMeasure_segment,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- For any `a, b ∈ ℝⁿ`, `segment ℝ a b` is the unique ATSP minimizer of `{a, b}`. -/
theorem eq_segment_of_isAtspMinimizer_pair {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    {Γ₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ₀ : IsAtspMinimizer ({a, b} : Set (EuclideanSpace ℝ (Fin n))) Γ₀) :
    Γ₀ = segment ℝ a b := by
  rcases eq_or_ne a b with rfl | hab
  · have hpair : ({a, a} : Set (EuclideanSpace ℝ (Fin n))) = {a} := pair_eq_singleton a
    rw [hpair] at hΓ₀
    rw [segment_same]
    exact eq_of_isAtspMinimizer_of_isRectifiableCurve (isRectifiableCurve_singleton a) hΓ₀
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  have ha : a ∈ Γ₀ := hΓ₀.subset (mem_insert a {b})
  have hb : b ∈ Γ₀ := hΓ₀.subset (mem_insert_of_mem a (mem_singleton b))
  have hpath : IsPathConnected Γ₀ :=
    MeasureTheory.isPathConnected_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
      hΓ₀.isRectifiableCurve.isCompact hΓ₀.isRectifiableCurve.isConnected
      hΓ₀.isRectifiableCurve.hausdorffMeasure_ne_top
  obtain ⟨α, hinj, hrange_sub⟩ := hpath.exists_injective_path ha hb hab
  have hrange_curve : IsRectifiableCurve (range α) :=
    isRectifiableCurve_iff.mpr ⟨⟨a, ⟨0, α.source⟩⟩, isCompact_range α.continuous,
      isConnected_range α.continuous,
      (measure_mono hrange_sub).trans_lt hΓ₀.isRectifiableCurve.hausdorffMeasure_lt_top⟩
  have hΓ₀_meas : (μH[1] Γ₀).toReal = dist a b :=
    hΓ₀.toReal_hausdorffMeasure_eq.trans (atspInfimum_pair a b)
  have hrange_meas : (μH[1] (range α)).toReal = dist a b := by
    refine le_antisymm ?_
      (hrange_curve.dist_le_toReal_hausdorffMeasure ⟨0, α.source⟩ ⟨1, α.target⟩)
    calc
      (μH[1] (range α)).toReal ≤ (μH[1] Γ₀).toReal :=
        (ENNReal.toReal_le_toReal hrange_curve.hausdorffMeasure_ne_top
          hΓ₀.isRectifiableCurve.hausdorffMeasure_ne_top).mpr (measure_mono hrange_sub)
      _ = dist a b := hΓ₀_meas
  have hΓ₀_eq_range : Γ₀ = range α := by
    refine eq_of_isAtspMinimizer_of_isRectifiableCurve hrange_curve
      ⟨hΓ₀.isRectifiableCurve, hrange_sub, ?_⟩
    rw [atspInfimum_eq_of_isRectifiableCurve hrange_curve, hΓ₀_meas, hrange_meas]
  have hinj_ext : InjOn α.extend (Icc (0 : ℝ) 1) := by
    intro s hs s' hs' h
    rw [α.extend_apply hs, α.extend_apply hs'] at h
    exact congrArg Subtype.val (hinj h)
  have hext_range : α.extend '' Icc (0 : ℝ) 1 = range α := by
    ext z
    simp only [mem_image, mem_Icc, mem_range]
    exact ⟨fun ⟨s, hs, hsz⟩ ↦ ⟨⟨s, hs⟩, (α.extend_apply hs).symm.trans hsz⟩,
      fun ⟨s, hsz⟩ ↦ ⟨s.1, s.2, (α.extend_apply s.2).trans hsz⟩⟩
  have hΓ₀_sub_seg : Γ₀ ⊆ segment ℝ a b := by
    rw [hΓ₀_eq_range]
    rintro _ ⟨t, rfl⟩
    let A₁ : Set (EuclideanSpace ℝ (Fin n)) := α.extend '' Icc 0 t.1
    let A₂ : Set (EuclideanSpace ℝ (Fin n)) := α.extend '' Icc t.1 1
    have hA₁_conn : IsConnected A₁ :=
      (isConnected_Icc t.2.1).image α.extend α.continuous_extend.continuousOn
    have hA₂_conn : IsConnected A₂ :=
      (isConnected_Icc t.2.2).image α.extend α.continuous_extend.continuousOn
    have hA₂_comp : IsCompact A₂ := isCompact_Icc.image α.continuous_extend
    have hunion : A₁ ∪ A₂ = range α := by
      rw [← image_union, Icc_union_Icc_eq_Icc t.2.1 t.2.2, hext_range]
    have hinter : A₁ ∩ A₂ = {α t} := by
      have hsub1 : Icc (0 : ℝ) t.1 ⊆ Icc 0 1 := Icc_subset_Icc_right t.2.2
      have hsub2 : Icc t.1 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left t.2.1
      have hi : Icc (0 : ℝ) t.1 ∩ Icc t.1 1 = {t.1} := by
        ext r
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
        exact ⟨fun h ↦ le_antisymm h.1.2 h.2.1,
          fun h ↦ by subst h; exact ⟨⟨t.2.1, le_rfl⟩, ⟨le_rfl, t.2.2⟩⟩⟩
      rw [← hinj_ext.image_inter hsub1 hsub2, hi, image_singleton, α.extend_apply t.2]
    have hmeas_sum : μH[1] (range α) = μH[1] A₁ + μH[1] A₂ := by
      have h := measure_union_add_inter A₁ hA₂_comp.isClosed.measurableSet (μ := μH[1])
      rw [hunion, hinter, measure_singleton, add_zero] at h
      exact h
    have ha_mem : a ∈ A₁ := by
      refine ⟨0, ⟨le_rfl, t.2.1⟩, ?_⟩
      rw [α.extend_apply (left_mem_Icc.mpr zero_le_one)]
      exact α.source
    have ht_mem₁ : α t ∈ A₁ := ⟨t.1, ⟨t.2.1, le_rfl⟩, α.extend_apply t.2⟩
    have ht_mem₂ : α t ∈ A₂ := ⟨t.1, ⟨le_rfl, t.2.2⟩, α.extend_apply t.2⟩
    have hb_mem : b ∈ A₂ := by
      refine ⟨1, ⟨t.2.2, le_rfl⟩, ?_⟩
      rw [α.extend_apply (right_mem_Icc.mpr zero_le_one)]
      exact α.target
    have hed_le : edist a (α t) + edist (α t) b ≤ edist a b := by
      calc
        edist a (α t) + edist (α t) b
          ≤ μH[1] A₁ + μH[1] A₂ :=
          add_le_add (hA₁_conn.edist_le_hausdorffMeasure ha_mem ht_mem₁)
            (hA₂_conn.edist_le_hausdorffMeasure ht_mem₂ hb_mem)
        _ = μH[1] (range α) := hmeas_sum.symm
        _ = ENNReal.ofReal (μH[1] (range α)).toReal :=
          (ENNReal.ofReal_toReal hrange_curve.hausdorffMeasure_ne_top).symm
        _ = edist a b := by rw [hrange_meas, edist_dist]
    have hdist_le : dist a (α t) + dist (α t) b ≤ dist a b := by
      rw [edist_dist, edist_dist, edist_dist,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hed_le
      exact hed_le
    exact mem_segment_of_dist_add_dist_eq hab
      (le_antisymm hdist_le (dist_triangle a (α t) b))
  refine (eq_of_isAtspMinimizer_of_isRectifiableCurve hΓ₀.isRectifiableCurve
    ⟨isRectifiableCurve_segment a b, hΓ₀_sub_seg, ?_⟩).symm
  rw [atspInfimum_eq_of_isRectifiableCurve hΓ₀.isRectifiableCurve, hΓ₀_meas,
    hausdorffMeasure_segment, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Concrete intended-domain verification on any two distinct points `a ≠ b` in `ℝ²` (in
particular `0` and `EuclideanSpace.single 0 1` at unit distance): `{a, b}` is disconnected,
`segment ℝ a b` is its unique ATSP minimizer with `atspInfimum {a, b} = dist a b`, and for every
positive sequence `r j → 0` and every sequence `Γ j` of `r j`-minimizers of either
`Metric.cthickening (r j) {a, b}` or `{a, b}`, the full sequence `Γ j` converges in Hausdorff
distance to `segment ℝ a b` with `(μH[1] (Γ j)).toReal → dist a b`. -/
theorem tendsto_hausdorffDist_segment_of_isMaxDistMinimizer_pair_planar :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ¬ IsConnected ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      atspInfimum ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      IsAtspMinimizer ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) (segment ℝ 0 e₁) ∧
      (∀ Γ₀, IsAtspMinimizer ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) Γ₀ →
        Γ₀ = segment ℝ 0 e₁) ∧
      (∀ (r : ℕ → ℝ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
        (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
        (∀ j, IsMaxDistMinimizer
          (Metric.cthickening (r j) ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2)))) (r j) (Γ j)) →
        Tendsto (fun j ↦ hausdorffDist (Γ j) (segment ℝ 0 e₁)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 1)) ∧
      (∀ (r : ℕ → ℝ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
        (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
        (∀ j, IsMaxDistMinimizer ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) (r j) (Γ j)) →
        Tendsto (fun j ↦ hausdorffDist (Γ j) (segment ℝ 0 e₁)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ (μH[1] (Γ j)).toReal) atTop (𝓝 1)) := by
  dsimp only
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) e₁ = 1 := by
    rw [dist_zero_left]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 (0 : Fin 2)
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ :=
    dist_pos.mp (by rw [hdist]; exact zero_lt_one)
  have hatsp : atspInfimum ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) = 1 :=
    (atspInfimum_pair 0 e₁).trans hdist
  have hS : IsAtspMinimizer ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) (segment ℝ 0 e₁) :=
    isAtspMinimizer_segment_pair 0 e₁
  have huniq : ∀ Γ₀, IsAtspMinimizer ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) Γ₀ →
      Γ₀ = segment ℝ 0 e₁ :=
    fun _ h ↦ eq_segment_of_isAtspMinimizer_pair h
  have hcov : ∃ Γ, IsRectifiableCurve Γ ∧ ({0, e₁} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Γ :=
    ⟨segment ℝ 0 e₁, hS.isRectifiableCurve, hS.subset⟩
  refine ⟨not_isConnected_pair_of_ne hne, hatsp, hS, huniq, ?_, ?_⟩
  · intro r Γ hr_pos hr_lim hΓ
    refine ⟨tendsto_hausdorffDist_of_unique_isAtspMinimizer_cthickening hS huniq hr_pos hr_lim hΓ,
      ?_⟩
    simpa only [hatsp] using
      tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer_cthickening hcov hr_pos hr_lim hΓ
  · intro r Γ hr_pos hr_lim hΓ
    refine ⟨tendsto_hausdorffDist_of_unique_isAtspMinimizer hS huniq hr_pos hr_lim hΓ, ?_⟩
    simpa only [hatsp] using
      tendsto_toReal_hausdorffMeasure_of_isMaxDistMinimizer hcov hr_pos hr_lim hΓ

end Papers.arxiv_2309_08055
