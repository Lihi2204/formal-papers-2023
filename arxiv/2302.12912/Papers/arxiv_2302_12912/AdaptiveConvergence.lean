module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12912.StepsizeRuns

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence and Rate Analysis for Adaptive Step Sizes

This module formalizes **Proposition 15** and **Theorem 16** from
Subsection 4.2 of P. B. Assunção, O. P. Ferreira, and L. F. Prudente, *A generalized conditional
gradient method for multiobjective composite optimization problems* (`arXiv:2302.12912v1`):

- **Proposition 15**: along an adaptive conditional-gradient run under
  `(A2)`, `(A3)`, `(A5)`, `θ(x^k) → 0` (`tendsto_gapFun_zero_of_isAdaptiveRun`), and for every
  `N ≥ 1`, the best-iterate gap satisfies the `O(1/√N)` bound
  `min_{0 ≤ k < N} |θ(x^k)| ≤ max ((2/N)(f_{j*}(x^0) - f_{j*}^{inf}),`
  `Ω √((2L/N)(f_{j*}(x^0) - f_{j*}^{inf})))`
  (`min_abs_gapFun_le_of_isAdaptiveRun`), bundled in `adaptive_gap_convergence_and_rate`.
- **Theorem 16**: under `(A1)`–`(A3)` and `(A5)`, every cluster point (or subsequential limit) of
  an adaptive run is a Pareto critical point of `erealCompositeObjVec H G`
  (`isParetoCritical_of_mapClusterPt_isAdaptiveRun`,
  `isParetoCritical_of_tendsto_subseq_isAdaptiveRun`,
  `exists_clusterPt_isParetoCritical_of_isAdaptiveRun`).

## Main declarations

- `Papers.arxiv_2302_12912.tendsto_gapFun_zero_of_isAdaptiveRun`,
  `Papers.arxiv_2302_12912.min_abs_gapFun_le_of_isAdaptiveRun`,
  `Papers.arxiv_2302_12912.adaptive_gap_convergence_and_rate`.
- `Papers.arxiv_2302_12912.isParetoCritical_of_mapClusterPt_isAdaptiveRun`,
  `Papers.arxiv_2302_12912.isParetoCritical_of_tendsto_subseq_isAdaptiveRun`,
  `Papers.arxiv_2302_12912.exists_clusterPt_isParetoCritical_of_isAdaptiveRun`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Subsection 4.2`, lines 724–759):

- `\label{proposition4}`: `tendsto_gapFun_zero_of_isAdaptiveRun`,
  `min_abs_gapFun_le_of_isAdaptiveRun`, `adaptive_gap_convergence_and_rate`.
- `Theorem 16` (lines 754–759): `isParetoCritical_of_mapClusterPt_isAdaptiveRun`,
  `isParetoCritical_of_tendsto_subseq_isAdaptiveRun`,
  `exists_clusterPt_isParetoCritical_of_isAdaptiveRun`.

## Formalization Notes

- In `Proposition 15(ii)` (`\label{proposition4}`, line 732), the index set `{0, ..., N - 1}`
  requires `1 ≤ N` (`N ∈ ℕ*`). In the proof (line 741), strict positivity `0 < min(...)` holds
  while `θ(x^k) < 0` (before finite termination); the theorem holds unconditionally with
  `0 ≤ min(...)`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

section AdaptiveConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- **Proposition 15(i)**: along an adaptive run under `(A2)`, `(A3)`,
`(A5)`, the gap function converges to `0`. -/
theorem tendsto_gapFun_zero_of_isAdaptiveRun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) :
    Tendsto (fun k ↦ gapFun H G (x k)) atTop (𝓝 0) := by
  let Ω : ℝ := Metric.diam (vecEffDom G) + 1
  have hΩ : DiamBound G Ω := ⟨by positivity [Metric.diam_nonneg (s := vecEffDom G)], by linarith⟩
  have hL := maxLipGrad_pos hLip
  let fseq : ℕ → ℝ := fun k ↦ compositeObjVec H G (x k) 0
  have hbdd : BddBelow (range fseq) :=
    ⟨minInfObj H G, by
      rintro y ⟨k, rfl⟩
      exact minInfObj_le_of_lip hG hDom hLip 0 (hx.mem_vecEffDom k)⟩
  have hconv := tendsto_atTop_ciInf (antitone_compositeObjVec_of_isAdaptiveRun hx 0) hbdd
  have hdiff_lim : Tendsto (fun k ↦ 2 * (fseq k - fseq (k + 1))) atTop (𝓝 0) := by
    have hsub := hconv.sub (hconv.comp (tendsto_add_atTop_nat 1)); rw [sub_self] at hsub
    simpa only [mul_zero, Function.comp_apply] using hsub.const_mul (2 : ℝ)
  let c : ℝ := maxLipGrad hLip * Ω ^ 2; have hc : 0 < c := by positivity [hΩ.pos]
  let q : ℕ → ℝ := fun k ↦ min |gapFun H G (x k)| (gapFun H G (x k) ^ 2 / c)
  have hq_nn : ∀ k, 0 ≤ q k := fun k ↦ le_min (abs_nonneg _) (div_nonneg (sq_nonneg _) hc.le)
  have hq_le : ∀ k, q k ≤ 2 * (fseq k - fseq (k + 1)) := fun k ↦ by
    have hdesc := compositeObjVec_adaptive_descent hΩ hx k 0
    change fseq (k + 1) - fseq k ≤ -(1 / 2 : ℝ) * q k at hdesc; linarith
  have hq_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim hq_nn hq_le
  rw [Metric.tendsto_atTop] at hq_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hq_lim (min ε (ε ^ 2 / c)) (lt_min hε (div_pos (sq_pos_of_pos hε) hc))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hqk : q k < min ε (ε ^ 2 / c) := by
    have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn k)] at this
  rw [Real.dist_eq, sub_zero]
  rcases min_lt_iff.1 hqk with hlt1 | hlt2
  · exact hlt1.trans_le (min_le_left _ _)
  · have hlt_sq : |gapFun H G (x k)| ^ 2 / c < ε ^ 2 / c := by
      rw [sq_abs]; exact hlt2.trans_le (min_le_right _ _)
    nlinarith [(div_lt_div_iff_of_pos_right hc).1 hlt_sq, abs_nonneg (gapFun H G (x k)), hε]

/-- **Proposition 15(ii)**: nonasymptotic `O(1/√N)` iteration-complexity
bound along an adaptive run for every `N ≥ 1`. -/
theorem min_abs_gapFun_le_of_isAdaptiveRun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {Ω : ℝ} (hΩ : DiamBound G Ω)
    {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.2 (Nat.ne_of_gt hN))
        (fun k ↦ |gapFun H G (x k)|) ≤
      max ((2 / (N : ℝ)) * (maxInitObj H G (x 0) - minInfObj H G))
        (Ω * Real.sqrt (2 * maxLipGrad hLip / (N : ℝ) *
          (maxInitObj H G (x 0) - minInfObj H G))) := by
  have hN_ne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (Nat.ne_of_gt hN)
  have hL := maxLipGrad_pos hLip; have hΩpos := hΩ.pos
  let c := maxLipGrad hLip * Ω ^ 2; have hc : 0 < c := by positivity
  let Δ := maxInitObj H G (x 0) - minInfObj H G
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsum : ∑ k ∈ Finset.range N, min |gapFun H G (x k)| (gapFun H G (x k) ^ 2 / c) ≤ 2 * Δ := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
      show min |gapFun H G (x k)| (gapFun H G (x k) ^ 2 / c) ≤
        2 * (compositeObjVec H G (x k) 0 - compositeObjVec H G (x (k + 1)) 0) by
        linarith [compositeObjVec_adaptive_descent hΩ hx k 0]
    have htel : ∑ k ∈ Finset.range N,
          2 * (compositeObjVec H G (x k) 0 - compositeObjVec H G (x (k + 1)) 0) =
        2 * (compositeObjVec H G (x 0) 0 - compositeObjVec H G (x N) 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ compositeObjVec H G (x k) 0) N]
    linarith [compositeObjVec_le_maxInitObj H G (x 0) 0,
      minInfObj_le_of_lip hG hDom hLip 0 (hx.mem_vecEffDom N)]
  let M : ℝ := (Finset.range N).inf' hN_ne (fun k ↦ |gapFun H G (x k)|)
  have hM_nn : 0 ≤ M := Finset.le_inf' hN_ne _ fun k _ ↦ abs_nonneg _
  have hM_le : ∀ k ∈ Finset.range N, M ≤ |gapFun H G (x k)| := fun k hk ↦ Finset.inf'_le _ hk
  have hN_mul : (N : ℝ) * min M (M ^ 2 / c) ≤ 2 * Δ := by
    calc (N : ℝ) * min M (M ^ 2 / c) = ∑ _ ∈ Finset.range N, min M (M ^ 2 / c) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, min |gapFun H G (x k)| (gapFun H G (x k) ^ 2 / c) :=
          Finset.sum_le_sum fun k hk ↦ min_le_min (hM_le k hk) (by
            rw [← sq_abs (gapFun H G (x k))]
            exact div_le_div_of_nonneg_right
              (sq_le_sq' (by linarith [hM_nn, abs_nonneg (gapFun H G (x k))]) (hM_le k hk)) hc.le)
      _ ≤ 2 * Δ := hsum
  have hmin_bound : min M (M ^ 2 / c) ≤ (2 / (N : ℝ)) * Δ := by
    rw [show (2 / (N : ℝ)) * Δ = (2 * Δ) / (N : ℝ) by ring, le_div_iff₀ hNpos]; linarith
  rcases le_total M (M ^ 2 / c) with hle | hge
  · rw [min_eq_left hle] at hmin_bound; exact hmin_bound.trans (le_max_left _ _)
  · rw [min_eq_right hge] at hmin_bound
    have hsq : M ^ 2 ≤ Ω ^ 2 * (2 * maxLipGrad hLip / (N : ℝ) * Δ) := by
      have hmul := (div_le_iff₀ hc).1 hmin_bound
      linarith [show (2 / (N : ℝ)) * Δ * c = Ω ^ 2 * (2 * maxLipGrad hLip / (N : ℝ) * Δ) by
        dsimp only [c]; ring]
    have hsqrt := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (sq_nonneg Ω), Real.sqrt_sq hΩpos.le] at hsqrt
    exact hsqrt.trans (le_max_right _ _)

/-- **Proposition 15** (bundled `\label{proposition4}`): gap convergence to `0` and `O(1/√N)`
best-iterate complexity along any adaptive run. -/
theorem adaptive_gap_convergence_and_rate {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {Ω : ℝ} (hΩ : DiamBound G Ω)
    {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) :
    Tendsto (fun k ↦ gapFun H G (x k)) atTop (𝓝 0) ∧
      ∀ N : ℕ, ∀ hN : 1 ≤ N,
        (Finset.range N).inf' (Finset.nonempty_range_iff.2 (Nat.ne_of_gt hN))
            (fun k ↦ |gapFun H G (x k)|) ≤
          max ((2 / (N : ℝ)) * (maxInitObj H G (x 0) - minInfObj H G))
            (Ω * Real.sqrt (2 * maxLipGrad hLip / (N : ℝ) *
              (maxInitObj H G (x 0) - minInfObj H G))) :=
  ⟨tendsto_gapFun_zero_of_isAdaptiveRun hx, fun _ hN ↦ min_abs_gapFun_le_of_isAdaptiveRun hΩ hx hN⟩

/-- **Theorem 16**: every limit point (cluster point) of an adaptive run under `(A1)`–`(A3)`, `(A5)`
belongs to `vecEffDom G` and is a Pareto critical point of `erealCompositeObjVec H G`. -/
theorem isParetoCritical_of_mapClusterPt_isAdaptiveRun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    {xBar : E} (hlim : MapClusterPt xBar atTop x) :
    xBar ∈ vecEffDom G ∧ IsParetoCritical (erealCompositeObjVec H G) xBar := by
  have hxBar_mem : xBar ∈ vecEffDom G :=
    hDom.compact.isClosed.mem_of_mapClusterPt hlim (Eventually.of_forall hx.mem_vecEffDom)
  have hθ_nonneg : 0 ≤ gapFun H G xBar := by
    by_contra hlt; push Not at hlt
    let y : ℝ := gapFun H G xBar / 2
    have husc := upperSemicontinuousOn_gapFun hH hG hDom xBar hxBar_mem y
      (by dsimp only [y]; linarith)
    change {z : E | gapFun H G z < y} ∈ 𝓝[vecEffDom G] xBar at husc
    have hev_gt : ∀ᶠ k in atTop, y < gapFun H G (x k) :=
      (tendsto_gapFun_zero_of_isAdaptiveRun hx).eventually
        (Ioi_mem_nhds (by dsimp only [y]; linarith))
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at husc
    obtain ⟨U, hU_nhds, hU_sub⟩ := husc
    have hinter : (U ∩ vecEffDom G ∩ {z : E | y < gapFun H G z}) ∈ 𝓝 xBar ⊓ map x atTop :=
      Filter.inter_mem (Filter.inter_mem (Filter.mem_inf_of_left hU_nhds)
        (Filter.mem_inf_of_right (mem_map.2 (Eventually.of_forall hx.mem_vecEffDom))))
        (Filter.mem_inf_of_right (mem_map.2 hev_gt))
    obtain ⟨z, ⟨hzU, hzdom⟩, hzgt⟩ := hlim.nonempty_of_mem hinter
    change y < gapFun H G z at hzgt
    exact absurd ((hU_sub ⟨hzU, hzdom⟩).trans hzgt) (lt_irrefl _)
  have hθ_zero : gapFun H G xBar = 0 := le_antisymm (gapFun_nonpos hG hDom hxBar_mem) hθ_nonneg
  exact ⟨hxBar_mem, (gapFun_eq_zero_iff_isParetoCritical hH hG hDom hxBar_mem).1 hθ_zero⟩

/-- Subsequence formulation of **Theorem 16** for adaptive runs. -/
theorem isParetoCritical_of_tendsto_subseq_isAdaptiveRun {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G)
    (hDom : HasConvexCompactDom G) (hLip : HasLipschitzGradPart H)
    {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xBar : E} (hlim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    xBar ∈ vecEffDom G ∧ IsParetoCritical (erealCompositeObjVec H G) xBar := by
  have hle : map (x ∘ φ) atTop ≤ map x atTop := by
    rw [← Filter.map_map]; exact Filter.map_mono hφ.tendsto_atTop
  exact isParetoCritical_of_mapClusterPt_isAdaptiveRun hH hG hDom hLip hx
    (ClusterPt.mono hlim.mapClusterPt hle)

/-- Existence of a Pareto critical cluster point in `vecEffDom G` for any adaptive run. -/
theorem exists_clusterPt_isParetoCritical_of_isAdaptiveRun {H : E → Fin m → ℝ}
    {G : E → Fin m → EReal} (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G)
    (hDom : HasConvexCompactDom G) (hLip : HasLipschitzGradPart H)
    {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) :
    ∃ xBar ∈ vecEffDom G, MapClusterPt xBar atTop x ∧
      IsParetoCritical (erealCompositeObjVec H G) xBar := by
  obtain ⟨xBar, hxBar, φ, hφ, hxφ⟩ := hDom.compact.isSeqCompact hx.mem_vecEffDom
  exact ⟨xBar, hxBar, ClusterPt.mono hxφ.mapClusterPt (Filter.map_mono hφ.tendsto_atTop),
    (isParetoCritical_of_tendsto_subseq_isAdaptiveRun hH hG hDom hLip hx hφ hxφ).2⟩

end AdaptiveConvergence

end Papers.arxiv_2302_12912
