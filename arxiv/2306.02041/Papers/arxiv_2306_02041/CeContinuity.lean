module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v2),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.ContinuityAnalysis

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Measure

/-!
# Continuity and Dimension-2 Discontinuity of the Exterior Convexity Measure `ce`

This module formalizes the Hausdorff continuity and dimension-dependent discontinuity analysis of
the exterior convexity measure $m_{\mathrm{CE}}$ from Section 4.3 (line 411 and Table 1, line 421)
of Abel Douzal and Ferdinand Jacobé de Naurois, *Continuous Convexity Measures*
    (arXiv:2306.02041v2).

## Main declarations

- `Papers.arxiv_2306_02041.ConvexityMeasure.continuousOn_ce_pos_hull_volume`: continuity of `ce`
    on
  compact sets whose convex hull has positive volume in every dimension.
- `Papers.arxiv_2306_02041.ConvexityMeasure.continuous_ce_nontrivial_of_finrank_eq_one`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.continuous_ce_nontrivial_real`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.continuous_ce_nontrivial_euclidean_one`: continuity of
  `ce` on all of `NontrivialCompacts` in dimension $1$.
- `Papers.arxiv_2306_02041.ConvexityMeasure.not_continuous_ce`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.not_continuous_ce_nontrivial`: discontinuity of `ce`
      in
  dimensions $n \ge 2$ along thin rectangular frames converging to a unit segment.

## Source correspondence

References to `main_eng.tex` (`arXiv:2306.02041v2`):
- Section 4.3 (line 411 and Table 1, line 421): continuity vs. discontinuity of $m_{\mathrm{CE}}$.

## Formalization Notes

- Section 4.3 (line 411 & line 421): $m_{\mathrm{CE}}$ is discontinuous on `NontrivialCompacts` in
  dimensions $n \ge 2$ (`not_continuous_ce_nontrivial`), whereas it is continuous on sets with
  positive convex-hull volume in every dimension (`continuousOn_ce_pos_hull_volume`) and on all of
  `NontrivialCompacts` in dimension $1$ (`continuous_ce_nontrivial_real`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped TopologicalSpace.NonemptyCompacts ENNReal NNReal Pointwise Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Part 5: Continuity and Dimension-2 Discontinuity of `ce` -/

section CeContinuity

private noncomputable def ceNum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (A : NonemptyCompacts E) : ℝ :=
  sSup ((fun S : Set E ↦ volume.real S) ''
    {S : Set E | Convex ℝ S ∧ S ⊆ convexHull ℝ (A : Set E) \ (A : Set E)})

private lemma ceNum_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (A : NonemptyCompacts E) : 0 ≤ ceNum A :=
  le_csSup (ce_num_bddAbove A) ⟨∅, ⟨convex_empty, Set.empty_subset _⟩, measureReal_empty⟩

private lemma convex_nonempty_interior_of_pos_volumeReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E} (hS : Convex ℝ S)
    (hpos : 0 < volume.real S) : S.Nonempty ∧ (interior S).Nonempty := by
  have hne : S.Nonempty := by
    by_contra hempty
    have hv : volume.real S = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty]
    linarith
  have hint : (interior S).Nonempty := (hS.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
    (pos_iff_ne_zero.mpr fun h0 ↦ by
      have hv : volume.real S = 0 := by simp [Measure.real, h0]
      linarith)
  exact ⟨hne, hint⟩

private noncomputable def ceClosureBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {A : NonemptyCompacts E} {S : Set E}
    (hS_conv : Convex ℝ S) (hS_sub : S ⊆ convexHull ℝ (A : Set E) \ (A : Set E))
    (hpos : 0 < volume.real S) : ConvexBody E :=
  ⟨closure S, hS_conv.closure,
    isCompact_of_isClosed_isBounded isClosed_closure
      ((A.isCompact.convexHull.isBounded.subset (hS_sub.trans Set.sdiff_subset)).closure),
    (convex_nonempty_interior_of_pos_volumeReal hS_conv hpos).1.closure⟩

private lemma ceClosureBody_interior_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {A : NonemptyCompacts E} {S : Set E}
    (hS_conv : Convex ℝ S) (hS_sub : S ⊆ convexHull ℝ (A : Set E) \ (A : Set E))
    (hpos : 0 < volume.real S) :
    interior (ceClosureBody hS_conv hS_sub hpos : Set E) ⊆ S := by
  change interior (closure S) ⊆ S
  rw [hS_conv.interior_closure_eq_interior_of_nonempty_interior
    (convex_nonempty_interior_of_pos_volumeReal hS_conv hpos).2]
  exact interior_subset

private lemma exists_seq_strictMono_of_frequently {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ k ≥ N, P k) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  classical
  let step : ℕ → ℕ := fun prev ↦ Nat.recOn prev (h 0).choose fun _ ih ↦ (h (ih + 1)).choose
  exact ⟨step, strictMono_nat_of_lt_succ fun k ↦ (h (step k + 1)).choose_spec.1, fun k ↦ by
    cases k with
    | zero => exact (h 0).choose_spec.2
    | succ m => exact (h (step m + 1)).choose_spec.2⟩

private lemma uniform_norm_bound_of_sub_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K B : ℕ → ConvexBody E} {B₀ : ConvexBody E} (hB : Tendsto B atTop (𝓝 B₀))
    (hsub : ∀ k, (K k : Set E) ⊆ (B k : Set E)) :
    ∃ R ≥ 0, ∀ k x, x ∈ (K k : Set E) → ‖x‖ ≤ R := by
  obtain ⟨M₀, -, hM₀⟩ := B₀.isBounded.exists_pos_norm_le
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hB) 1 zero_lt_one
  have hfin_bdd : ∀ N : ℕ, ∃ M ≥ 0, ∀ k < N, ∀ x ∈ (K k : Set E), ‖x‖ ≤ M := by
    intro N; induction N with
    | zero => exact ⟨0, le_rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    | succ N ih =>
      obtain ⟨M₁, hM₁_nn, hM₁⟩ := ih
      obtain ⟨M₂, -, hM₂⟩ := (K N).isBounded.exists_pos_norm_le
      refine ⟨max M₁ M₂, le_max_of_le_left hM₁_nn, fun k hk x hx ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
      · exact (hM₁ k hkN x hx).trans (le_max_left _ _)
      · exact (hM₂ x hx).trans (le_max_right _ _)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hfin_bdd N₀
  refine ⟨max M₁ (M₀ + 1), le_max_of_le_left hM₁_nn, fun k x hx ↦ ?_⟩
  by_cases hk : k < N₀
  · exact (hM₁ k hk x hx).trans (le_max_left _ _)
  · obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (hsub k hx)
      (by rw [ConvexBody.hausdorffDist_coe]; exact hN₀ k (Nat.not_lt.mp hk))
      ConvexBody.hausdorffEDist_ne_top
    have hnorm : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_eq_norm] using norm_add_le (x - y) y
    exact (show ‖x‖ ≤ M₀ + 1 by linarith [hM₀ y hy]).trans (le_max_right _ _)

private lemma ceNum_upper_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {A : ℕ → NonemptyCompacts E}
    {A₀ : NonemptyCompacts E} (hA : Tendsto A atTop (𝓝 A₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ k ≥ N₁, ceNum (A k) < ceNum A₀ + ε := by
  by_contra hnot; push Not at hnot
  obtain ⟨φ, hφ, hφ_ge⟩ := exists_seq_strictMono_of_frequently hnot
  have hAφ : Tendsto (A ∘ φ) atTop (𝓝 A₀) := hA.comp hφ.tendsto_atTop
  have hS_exists : ∀ k : ℕ, ∃ S : Set E, Convex ℝ S ∧
      S ⊆ convexHull ℝ ((A (φ k) : Set E)) \ (A (φ k) : Set E) ∧
      ceNum A₀ + ε / 2 < volume.real S := fun k ↦ by
    obtain ⟨_, ⟨S, ⟨hSc, hSsub⟩, rfl⟩, hSlt⟩ :=
      (lt_csSup_iff (ce_num_bddAbove (A (φ k))) (ce_num_nonempty (A (φ k)))).mp
        (by linarith [hφ_ge k] : ceNum A₀ + ε / 2 < ceNum (A (φ k)))
    exact ⟨S, hSc, hSsub, hSlt⟩
  let S : ℕ → Set E := fun k ↦ (hS_exists k).choose
  have hS_conv : ∀ k, Convex ℝ (S k) := fun k ↦ (hS_exists k).choose_spec.1
  have hS_sub : ∀ k, S k ⊆ convexHull ℝ (A (φ k) : Set E) \ (A (φ k) : Set E) :=
    fun k ↦ (hS_exists k).choose_spec.2.1
  have hS_vol : ∀ k, ceNum A₀ + ε / 2 < volume.real (S k) := fun k ↦ (hS_exists k).choose_spec.2.2
  have hS_pos : ∀ k, 0 < volume.real (S k) := fun k ↦ by linarith [ceNum_nonneg A₀, hS_vol k]
  let K : ℕ → ConvexBody E := fun k ↦ ceClosureBody (hS_conv k) (hS_sub k) (hS_pos k)
  have hK_sub_hull : ∀ k, (K k : Set E) ⊆ ((A (φ k)).convexHullBody : Set E) := fun k ↦
    closure_minimal ((hS_sub k).trans Set.sdiff_subset) (A (φ k)).convexHullBody.isClosed
  have hK_vol : ∀ k, ceNum A₀ + ε / 2 < volume.real (K k : Set E) := fun k ↦
    (hS_vol k).trans_le (measureReal_mono subset_closure (K k).isCompact.measure_lt_top.ne)
  have hHull_lim : Tendsto (fun k ↦ (A (φ k)).convexHullBody) atTop (𝓝 A₀.convexHullBody) :=
    NonemptyCompacts.lipschitzWith_one_convexHullBody.continuous.tendsto A₀ |>.comp hAφ
  obtain ⟨K₀, ψ, hψ, hKψ⟩ := ConvexBody.blaschke_selection_of_exists_norm_le
    (uniform_norm_bound_of_sub_tendsto hHull_lim hK_sub_hull)
  have hK₀_vol : ceNum A₀ + ε / 2 ≤ volume.real (K₀ : Set E) :=
    ge_of_tendsto ((continuous_volumeReal_convexBody.tendsto K₀).comp hKψ)
      (Eventually.of_forall fun k ↦ (hK_vol (ψ k)).le)
  have hK₀_sub : (K₀ : Set E) ⊆ convexHull ℝ (A₀ : Set E) := by
    rw [← NonemptyCompacts.coe_convexHullBody A₀]
    exact convexBody_subset_of_tendsto hKψ (hHull_lim.comp hψ.tendsto_atTop)
      fun k ↦ hK_sub_hull (ψ k)
  have hE₀_disj : Disjoint (interior (K₀ : Set E)) (A₀ : Set E) := by
    refine Set.disjoint_left.mpr fun x hx_int hxA₀ ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    obtain ⟨N_K, hNK⟩ := Metric.tendsto_atTop.mp hKψ (r / 3) (by positivity)
    obtain ⟨N_A, hNA⟩ := Metric.tendsto_atTop.mp (hAφ.comp hψ.tendsto_atTop) (r / 3) (by positivity)
    let m := max N_K N_A
    have hmK : dist (K₀ : ConvexBody E) (K (ψ m)) < r / 3 := by
      rw [dist_comm]; exact hNK m (le_max_left _ _)
    have hmA : dist A₀ (A (φ (ψ m))) < r / 3 := by
      rw [dist_comm]; exact hNA m (le_max_right _ _)
    have hball_int := interior_maximal (ball_half_subset_of_ball_subset K₀.convex
      (K (ψ m)).convex (K (ψ m)).isClosed (K (ψ m)).nonempty (δ := r / 3) hr (by positivity)
      (by linarith) hball fun s hs ↦ Metric.exists_dist_lt_of_hausdorffDist_lt hs
        (by rwa [ConvexBody.hausdorffDist_coe]) ConvexBody.hausdorffEDist_ne_top) isOpen_ball
    obtain ⟨a, haA, hxa⟩ := (NonemptyCompacts.dist_lt_iff_exists.mp hmA).1 x hxA₀
    exact (hS_sub (ψ m) (ceClosureBody_interior_subset (hS_conv _) (hS_sub _) (hS_pos _)
      (hball_int (by rw [Metric.mem_ball, dist_comm]; linarith)))).2 haA
  have hE₀_vol : volume.real (interior (K₀ : Set E)) = volume.real (K₀ : Set E) := by
    rw [Measure.real, measure_interior_of_null_frontier (K₀.convex.addHaar_frontier volume)]; rfl
  have hE₀_le : volume.real (interior (K₀ : Set E)) ≤ ceNum A₀ :=
    le_csSup (ce_num_bddAbove A₀) ⟨interior (K₀ : Set E), ⟨K₀.convex.interior,
      fun x hx ↦ ⟨hK₀_sub (interior_subset hx), Set.disjoint_left.mp hE₀_disj hx⟩⟩, rfl⟩
  linarith

private lemma ceNum_lower_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {A : ℕ → NonemptyCompacts E}
    {A₀ : NonemptyCompacts E} (hA : Tendsto A atTop (𝓝 A₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ k ≥ N₂, ceNum A₀ - ε < ceNum (A k) := by
  by_cases hzero : ceNum A₀ = 0
  · exact ⟨0, fun k _ ↦ by linarith [ceNum_nonneg (A k)]⟩
  · have hpos : 0 < ceNum A₀ := lt_of_le_of_ne (ceNum_nonneg A₀) (Ne.symm hzero)
    let ε' : ℝ := min ε (ceNum A₀)
    obtain ⟨_, ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩, hS_vol⟩ :=
      (lt_csSup_iff (ce_num_bddAbove A₀) (ce_num_nonempty A₀)).mp
        (by linarith [lt_min hε hpos] : ceNum A₀ - ε' / 2 < ceNum A₀)
    have hS_pos : 0 < volume.real S := by linarith [min_le_right ε (ceNum A₀)]
    let K : ConvexBody E := ceClosureBody hS_conv hS_sub hS_pos
    have hK_sub_hull : (K : Set E) ⊆ convexHull ℝ (A₀ : Set E) :=
      closure_minimal (hS_sub.trans Set.sdiff_subset) A₀.convexHullBody.isClosed
    obtain ⟨x₀, hx₀⟩ := (convex_nonempty_interior_of_pos_volumeReal hS_conv hS_pos).2.mono
      (interior_mono subset_closure)
    obtain ⟨η, hη0, hη1, hη_bound⟩ := exists_homothety_shrink_params K (half_pos (lt_min hε hpos))
    have hK_vol : ceNum A₀ - ε' / 2 < volume.real (K : Set E) :=
      hS_vol.trans_le (measureReal_mono subset_closure K.isCompact.measure_lt_top.ne)
    let K_shrunk : Set E := AffineMap.homothety x₀ (1 - η) '' (K : Set E)
    have hK_shrunk_comp : IsCompact K_shrunk := K.isCompact.image
      ((continuous_id.sub continuous_const).const_smul (1 - η) |>.add continuous_const)
    have hK_shrunk_vol : ceNum A₀ - ε < volume.real K_shrunk := by
      rw [volumeReal_homothety_convexBody x₀ (sub_nonneg.mpr hη1.le) (K : Set E)]
      linarith [min_le_left ε (ceNum A₀)]
    have hK_shrunk_int : K_shrunk ⊆ interior (K : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      have hcomb : AffineMap.homothety x₀ (1 - η) z = η • x₀ + (1 - η) • z := by
        rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
      exact hcomb ▸ K.convex.combo_interior_self_mem_interior hx₀ hz hη0
        (sub_nonneg.mpr hη1.le) (by ring)
    have hK_shrunk_disj₀ : Disjoint K_shrunk (A₀ : Set E) := Set.disjoint_left.mpr fun _ hy hyA₀ ↦
      (hS_sub (ceClosureBody_interior_subset hS_conv hS_sub hS_pos (hK_shrunk_int hy))).2 hyA₀
    obtain ⟨y_min, hy_min, hy_min_le⟩ := hK_shrunk_comp.exists_isMinOn (K.nonempty.image _)
      (Metric.continuous_infDist_pt (A₀ : Set E)).continuousOn
    let d₀ : ℝ := Metric.infDist y_min (A₀ : Set E)
    have hd₀_pos : 0 < d₀ := lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
      (Set.disjoint_left.mp hK_shrunk_disj₀ hy_min)
        ((A₀.isCompact.isClosed.mem_iff_infDist_zero A₀.nonempty).mpr h0.symm)
    obtain ⟨N_disj, hN_disj⟩ := (Metric.tendsto_atTop.mp hA) (d₀ / 2) (half_pos hd₀_pos)
    have h_eventually_hull : ∃ N_hull : ℕ, ∀ k ≥ N_hull, K_shrunk ⊆ convexHull ℝ (A k : Set E) := by
      by_contra hnot; push Not at hnot
      obtain ⟨φ, hφ, hφ_not⟩ := exists_seq_strictMono_of_frequently hnot
      have hy_exists : ∀ k : ℕ, ∃ y ∈ K_shrunk, y ∉ convexHull ℝ (A (φ k) : Set E) :=
        fun k ↦ Set.not_subset.mp (hφ_not k)
      obtain ⟨y₀, hy₀, ψ, hψ, hyψ⟩ :=
        hK_shrunk_comp.tendsto_subseq fun k ↦ (hy_exists k).choose_spec.1
      obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp (interior_mono hK_sub_hull (hK_shrunk_int hy₀)))
      have hHull_lim : Tendsto (fun k ↦ (A (φ (ψ k))).convexHullBody) atTop (𝓝 A₀.convexHullBody) :=
        (NonemptyCompacts.lipschitzWith_one_convexHullBody.continuous.tendsto A₀).comp
          (hA.comp (hφ.comp hψ).tendsto_atTop)
      obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hHull_lim) (r₀ / 3) (by positivity)
      obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hyψ) (r₀ / 2) (half_pos hr₀)
      let m := max M₁ M₂
      have hm_hull : dist A₀.convexHullBody (A (φ (ψ m))).convexHullBody < r₀ / 3 := by
        rw [dist_comm]; exact hM₁ m (le_max_left _ _)
      exact (hy_exists (ψ m)).choose_spec.2
        (ball_half_subset_of_ball_subset A₀.convexHullBody.convex
          (A (φ (ψ m))).convexHullBody.convex (A (φ (ψ m))).convexHullBody.isClosed
          (A (φ (ψ m))).convexHullBody.nonempty (δ := r₀ / 3) hr₀ (by positivity) (by linarith)
          hball₀ (fun s hs ↦ Metric.exists_dist_lt_of_hausdorffDist_lt hs
            (by rwa [ConvexBody.hausdorffDist_coe]) ConvexBody.hausdorffEDist_ne_top)
          (Metric.mem_ball.mpr (hM₂ m (le_max_right _ _))))
    obtain ⟨N_hull, hN_hull⟩ := h_eventually_hull
    refine ⟨max N_disj N_hull, fun k hk ↦ ?_⟩
    have hdisj_k : Disjoint K_shrunk (A k : Set E) := Set.disjoint_left.mpr fun y hy hyAk ↦ by
      obtain ⟨a₀, ha₀, hya₀⟩ := (NonemptyCompacts.dist_lt_iff_exists.mp
        (hN_disj k (le_trans (le_max_left _ _) hk))).1 y hyAk
      linarith [(hy_min_le hy).trans (Metric.infDist_le_dist_of_mem ha₀)]
    exact hK_shrunk_vol.trans_le (le_csSup (ce_num_bddAbove (A k)) ⟨K_shrunk,
      ⟨K.convex.affine_image _, fun y hy ↦ ⟨hN_hull k (le_trans (le_max_right _ _) hk) hy,
        Set.disjoint_left.mp hdisj_k hy⟩⟩, rfl⟩)

private lemma tendsto_ceNum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {A : ℕ → NonemptyCompacts E}
    {A₀ : NonemptyCompacts E} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ ceNum (A k)) atTop (𝓝 (ceNum A₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := ceNum_upper_of_tendsto hA hε
  obtain ⟨N₂, hN₂⟩ := ceNum_lower_of_tendsto hA hε
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ k (le_trans (le_max_right _ _) hk)],
    by linarith [hN₁ k (le_trans (le_max_left _ _) hk)]⟩

/-- `ce` is continuous on the positive convex-hull-volume domain
`{A : NonemptyCompacts E | 0 < volume.real (convexHull ℝ (A : Set E))}` in any finite-dimensional
real normed space `E`. -/
theorem continuousOn_ce_pos_hull_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    ContinuousOn (ce (E := E))
      {A : NonemptyCompacts E | 0 < volume.real (convexHull ℝ (A : Set E))} := by
  have hcont_num : Continuous (ceNum (E := E)) :=
    continuous_iff_seqContinuous.mpr fun _ _ hA ↦ tendsto_ceNum hA
  have hfn : (ce (E := E)) =
      fun A : NonemptyCompacts E ↦ ceNum A / volume.real (convexHull ℝ (A : Set E)) :=
    funext ce_def
  rw [hfn]
  exact hcont_num.continuousOn.div continuous_volumeReal_convexHull.continuousOn
    fun A hA ↦ (Set.mem_ofPred_eq.mp hA).ne'

/-- In any `1`-dimensional real normed space `E`, every nontrivial compact set has convex hull of
strictly positive volume, so `ce` is continuous on all of `NontrivialCompacts E`. -/
theorem continuous_ce_nontrivial_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (hdim : Module.finrank ℝ E = 1) :
    Continuous (fun A : NontrivialCompacts E ↦ ce A.1) := by
  have hpos : ∀ A : NontrivialCompacts E, 0 < volume.real (convexHull ℝ (A.1 : Set E)) := by
    intro A; obtain ⟨x, hx, y, hy, hxy⟩ := A.2
    let S : AffineSubspace ℝ E := affineSpan ℝ (convexHull ℝ (A.1 : Set E))
    have hxS : x ∈ S := subset_affineSpan ℝ _ (subset_convexHull ℝ _ hx)
    have hnt_dir : Nontrivial S.direction :=
      ⟨⟨⟨y -ᵥ x, AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hy)) hxS⟩, 0,
        by simpa using vsub_ne_zero.mpr hxy.symm⟩⟩
    have hdir_pos : 0 < Module.finrank ℝ S.direction := Module.finrank_pos
    have hdir_le : Module.finrank ℝ S.direction ≤ 1 := hdim ▸ S.direction.finrank_le
    have hS_top : S = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxS⟩).mp
      (Submodule.eq_top_of_finrank_eq
        (by omega : Module.finrank ℝ S.direction = Module.finrank ℝ E))
    have hvol_pos : 0 < volume (convexHull ℝ (A.1 : Set E)) :=
      (convex_convexHull ℝ _).addHaar_pos_iff_affineSpan_eq_top.mpr hS_top
    exact ENNReal.toReal_pos hvol_pos.ne' A.1.isCompact.convexHull.measure_lt_top.ne
  exact continuousOn_ce_pos_hull_volume.comp_continuous continuous_subtype_val
    fun A ↦ Set.mem_ofPred_eq.mpr (hpos A)

/-- On `ℝ` (dimension `1`), `ce` is continuous on all of `NontrivialCompacts ℝ`. -/
@[continuity, fun_prop]
theorem continuous_ce_nontrivial_real :
    Continuous (fun A : NontrivialCompacts ℝ ↦ ce A.1) :=
  continuous_ce_nontrivial_of_finrank_eq_one (Module.finrank_self ℝ)

/-- On `EuclideanSpace ℝ (Fin 1)` (dimension `1`), `ce` is continuous on all of
`NontrivialCompacts (EuclideanSpace ℝ (Fin 1))`. -/
@[continuity, fun_prop]
theorem continuous_ce_nontrivial_euclidean_one :
    Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin 1)) ↦ ce A.1) :=
  continuous_ce_nontrivial_of_finrank_eq_one (by simp)

end CeContinuity

section CeDiscontinuityDimTwo

private noncomputable def thinBoxTop {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (i : Fin n) : ℝ :=
  if i = ⟨0, by omega⟩ then 1 else 1 / ((k : ℝ) + 1)

private lemma thinBoxTop_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (i : Fin n) :
    0 < thinBoxTop hn k i := by
  dsimp only [thinBoxTop]
  by_cases hi : i = ⟨0, by omega⟩
  · simp only [hi, ↓reduceIte, zero_lt_one]
  · simp only [hi, ↓reduceIte]; positivity

private noncomputable def thinBox {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  boxCompacts n 0 (thinBoxTop hn k) fun i ↦ (thinBoxTop_pos hn k i).le

private def thinBoxBoundarySet {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) |
    x ⟨0, by omega⟩ = 0 ∨ x ⟨0, by omega⟩ = 1 ∨
      ∃ j : Fin n, j ≠ ⟨0, by omega⟩ ∧ (x j = 0 ∨ x j = 1 / ((k : ℝ) + 1))}

private lemma isCompact_thinBoxBoundarySet {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    IsCompact (thinBoxBoundarySet hn k) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let h : ℝ := 1 / ((k : ℝ) + 1)
  have heq : thinBoxBoundarySet hn k =
      (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) ∩
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) ⁻¹' ({0, 1} : Set ℝ) ∪
          ⋃ j : {j : Fin n // j ≠ i₀},
            (fun x : EuclideanSpace ℝ (Fin n) ↦ x j.1) ⁻¹' ({0, h} : Set ℝ)) := by
    ext x; simp only [thinBoxBoundarySet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
      Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists,
      exists_prop, or_assoc, i₀, h]
  rw [heq]
  exact (thinBox hn k).isCompact.of_isClosed_subset ((thinBox hn k).isCompact.isClosed.inter
    ((((Set.finite_singleton (1 : ℝ)).insert 0).isClosed.preimage
      (PiLp.continuous_apply 2 _ i₀)).union (isClosed_iUnion_of_finite fun j ↦
        ((Set.finite_singleton h).insert 0).isClosed.preimage (PiLp.continuous_apply 2 _ j.1))))
    Set.inter_subset_left

private noncomputable def thinBoxBoundary {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨thinBoxBoundarySet hn k, isCompact_thinBoxBoundarySet hn k⟩, ⟨0,
    ⟨mem_eBox.mpr fun i ↦ ⟨le_rfl, (thinBoxTop_pos hn k i).le⟩, Or.inl rfl⟩⟩⟩

private lemma thinBoxBoundary_nontrivial {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (thinBoxBoundary hn k : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨0, ⟨mem_eBox.mpr fun i ↦ ⟨le_rfl, (thinBoxTop_pos hn k i).le⟩, Or.inl rfl⟩,
    e0 hn1, ⟨mem_eBox.mpr fun i ↦ ?_, Or.inr (Or.inl (by simp [e0_def]))⟩, (e0_ne_zero hn1).symm⟩
  by_cases hi : i = ⟨0, by omega⟩
  · simp [e0_def, thinBoxTop, hi]
  · simp only [e0_def, thinBoxTop, hi, ↓reduceIte, PiLp.single_eq_of_ne (p := 2) hi]
    exact ⟨le_rfl, by positivity⟩

private lemma convexHull_thinBoxBoundary {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    convexHull ℝ (thinBoxBoundary hn k : Set (EuclideanSpace ℝ (Fin n))) =
      (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) := by
  have hle : (0 : Fin n → ℝ) ≤ thinBoxTop hn k := fun i ↦ (thinBoxTop_pos hn k i).le
  refine Set.Subset.antisymm (convexHull_min (fun _ hx ↦ hx.1) (eBox_convex n _ _)) ?_
  change eBox n 0 (thinBoxTop hn k) ⊆ convexHull ℝ (thinBoxBoundary hn k : Set _)
  rw [← convexHull_boxCorners hle]
  refine convexHull_mono fun x hx ↦ ⟨mem_eBox.mpr fun i ↦ ?_, ?_⟩
  · rcases hx i trivial with hi0 | hib
    · rw [hi0]; exact ⟨le_rfl, hle i⟩
    · rw [hib]; exact ⟨hle i, le_rfl⟩
  · rcases hx ⟨0, by omega⟩ trivial with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by simpa [thinBoxTop] using h1))

private lemma thinBox_sdiff_thinBoxBoundary {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) \
        (thinBoxBoundary hn k : Set (EuclideanSpace ℝ (Fin n))) =
      eOpenBox n 0 (thinBoxTop hn k) := by
  ext x; simp only [Set.mem_sdiff, SetLike.mem_coe]
  change x ∈ (thinBox hn k : Set _) ∧ ¬ x ∈ thinBoxBoundarySet hn k ↔ x ∈ eOpenBox n 0 _
  simp only [thinBoxBoundarySet, Set.mem_ofPred_eq, not_and, not_or, not_exists, mem_eOpenBox,
    Set.mem_Ioo]
  constructor
  · rintro ⟨hxP, hnot⟩ i
    have hnot' := hnot hxP; have hxi := (mem_eBox.mp hxP) i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp only [thinBoxTop, ↓reduceIte, Pi.zero_apply] at hxi ⊢
      exact ⟨lt_of_le_of_ne hxi.1 (Ne.symm hnot'.1), lt_of_le_of_ne hxi.2 hnot'.2.1⟩
    · have hj := hnot'.2.2 i hi; dsimp only [thinBoxTop] at hxi ⊢
      simp only [hi, ↓reduceIte, Pi.zero_apply] at hxi ⊢
      exact ⟨lt_of_le_of_ne hxi.1 (Ne.symm hj.1), lt_of_le_of_ne hxi.2 hj.2⟩
  · intro hx
    refine ⟨mem_eBox.mpr fun i ↦ ⟨(hx i).1.le, (hx i).2.le⟩, fun _ ↦ ?_⟩
    have h0 := hx ⟨0, by omega⟩; simp only [thinBoxTop, ↓reduceIte, Pi.zero_apply] at h0
    refine ⟨h0.1.ne', h0.2.ne, fun j hj ↦ ?_⟩
    have hj_mem := hx j; simp only [thinBoxTop, hj, ↓reduceIte, Pi.zero_apply] at hj_mem
    exact ⟨hj_mem.1.ne', hj_mem.2.ne⟩

private lemma ce_thinBoxBoundary {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ce (thinBoxBoundary hn k) = 1 := by
  have hle : (0 : Fin n → ℝ) ≤ thinBoxTop hn k := fun i ↦ (thinBoxTop_pos hn k i).le
  have hvol_pos : 0 < volume.real (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) := by
    change 0 < volume.real (eBox n 0 (thinBoxTop hn k))
    rw [eBox_volumeReal hle]; exact Finset.prod_pos fun i _ ↦ by simpa using thinBoxTop_pos hn k i
  have hvol_open : volume.real (eOpenBox n 0 (thinBoxTop hn k)) =
      volume.real (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) := by
    change volume.real (eOpenBox n 0 (thinBoxTop hn k)) = volume.real (eBox n 0 (thinBoxTop hn k))
    rw [eOpenBox_volumeReal hle, eBox_volumeReal hle]
  have hsup : sSup ((fun S : Set (EuclideanSpace ℝ (Fin n)) ↦ volume.real S) ''
      {S : Set (EuclideanSpace ℝ (Fin n)) |
        Convex ℝ S ∧ S ⊆ convexHull ℝ (thinBoxBoundary hn k : Set _) \
          (thinBoxBoundary hn k : Set _)}) =
      volume.real (thinBox hn k : Set (EuclideanSpace ℝ (Fin n))) := by
    refine le_antisymm (csSup_le (ce_num_nonempty _) ?_)
      (le_csSup (ce_num_bddAbove _) ⟨eOpenBox n 0 (thinBoxTop hn k), ⟨eOpenBox_convex _ _ _,
        by rw [convexHull_thinBoxBoundary hn k, thinBox_sdiff_thinBoxBoundary hn k]⟩, hvol_open⟩)
    rintro _ ⟨S, ⟨-, hS⟩, rfl⟩
    rw [convexHull_thinBoxBoundary hn k] at hS
    exact measureReal_mono (hS.trans Set.sdiff_subset) (thinBox hn k).isCompact.measure_lt_top.ne
  rw [ce_def, hsup, convexHull_thinBoxBoundary hn k, div_self hvol_pos.ne']

private noncomputable def unitSegment {n : ℕ} (hn : 2 ≤ n) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  let hn1 : 1 ≤ n := by omega
  let s : Set (EuclideanSpace ℝ (Fin n)) := segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (e0 hn1)
  have hs_comp : IsCompact s := by
    rw [show s = convexHull ℝ ({0, e0 hn1} : Set (EuclideanSpace ℝ (Fin n))) from
      (convexHull_pair 0 (e0 hn1)).symm]
    exact ((Set.finite_singleton (e0 hn1)).insert 0).isCompact_convexHull ℝ
  ⟨⟨s, hs_comp⟩, ⟨0, left_mem_segment ℝ 0 (e0 hn1)⟩⟩

private lemma unitSegment_nontrivial {n : ℕ} (hn : 2 ≤ n) :
    (unitSegment hn : Set (EuclideanSpace ℝ (Fin n))).Nontrivial :=
  let hn1 : 1 ≤ n := by omega
  ⟨0, left_mem_segment ℝ 0 (e0 hn1), e0 hn1, right_mem_segment ℝ 0 (e0 hn1),
    (e0_ne_zero hn1).symm⟩

private lemma tendsto_thinBoxBoundary {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (thinBoxBoundary hn) atTop (𝓝 (unitSegment hn)) := by
  let hn1 : 1 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hj₁ : j₁ ≠ i₀ := fun h ↦ by have hval := congrArg Fin.val h; simp [i₀, j₁] at hval
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < √n + 1))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsqrt_pos : 0 < √(n : ℝ) + 1 := by positivity
  have hk_lt : (√(n : ℝ) + 1) * (1 / ((k : ℝ) + 1)) < ε := calc
    (√(n : ℝ) + 1) * (1 / ((k : ℝ) + 1))
      ≤ (√(n : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk))
          hsqrt_pos.le
    _ < (√(n : ℝ) + 1) * (ε / (√(n : ℝ) + 1)) := mul_lt_mul_of_pos_left hN hsqrt_pos
    _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'
  refine lt_of_le_of_lt ?_ hk_lt
  rw [NonemptyCompacts.dist_le_iff_exists (by positivity)]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha0 : a i₀ ∈ Set.Icc (0 : ℝ) 1 := by
      have := (mem_eBox.mp ha.1) i₀; simpa [thinBoxTop, i₀] using this
    let b : EuclideanSpace ℝ (Fin n) := (a i₀) • e0 hn1
    have hb_mem : b ∈ (unitSegment hn : Set (EuclideanSpace ℝ (Fin n))) := by
      change b ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (e0 hn1)
      rw [segment_eq_image ℝ 0 (e0 hn1)]; exact ⟨a i₀, ha0, by simp [b]⟩
    refine ⟨b, hb_mem, ?_⟩
    have hsq : dist a b ^ 2 ≤ (n : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      calc ∑ i : Fin n, dist (a i) (b i) ^ 2
          ≤ ∑ _ : Fin n, (1 / ((k : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : i = i₀
            · subst hi
              rw [show b i₀ = a i₀ by simp [b, e0_def, i₀], dist_self, zero_pow two_ne_zero]
              positivity
            · have hai : a i ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) := by
                have := (mem_eBox.mp ha.1) i; simpa [thinBoxTop, i₀, hi] using this
              rw [show b i = 0 by simp [b, e0_def, i₀, hi], Real.dist_eq, sub_zero, sq_abs]
              nlinarith [hai.1, hai.2]
        _ = (n : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 := by simp
    have hdist_le : dist a b ≤ √(n : ℝ) * (1 / ((k : ℝ) + 1)) := by
      have hrhs : (√(n : ℝ) * (1 / ((k : ℝ) + 1))) ^ 2 = (n : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact le_of_sq_le_sq (hsq.trans_eq hrhs.symm)
        (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    exact hdist_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine ⟨b, ?_, by rw [dist_self]; positivity⟩
    change b ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (e0 hn1) at hb
    rw [segment_eq_image ℝ 0 (e0 hn1)] at hb; rcases hb with ⟨t, ht, rfl⟩
    simp only [smul_zero, zero_add]
    refine ⟨mem_eBox.mpr fun i ↦ ?_, Or.inr (Or.inr ⟨j₁, hj₁, Or.inl (by simp [e0_def, i₀, hj₁])⟩)⟩
    by_cases hi : i = i₀
    · subst hi; simpa [e0_def, thinBoxTop, i₀] using ht
    · simp only [e0_def, thinBoxTop, i₀, hi, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_eq_of_ne (p := 2) hi, mul_zero, mem_Icc]
      exact ⟨le_rfl, by positivity⟩

/-- For every `n ≥ 2`, `ce` is discontinuous on `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`,
witnessed by shrinking box boundaries converging to a unit segment (`ce Q_k = 1` along positive
convex-hull-volume sets, while `ce (segment ℝ 0 e₀) = 0`, refuting line 411 and Table 1 at line
421 of arXiv:2306.02041v2). -/
theorem not_continuous_ce {n : ℕ} (hn : 2 ≤ n) :
    ¬ Continuous (ce (E := EuclideanSpace ℝ (Fin n))) :=
  not_continuous_const_seq (tendsto_thinBoxBoundary hn) (ce_thinBoxBoundary hn) (by
    rw [ce_eq_zero_of_convex (convex_segment 0 _)]; exact one_ne_zero)

/-- For every `n ≥ 2`, `ce` is discontinuous on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`
(refuting line 411 and Table 1 at line 421 of arXiv:2306.02041v2). -/
theorem not_continuous_ce_nontrivial {n : ℕ} (hn : 2 ≤ n) :
    ¬ Continuous (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ ce A.1) :=
  not_continuous_const_seq (tendsto_subtype_rng.mpr (tendsto_thinBoxBoundary hn) :
      Tendsto (fun k ↦ (⟨thinBoxBoundary hn k, thinBoxBoundary_nontrivial hn k⟩ :
        NontrivialCompacts (EuclideanSpace ℝ (Fin n)))) atTop
        (𝓝 ⟨unitSegment hn, unitSegment_nontrivial hn⟩))
    (ce_thinBoxBoundary hn) (by
      rw [ce_eq_zero_of_convex (convex_segment 0 _)]; exact one_ne_zero)

end CeDiscontinuityDimTwo

end ConvexityMeasure

end Papers.arxiv_2306_02041
