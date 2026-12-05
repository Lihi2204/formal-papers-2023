module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.HausdorffExistence

/-!
# Hausdorff Convergence of Discrete Contours

Formalization of Section 6.3 of Sande and Wind, *"Minimal Convex Environmental Contours"*
(`arXiv:2308.01753`):

- **Hausdorff distance of full-sphere inflation**: identification of
  `inflateBody K Set.univ e he positiveSpan_univ` with `K + ConvexBody.closedBall 0 e he` and
  `{x | Metric.infDist x (K : Set _) ≤ e}`, and exact Hausdorff distance identity
  `dist (inflateBody K Set.univ e he positiveSpan_univ) K = e` (`mem_add_closedBall_iff_infDist_le`,
  `inflateBody_univ_eq_add_closedBall`, `coe_inflateBody_univ_eq_infDist_le`,
  `dist_inflateBody_univ_eq`, `hausdorffDist_coe_inflateBody_univ_eq`).
- **Continuous-inflation near-optimality**: any `γ`-near-optimal discrete solution inflated over
  all of `S^{N-1}` by `e = δ (L_C + 12 √N (‖C‖_∞ + γ))` belongs to `contNearOpt C (γ + β)` with
  `β = e + 32 √N (‖C‖_∞ + γ) ε` (`inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt`).
- **Hausdorff continuity of continuous near-optimal sets**: `hausdorffDist_contNearOpt_eq_sSup`,
  `tendsto_hausdorffDist_contNearOpt_zero`, and `forall_pos_exists_hausdorffDist_contNearOpt_le`.
- **Inclusion of exact continuous optima in discrete near-optimal sets**:
  `contNearOpt_zero_subset_discNearOpt`.
- **Main Hausdorff convergence theorems**: convergence of `discNearOpt C (u n) (w n) (γ n)` to
  `contNearOpt C 0` in Hausdorff distance (`tendsto_hausdorffDist_discNearOpt_contNearOpt_zero`),
  one-sided Hausdorff convergence of exact discrete optima `discNearOpt C (u n) (w n) 0`
  (`tendsto_sSup_infDist_discNearOpt_zero`), and full Hausdorff convergence of exact discrete optima
  when the continuous optimal contour is unique
  (`tendsto_hausdorffDist_discNearOpt_zero_of_unique`).

## Main declarations

- `mem_add_closedBall_iff_infDist_le`, `inflateBody_univ_eq_add_closedBall`,
  `coe_inflateBody_univ_eq_infDist_le`, `dist_inflateBody_univ_eq`,
  `hausdorffDist_coe_inflateBody_univ_eq`.
- `inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt`.
- `hausdorffDist_contNearOpt_eq_sSup`, `tendsto_hausdorffDist_contNearOpt_zero`,
  `forall_pos_exists_hausdorffDist_contNearOpt_le`.
- `contNearOpt_zero_subset_discNearOpt`.
- `tendsto_hausdorffDist_discNearOpt_contNearOpt_zero`, `tendsto_sSup_infDist_discNearOpt_zero`,
  `tendsto_hausdorffDist_discNearOpt_zero_of_unique`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 6.3):

- Lemma 6.5: `mem_add_closedBall_iff_infDist_le`,
  `inflateBody_univ_eq_add_closedBall`, `coe_inflateBody_univ_eq_infDist_le`,
  `dist_inflateBody_univ_eq`, `hausdorffDist_coe_inflateBody_univ_eq`.
- Proposition 6.6: `inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt`.
- Proposition 6.7: `hausdorffDist_contNearOpt_eq_sSup`,
  `tendsto_hausdorffDist_contNearOpt_zero`, `forall_pos_exists_hausdorffDist_contNearOpt_le`.
- Lemma 6.8: `contNearOpt_zero_subset_discNearOpt`.
- Theorem 6.9: `tendsto_hausdorffDist_discNearOpt_contNearOpt_zero`,
  `tendsto_sSup_infDist_discNearOpt_zero`, `tendsto_hausdorffDist_discNearOpt_zero_of_unique`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2308_01753

section HausdorffHelpers

private lemma bddAbove_infDist_image_of_isCompact {α : Type*} [MetricSpace α]
    {s t : Set α} (hs_cpt : IsCompact s) :
    BddAbove ((fun x ↦ Metric.infDist x t) '' s) :=
  (hs_cpt.image (Metric.continuous_infDist_pt (s := t))).bddAbove

private lemma hausdorffDist_eq_max_sSup_infDist_of_isCompact {α : Type*} [MetricSpace α]
    {s t : Set α} (hs_cpt : IsCompact s) (ht_cpt : IsCompact t)
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty) :
    Metric.hausdorffDist s t =
      max (sSup ((fun x ↦ Metric.infDist x t) '' s))
        (sSup ((fun y ↦ Metric.infDist y s) '' t)) := by
  have hfin : Metric.hausdorffEDist s t ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs_ne ht_ne
      hs_cpt.isBounded ht_cpt.isBounded
  have hfin' : Metric.hausdorffEDist t s ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  have hs_bdd := bddAbove_infDist_image_of_isCompact (t := t) hs_cpt
  have ht_bdd := bddAbove_infDist_image_of_isCompact (t := s) ht_cpt
  have hs_nonneg : 0 ≤ sSup ((fun x ↦ Metric.infDist x t) '' s) := by
    obtain ⟨x₀, hx₀⟩ := hs_ne
    exact Metric.infDist_nonneg.trans (le_csSup hs_bdd ⟨x₀, hx₀, rfl⟩)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left hs_nonneg) ?_ ?_
    · intro x hx
      exact (le_csSup hs_bdd ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · intro y hy
      exact (le_csSup ht_bdd ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  · refine csSup_le (hs_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Metric.infDist_le_hausdorffDist_of_mem hx hfin
  · refine csSup_le (ht_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (Metric.infDist_le_hausdorffDist_of_mem hy hfin').trans_eq Metric.hausdorffDist_comm

private lemma hausdorffDist_eq_sSup_infDist_of_subset {α : Type*} [MetricSpace α]
    {s t : Set α} (hs_cpt : IsCompact s) (ht_cpt : IsCompact t)
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty) (hts : t ⊆ s) :
    Metric.hausdorffDist s t = sSup ((fun x ↦ Metric.infDist x t) '' s) := by
  rw [hausdorffDist_eq_max_sSup_infDist_of_isCompact hs_cpt ht_cpt hs_ne ht_ne]
  have hs_bdd := bddAbove_infDist_image_of_isCompact (t := t) hs_cpt
  have ht_bdd := bddAbove_infDist_image_of_isCompact (t := s) ht_cpt
  have hs_nonneg : 0 ≤ sSup ((fun x ↦ Metric.infDist x t) '' s) := by
    obtain ⟨x₀, hx₀⟩ := hs_ne
    exact Metric.infDist_nonneg.trans (le_csSup hs_bdd ⟨x₀, hx₀, rfl⟩)
  have ht_zero : sSup ((fun y ↦ Metric.infDist y s) '' t) = 0 := by
    refine le_antisymm (csSup_le (ht_ne.image _) ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (Metric.infDist_zero_of_mem (hts hy)).le
    · obtain ⟨y₀, hy₀⟩ := ht_ne
      exact Metric.infDist_nonneg.trans (le_csSup ht_bdd ⟨y₀, hy₀, rfl⟩)
  rw [ht_zero, max_eq_left hs_nonneg]

end HausdorffHelpers

/-! ### 1. Full-Sphere Inflation and Exact Hausdorff Distance -/

section ContourExtensionV2

variable {N : ℕ}

/-- A point `x` belongs to the Minkowski sum `K + ConvexBody.closedBall 0 e he` if and only if
`Metric.infDist x (K : Set _) ≤ e`. -/
theorem mem_add_closedBall_iff_infDist_le
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {e : ℝ} (he : 0 ≤ e)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ (K + ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) e he :
      Set (EuclideanSpace ℝ (Fin N))) ↔
      Metric.infDist x (K : Set (EuclideanSpace ℝ (Fin N))) ≤ e := by
  rw [ConvexBody.coe_add, ConvexBody.coe_closedBall]
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    rw [mem_closedBall_zero_iff] at hc
    have hdist : dist (b + c) b ≤ e := by
      simpa [dist_eq_norm] using hc
    exact (Metric.infDist_le_dist_of_mem hb).trans hdist
  · intro hinf
    obtain ⟨b, hb, hbx⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    refine ⟨b, hb, x - b, ?_, add_sub_cancel b x⟩
    rw [mem_closedBall_zero_iff, ← dist_eq_norm, ← hbx]
    exact hinf

/-- Inflating a convex body `K` over the entire unit sphere `S^{N-1}` by `e ≥ 0` coincides with
the Minkowski sum `K + ConvexBody.closedBall 0 e he`. -/
theorem inflateBody_univ_eq_add_closedBall
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {e : ℝ} (he : 0 ≤ e) :
    inflateBody K Set.univ e he positiveSpan_univ =
      K + ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) e he := by
  apply ConvexBody.ext
  rw [coe_inflateBody, inflateSet_def,
    coe_eq_iInter_halfspaceLe (K + ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) e he)]
  ext x
  have hadd : ∀ u : EuclideanSpace ℝ (Fin N),
      (K + ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) e he).innerSupportFun u =
        K.innerSupportFun u +
          (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) e he).innerSupportFun u :=
    fun u ↦ by
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
  simp only [Set.mem_iInter, Set.mem_univ, forall_true_left, mem_halfspaceLe,
    hadd, ConvexBody.innerSupportFun_closedBall he, norm_eq_of_mem_sphere, mul_one]

/-- The underlying set of `inflateBody K Set.univ e he positiveSpan_univ` is the closed
`e`-neighborhood `{x | Metric.infDist x (K : Set _) ≤ e}`. -/
theorem coe_inflateBody_univ_eq_infDist_le
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {e : ℝ} (he : 0 ≤ e) :
    (inflateBody K Set.univ e he positiveSpan_univ : Set (EuclideanSpace ℝ (Fin N))) =
      {x | Metric.infDist x (K : Set (EuclideanSpace ℝ (Fin N))) ≤ e} := by
  rw [inflateBody_univ_eq_add_closedBall]
  ext x
  exact mem_add_closedBall_iff_infDist_le K he x

/-- In positive dimension, inflating a convex body `K` over `S^{N-1}` by `e ≥ 0` yields a convex
body at Hausdorff distance exactly `e` from `K`. -/
theorem dist_inflateBody_univ_eq [NeZero N]
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {e : ℝ} (he : 0 ≤ e) :
    dist (inflateBody K Set.univ e he positiveSpan_univ) K = e := by
  refine le_antisymm ?_ ?_
  · rw [← ConvexBody.hausdorffDist_coe]
    refine Metric.hausdorffDist_le_of_infDist he ?_ ?_
    · intro x hx
      rw [coe_inflateBody_univ_eq_infDist_le] at hx
      exact hx
    · intro y hy
      rw [Metric.infDist_zero_of_mem (le_inflateBody hy)]
      exact he
  · obtain ⟨u₀, hu₀⟩ :=
      (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin N))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have h := abs_innerSupportFun_sub_le_dist
      (inflateBody K Set.univ e he positiveSpan_univ) K ⟨u₀, hu₀⟩
    rwa [innerSupportFun_inflateBody_univ, add_sub_cancel_left, abs_of_nonneg he] at h

/-- Set-level Hausdorff distance form of `dist_inflateBody_univ_eq`. -/
theorem hausdorffDist_coe_inflateBody_univ_eq [NeZero N]
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {e : ℝ} (he : 0 ≤ e) :
    Metric.hausdorffDist
        (inflateBody K Set.univ e he positiveSpan_univ : Set (EuclideanSpace ℝ (Fin N)))
        (K : Set (EuclideanSpace ℝ (Fin N))) = e := by
  rw [ConvexBody.hausdorffDist_coe, dist_inflateBody_univ_eq]

end ContourExtensionV2

/-! ### 2. Continuous Inflation of Discrete Near-Optimal Contours -/

section ContinuousInflationNearOptimality

variable {N m : ℕ}

/-- Inflating any `γ`-near-optimal discrete contour `K ∈ discNearOpt C u w γ` over all unit
directions `S^{N-1}` by `e = δ (L_C + 12 √N (‖C‖_∞ + γ))` yields a contour in
`contNearOpt C (γ + β)`, where `β = e + 32 √N (‖C‖_∞ + γ) ε`. -/
theorem inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt [NeZero N] [NeZero m]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε γ : ℝ}
    (hq : IsEpsilonAccurate u w ε)
    (hε : ε ≤ 1 / (10 * Real.sqrt N))
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N))
    (hγ : 0 ≤ γ) {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
    (hK : K ∈ discNearOpt C u w γ) :
    let e := dispersion (Set.range u) * (L_C + 12 * Real.sqrt N * (sphereSupNorm C + γ))
    let β := e + 32 * Real.sqrt N * (sphereSupNorm C + γ) * ε
    inflateBody K Set.univ e
      (mul_nonneg (dispersion_nonneg (Set.range_nonempty u))
        (add_nonneg hLC (mul_nonneg (by positivity) (add_nonneg (sphereSupNorm_nonneg C) hγ))))
      positiveSpan_univ ∈ contNearOpt C (γ + β) := by
  intro e β
  set δ := dispersion (Set.range u)
  set M := sphereSupNorm C
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  have hM : 0 ≤ M := sphereSupNorm_nonneg C
  have hδ0 : 0 ≤ δ := dispersion_nonneg (Set.range_nonempty u)
  have hε0 : 0 ≤ ε := hq.nonneg
  have he : 0 ≤ e := mul_nonneg hδ0 (add_nonneg hLC (mul_nonneg (by positivity) (add_nonneg hM hγ)))
  set K_e := inflateBody K Set.univ e he positiveSpan_univ
  have hR_K : K.circumradius ≤ 12 * Real.sqrt N * (M + γ) :=
    circumradius_le_of_mem_discNearOpt hC hq hε hδ hγ hK
  have hKe_cont : K_e ∈ contFeasible C := by
    intro v
    have h1 := innerSupportFun_ge_sub_dispersion_of_mem_discFeasible hLC hlip hK.1 v
    have h2 : δ * (L_C + K.circumradius) ≤ e :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hR_K) hδ0
    rw [innerSupportFun_inflateBody_univ]
    linarith
  have hquad := hq.abs_meanRadius_sub_sum_le K
  rw [← discObj_def] at hquad
  have hmr_diff : K.meanRadius - discObj u w K ≤ 24 * Real.sqrt N * (M + γ) * ε :=
    calc
      K.meanRadius - discObj u w K
        ≤ 2 * ε * K.circumradius := (le_abs_self _).trans hquad
      _ ≤ 2 * ε * (12 * Real.sqrt N * (M + γ)) :=
          mul_le_mul_of_nonneg_left hR_K (mul_nonneg zero_le_two hε0)
      _ = 24 * Real.sqrt N * (M + γ) * ε := by ring
  have hopt_diff := discOptVal_sub_contOptVal_le hC hq
  have hM_le : 8 * Real.sqrt N * M * ε ≤ 8 * Real.sqrt N * (M + γ) * ε := by
    gcongr
    linarith
  have hKe_mr : K_e.meanRadius = K.meanRadius + e := meanRadius_inflateBody_univ
  refine mem_contNearOpt.mpr ⟨hKe_cont, ?_⟩
  have hK_obj : discObj u w K ≤ discOptVal C u w + γ := by linarith [hK.2]
  calc
    K_e.meanRadius - contOptVal C
      = (K.meanRadius - discObj u w K) + (discObj u w K - discOptVal C u w) +
          (discOptVal C u w - contOptVal C) + e := by rw [hKe_mr]; ring
    _ ≤ 24 * Real.sqrt N * (M + γ) * ε + γ + 8 * Real.sqrt N * M * ε + e := by linarith
    _ ≤ 24 * Real.sqrt N * (M + γ) * ε + γ + 8 * Real.sqrt N * (M + γ) * ε + e := by
        linarith [hM_le]
    _ = γ + β := by dsimp only [β]; ring

end ContinuousInflationNearOptimality

/-! ### 3. Hausdorff Continuity of Continuous Near-Optimal Sets -/

section ContinuousHausdorffContinuity

variable {N : ℕ}

/-- For continuous `C` in positive dimension and any `γ ≥ 0`, the Hausdorff distance between
`contNearOpt C γ` and `contNearOpt C 0` reduces to the one-sided supremum of distances to
`contNearOpt C 0`. -/
theorem hausdorffDist_contNearOpt_eq_sSup [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    Metric.hausdorffDist (contNearOpt C γ) (contNearOpt C 0) =
      sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) '' contNearOpt C γ) :=
  hausdorffDist_eq_sSup_infDist_of_subset
    (isCompact_contNearOpt hC hγ) (isCompact_contNearOpt hC le_rfl)
    (nonempty_contNearOpt hC hγ) (nonempty_contNearOpt hC le_rfl)
    (contNearOpt_zero_subset C hγ)

/-- As `γ → 0⁺`, `contNearOpt C γ` converges to `contNearOpt C 0` in the Hausdorff metric. -/
theorem tendsto_hausdorffDist_contNearOpt_zero [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C) :
    Tendsto (fun γ : ℝ ↦ Metric.hausdorffDist (contNearOpt C γ) (contNearOpt C 0))
      (𝓝[≥] 0) (𝓝 0) := by
  by_contra hlim
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  push Not at hlim
  obtain ⟨δ, hδ_pos, hδ_step⟩ := hlim
  have hstep : ∀ n : ℕ, ∃ γ : ℝ, 0 ≤ γ ∧ dist γ 0 < min (1 : ℝ) (1 / ((n : ℝ) + 1)) ∧
      δ ≤ dist (Metric.hausdorffDist (contNearOpt C γ) (contNearOpt C 0)) 0 := fun n ↦
    hδ_step (min 1 (1 / ((n : ℝ) + 1))) (lt_min zero_lt_one (by positivity))
  choose γ hγ_nonneg hγ_dist hγ_far using hstep
  have hγ_le_one : ∀ n, γ n ≤ 1 := fun n ↦ by
    have h1 := (hγ_dist n).trans_le (min_le_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγ_nonneg n)] at h1
    exact h1.le
  have hγ_le_inv : ∀ n, γ n ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h1 := (hγ_dist n).trans_le (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγ_nonneg n)] at h1
    exact h1.le
  have hK_step : ∀ n, ∃ K ∈ contNearOpt C (γ n),
      δ / 2 < Metric.infDist K (contNearOpt C 0) := fun n ↦ by
    have hsup :
        δ ≤ sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) '' contNearOpt C (γ n)) := by
      have hfar := hγ_far n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg,
        hausdorffDist_contNearOpt_eq_sSup hC (hγ_nonneg n)] at hfar
      exact hfar
    have hne : ((fun K ↦ Metric.infDist K (contNearOpt C 0)) '' contNearOpt C (γ n)).Nonempty :=
      (nonempty_contNearOpt hC (hγ_nonneg n)).image _
    obtain ⟨_, ⟨K, hK, rfl⟩, hK_lt⟩ := exists_lt_of_lt_csSup hne
      (show δ / 2 < sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) '' contNearOpt C (γ n))
        by linarith)
    exact ⟨K, hK, hK_lt⟩
  choose K hK_mem hK_inf using hK_step
  have hK_one : ∀ n, K n ∈ contNearOpt C 1 := fun n ↦
    contNearOpt_mono C (hγ_le_one n) (hK_mem n)
  obtain ⟨K₀, hK₀_one, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_contNearOpt hC zero_le_one).tendsto_subseq hK_one
  have hγ_sub_lim : Tendsto (fun k ↦ γ (φ k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ hγ_nonneg (φ k)) fun k ↦ ?_
    have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
    exact (hγ_le_inv (φ k)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hmr_lim : Tendsto (fun k ↦ (K (φ k)).meanRadius) atTop (𝓝 K₀.meanRadius) :=
    (continuous_meanRadius.continuousAt.tendsto).comp hφ_lim
  have hrhs_lim : Tendsto (fun k ↦ contOptVal C + γ (φ k)) atTop (𝓝 (contOptVal C + 0)) :=
    tendsto_const_nhds.add hγ_sub_lim
  have hK₀_mr : K₀.meanRadius ≤ contOptVal C := by
    have hle : ∀ k, (K (φ k)).meanRadius ≤ contOptVal C + γ (φ k) := fun k ↦ by
      linarith [(hK_mem (φ k)).2]
    simpa only [add_zero] using le_of_tendsto_of_tendsto' hmr_lim hrhs_lim hle
  have hK₀_zero : K₀ ∈ contNearOpt C 0 := ⟨hK₀_one.1, by linarith⟩
  have hinf_lim :
      Tendsto (fun k ↦ Metric.infDist (K (φ k)) (contNearOpt C 0)) atTop
        (𝓝 (Metric.infDist K₀ (contNearOpt C 0))) :=
    ((Metric.continuous_infDist_pt (s := contNearOpt C 0)).continuousAt.tendsto).comp hφ_lim
  rw [Metric.infDist_zero_of_mem hK₀_zero] at hinf_lim
  have hinf_ge : δ / 2 ≤ 0 :=
    ge_of_tendsto hinf_lim (Filter.Eventually.of_forall fun k ↦ (hK_inf (φ k)).le)
  linarith

/-- For every `β > 0`, there exists `α > 0` such that
`Metric.hausdorffDist (contNearOpt C α) (contNearOpt C 0) ≤ β`. -/
theorem forall_pos_exists_hausdorffDist_contNearOpt_le [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C) :
    ∀ β > 0, ∃ α > 0, Metric.hausdorffDist (contNearOpt C α) (contNearOpt C 0) ≤ β := by
  intro β hβ
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_hausdorffDist_contNearOpt_zero hC) β hβ
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hlt := hδ_prop (half_pos hδ).le (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hlt
  exact hlt.le

end ContinuousHausdorffContinuity

/-! ### 4. Inclusion of Exact Continuous Optima in Discrete Near-Optimal Sets -/

section ContinuousInDiscrete

variable {N m : ℕ}

/-- Every exact continuous optimal solution `K ∈ contNearOpt C 0` lies in the discrete
near-optimal set `discNearOpt C u w (16 √N ‖C‖_∞ (2 ε + δ) + L_C δ)` whenever `C` is
`L_C`-Lipschitz and `ε, δ ≤ 1 / (10 √N)`. -/
theorem contNearOpt_zero_subset_discNearOpt [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε : ℝ}
    (hq : IsEpsilonAccurate u w ε)
    (hε : ε ≤ 1 / (10 * Real.sqrt N))
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N)) :
    contNearOpt C 0 ⊆
      discNearOpt C u w
        (16 * Real.sqrt N * sphereSupNorm C * (2 * ε + dispersion (Set.range u)) +
          L_C * dispersion (Set.range u)) := by
  have hm : m ≠ 0 := by
    intro hm0
    subst hm0
    have h1 : 1 - ε ≤ 0 := by simpa using hq.one_sub_le_sum_weights
    have hsqrtN : (1 : ℝ) ≤ Real.sqrt N :=
      Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos N))
    have hε_lt : ε < 1 := by
      calc
        ε ≤ 1 / (10 * Real.sqrt N) := hε
        _ ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        _ < 1 := by norm_num
    linarith
  have : NeZero m := ⟨hm⟩
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  set δ := dispersion (Set.range u)
  set M := sphereSupNorm C
  have hM : 0 ≤ M := sphereSupNorm_nonneg C
  have hδ0 : 0 ≤ δ := dispersion_nonneg (Set.range_nonempty u)
  have hε0 : 0 ≤ ε := hq.nonneg
  have hsqrtN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  intro K hK
  refine mem_discNearOpt.mpr ⟨contFeasible_subset_discFeasible C (Set.range u) hK.1, ?_⟩
  have hR : K.circumradius ≤ 4 * Real.sqrt N * M := by
    simpa only [add_zero] using circumradius_le_of_mem_contNearOpt hC le_rfl hK
  have hquad := hq.abs_meanRadius_sub_sum_le K
  rw [← discObj_def] at hquad
  have hobj_mr : discObj u w K - K.meanRadius ≤ 8 * Real.sqrt N * M * ε := by
    calc
      discObj u w K - K.meanRadius
        ≤ 2 * ε * K.circumradius := by linarith [(neg_le_abs _).trans hquad]
      _ ≤ 2 * ε * (4 * Real.sqrt N * M) :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg zero_le_two hε0)
      _ = 8 * Real.sqrt N * M * ε := by ring
  have hK_mr : K.meanRadius ≤ contOptVal C := by linarith [hK.2]
  have hopt := contOptVal_sub_discOptVal_le hLC hlip hq hε hδ
  have hrem : 0 ≤ 4 * Real.sqrt N * M * δ := by positivity
  linarith

end ContinuousInDiscrete

/-! ### 5. Convergence of Discrete Near-Optimal Sets in Hausdorff Metric -/

section HausdorffConvergenceMain

variable {N : ℕ}

/-- Along a sequence of `ε_n`-accurate quadratures with `ε_n, δ_n ≤ 1 / (10 √N)` and
`ε_n, δ_n → 0`, the near-optimal discrete solution sets `discNearOpt C (u n) (w n) (γ n)`
with `γ n = 16 √N ‖C‖_∞ (2 ε_n + δ_n) + L_C δ_n` converge to `contNearOpt C 0` in the Hausdorff
metric. -/
theorem tendsto_hausdorffDist_discNearOpt_contNearOpt_zero [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {I : ℕ → ℕ} [∀ n, NeZero (I n)]
    {u : ∀ n, Fin (I n) → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    {w : ∀ n, Fin (I n) → ℝ} {ε : ℕ → ℝ}
    (hq : ∀ n, IsEpsilonAccurate (u n) (w n) (ε n))
    (hε_le : ∀ n, ε n ≤ 1 / (10 * Real.sqrt N))
    (hδ_le : ∀ n, dispersion (Set.range (u n)) ≤ 1 / (10 * Real.sqrt N))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hδ_lim : Tendsto (fun n ↦ dispersion (Set.range (u n))) atTop (𝓝 0)) :
    let γ : ℕ → ℝ := fun n ↦
      16 * Real.sqrt N * sphereSupNorm C * (2 * ε n + dispersion (Set.range (u n))) +
        L_C * dispersion (Set.range (u n))
    Tendsto (fun n ↦ Metric.hausdorffDist (discNearOpt C (u n) (w n) (γ n)) (contNearOpt C 0))
      atTop (𝓝 0) := by
  intro γ
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  set δ : ℕ → ℝ := fun n ↦ dispersion (Set.range (u n))
  set M : ℝ := sphereSupNorm C
  have hM : 0 ≤ M := sphereSupNorm_nonneg C
  have hδ0 : ∀ n, 0 ≤ δ n := fun n ↦ dispersion_nonneg (Set.range_nonempty (u n))
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ (hq n).nonneg
  have hγ0 : ∀ n, 0 ≤ γ n := fun n ↦ by
    dsimp only [γ]
    have h1 := hε0 n
    have h2 := hδ0 n
    positivity
  let e : ℕ → ℝ := fun n ↦ δ n * (L_C + 12 * Real.sqrt N * (M + γ n))
  let β : ℕ → ℝ := fun n ↦ e n + 32 * Real.sqrt N * (M + γ n) * ε n
  have he0 : ∀ n, 0 ≤ e n := fun n ↦
    mul_nonneg (hδ0 n) (add_nonneg hLC (mul_nonneg (by positivity) (add_nonneg hM (hγ0 n))))
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ by
    dsimp only [β]
    have h1 := he0 n
    have h2 := hε0 n
    have h3 := hγ0 n
    positivity
  have hbound : ∀ n,
      Metric.hausdorffDist (discNearOpt C (u n) (w n) (γ n)) (contNearOpt C 0) ≤
        Metric.hausdorffDist (contNearOpt C (γ n + β n)) (contNearOpt C 0) + e n := by
    intro n
    have hsub : contNearOpt C 0 ⊆ discNearOpt C (u n) (w n) (γ n) :=
      contNearOpt_zero_subset_discNearOpt hLC hlip (hq n) (hε_le n) (hδ_le n)
    have hdn_cpt : IsCompact (discNearOpt C (u n) (w n) (γ n)) :=
      isCompact_discNearOpt hC (hq n) (hε_le n) (hδ_le n) (hγ0 n)
    have hdn_ne : (discNearOpt C (u n) (w n) (γ n)).Nonempty :=
      nonempty_discNearOpt C (hq n).weight_nonneg (hγ0 n)
    rw [hausdorffDist_eq_sSup_infDist_of_subset hdn_cpt (isCompact_contNearOpt hC le_rfl)
      hdn_ne (nonempty_contNearOpt hC le_rfl) hsub]
    refine csSup_le (hdn_ne.image _) ?_
    rintro _ ⟨K, hK, rfl⟩
    let K_e := inflateBody K Set.univ (e n) (he0 n) positiveSpan_univ
    have hKe_mem : K_e ∈ contNearOpt C (γ n + β n) :=
      inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt hLC hlip (hq n) (hε_le n) (hδ_le n)
        (hγ0 n) hK
    have hdist_K : dist K K_e = e n := by
      rw [dist_comm]
      exact dist_inflateBody_univ_eq K (he0 n)
    have hinf_Ke : Metric.infDist K_e (contNearOpt C 0) ≤
        Metric.hausdorffDist (contNearOpt C (γ n + β n)) (contNearOpt C 0) := by
      have hγβ0 : 0 ≤ γ n + β n := add_nonneg (hγ0 n) (hβ0 n)
      rw [hausdorffDist_contNearOpt_eq_sSup hC hγβ0]
      exact le_csSup (bddAbove_infDist_image_of_isCompact (isCompact_contNearOpt hC hγβ0))
        ⟨K_e, hKe_mem, rfl⟩
    calc
      Metric.infDist K (contNearOpt C 0)
        ≤ Metric.infDist K_e (contNearOpt C 0) + dist K K_e := Metric.infDist_le_infDist_add_dist
      _ ≤ Metric.hausdorffDist (contNearOpt C (γ n + β n)) (contNearOpt C 0) + e n := by
          linarith
  have hγ_lim : Tendsto γ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦
        16 * Real.sqrt N * M * (2 * ε n + δ n) + L_C * δ n) atTop
        (𝓝 (16 * Real.sqrt N * M * (2 * 0 + 0) + L_C * 0)) :=
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hε_lim).add hδ_lim)).add
        (tendsto_const_nhds.mul hδ_lim))
    simpa only [mul_zero, add_zero] using hlim
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ δ n * (L_C + 12 * Real.sqrt N * (M + γ n))) atTop
        (𝓝 (0 * (L_C + 12 * Real.sqrt N * (M + 0)))) :=
      hδ_lim.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add hγ_lim)))
    simpa only [zero_mul] using hlim
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ e n + 32 * Real.sqrt N * (M + γ n) * ε n) atTop
        (𝓝 (0 + 32 * Real.sqrt N * (M + 0) * 0)) :=
      he_lim.add ((tendsto_const_nhds.mul (tendsto_const_nhds.add hγ_lim)).mul hε_lim)
    simpa only [mul_zero, add_zero] using hlim
  have hγβ_within : Tendsto (fun n ↦ γ n + β n) atTop (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦
      add_nonneg (hγ0 n) (hβ0 n)⟩
    simpa only [add_zero] using hγ_lim.add hβ_lim
  have hrhs_lim :
      Tendsto (fun n ↦ Metric.hausdorffDist (contNearOpt C (γ n + β n)) (contNearOpt C 0) + e n)
        atTop (𝓝 0) := by
    have h1 := (tendsto_hausdorffDist_contNearOpt_zero hC).comp hγβ_within
    simpa only [Function.comp_def, add_zero] using h1.add he_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun _ ↦ Metric.hausdorffDist_nonneg) hbound

/-- Under the hypotheses of `tendsto_hausdorffDist_discNearOpt_contNearOpt_zero`, every exact
discrete optimum `K ∈ discNearOpt C (u n) (w n) 0` is uniformly close to `contNearOpt C 0`:
`sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) '' discNearOpt C (u n) (w n) 0) → 0`. -/
theorem tendsto_sSup_infDist_discNearOpt_zero [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {I : ℕ → ℕ} [∀ n, NeZero (I n)]
    {u : ∀ n, Fin (I n) → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    {w : ∀ n, Fin (I n) → ℝ} {ε : ℕ → ℝ}
    (hq : ∀ n, IsEpsilonAccurate (u n) (w n) (ε n))
    (hε_le : ∀ n, ε n ≤ 1 / (10 * Real.sqrt N))
    (hδ_le : ∀ n, dispersion (Set.range (u n)) ≤ 1 / (10 * Real.sqrt N))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hδ_lim : Tendsto (fun n ↦ dispersion (Set.range (u n))) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) ''
        discNearOpt C (u n) (w n) 0))
      atTop (𝓝 0) := by
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  let γ : ℕ → ℝ := fun n ↦
    16 * Real.sqrt N * sphereSupNorm C * (2 * ε n + dispersion (Set.range (u n))) +
      L_C * dispersion (Set.range (u n))
  have hγ0 : ∀ n, 0 ≤ γ n := fun n ↦ by
    dsimp only [γ]
    have h1 := (hq n).nonneg
    have h2 := dispersion_nonneg (Set.range_nonempty (u n))
    have h3 := sphereSupNorm_nonneg C
    positivity
  have hmain :=
    tendsto_hausdorffDist_discNearOpt_contNearOpt_zero hLC hlip hq hε_le hδ_le hε_lim hδ_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have hne : (discNearOpt C (u n) (w n) 0).Nonempty :=
      nonempty_discNearOpt C (hq n).weight_nonneg le_rfl
    have hbdd := bddAbove_infDist_image_of_isCompact (t := contNearOpt C 0)
      (isCompact_discNearOpt hC (hq n) (hε_le n) (hδ_le n) le_rfl)
    obtain ⟨K₀, hK₀⟩ := hne
    exact Metric.infDist_nonneg.trans (le_csSup hbdd ⟨K₀, hK₀, rfl⟩)
  · have hsub_d : discNearOpt C (u n) (w n) 0 ⊆ discNearOpt C (u n) (w n) (γ n) :=
      discNearOpt_mono C (u n) (w n) (hγ0 n)
    have hne0 : ((fun K ↦ Metric.infDist K (contNearOpt C 0)) ''
        discNearOpt C (u n) (w n) 0).Nonempty :=
      (nonempty_discNearOpt C (hq n).weight_nonneg le_rfl).image _
    have hbddγ := bddAbove_infDist_image_of_isCompact (t := contNearOpt C 0)
      (isCompact_discNearOpt hC (hq n) (hε_le n) (hδ_le n) (hγ0 n))
    have hsub_c : contNearOpt C 0 ⊆ discNearOpt C (u n) (w n) (γ n) :=
      contNearOpt_zero_subset_discNearOpt hLC hlip (hq n) (hε_le n) (hδ_le n)
    have h_eq :
        Metric.hausdorffDist (discNearOpt C (u n) (w n) (γ n)) (contNearOpt C 0) =
          sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) ''
            discNearOpt C (u n) (w n) (γ n)) :=
      hausdorffDist_eq_sSup_infDist_of_subset
        (isCompact_discNearOpt hC (hq n) (hε_le n) (hδ_le n) (hγ0 n))
        (isCompact_contNearOpt hC le_rfl)
        (nonempty_discNearOpt C (hq n).weight_nonneg (hγ0 n))
        (nonempty_contNearOpt hC le_rfl) hsub_c
    rw [h_eq]
    exact csSup_le_csSup hbddγ hne0 (Set.image_mono hsub_d)

/-- When the continuous problem has a unique optimal contour `contNearOpt C 0 = {K₀}`, the exact
discrete near-optimal sets `discNearOpt C (u n) (w n) 0` converge to `contNearOpt C 0` in the
Hausdorff metric. -/
theorem tendsto_hausdorffDist_discNearOpt_zero_of_unique [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {I : ℕ → ℕ} [∀ n, NeZero (I n)]
    {u : ∀ n, Fin (I n) → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    {w : ∀ n, Fin (I n) → ℝ} {ε : ℕ → ℝ}
    (hq : ∀ n, IsEpsilonAccurate (u n) (w n) (ε n))
    (hε_le : ∀ n, ε n ≤ 1 / (10 * Real.sqrt N))
    (hδ_le : ∀ n, dispersion (Set.range (u n)) ≤ 1 / (10 * Real.sqrt N))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hδ_lim : Tendsto (fun n ↦ dispersion (Set.range (u n))) atTop (𝓝 0))
    (huniq : ∃ K₀, contNearOpt C 0 = {K₀}) :
    Tendsto (fun n ↦ Metric.hausdorffDist (discNearOpt C (u n) (w n) 0) (contNearOpt C 0))
      atTop (𝓝 0) := by
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  obtain ⟨K₀, hK₀⟩ := huniq
  have h_eq : ∀ n,
      Metric.hausdorffDist (discNearOpt C (u n) (w n) 0) (contNearOpt C 0) =
        sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) ''
          discNearOpt C (u n) (w n) 0) := by
    intro n
    have hdn_cpt : IsCompact (discNearOpt C (u n) (w n) 0) :=
      isCompact_discNearOpt hC (hq n) (hε_le n) (hδ_le n) le_rfl
    have hdn_ne : (discNearOpt C (u n) (w n) 0).Nonempty :=
      nonempty_discNearOpt C (hq n).weight_nonneg le_rfl
    rw [hausdorffDist_eq_max_sSup_infDist_of_isCompact hdn_cpt (isCompact_contNearOpt hC le_rfl)
      hdn_ne (nonempty_contNearOpt hC le_rfl)]
    have hbdd := bddAbove_infDist_image_of_isCompact (t := contNearOpt C 0) hdn_cpt
    have hsecond :
        sSup ((fun K ↦ Metric.infDist K (discNearOpt C (u n) (w n) 0)) '' contNearOpt C 0) ≤
          sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) ''
            discNearOpt C (u n) (w n) 0) := by
      conv_lhs => rw [hK₀]
      rw [Set.image_singleton, csSup_singleton]
      obtain ⟨K₁, hK₁⟩ := hdn_ne
      calc
        Metric.infDist K₀ (discNearOpt C (u n) (w n) 0)
          ≤ dist K₀ K₁ := Metric.infDist_le_dist_of_mem hK₁
        _ = dist K₁ K₀ := dist_comm K₀ K₁
        _ = Metric.infDist K₁ {K₀} := Metric.infDist_singleton.symm
        _ = Metric.infDist K₁ (contNearOpt C 0) := by rw [hK₀]
        _ ≤ sSup ((fun K ↦ Metric.infDist K (contNearOpt C 0)) ''
              discNearOpt C (u n) (w n) 0) := le_csSup hbdd ⟨K₁, hK₁, rfl⟩
    exact max_eq_left hsecond
  simp_rw [h_eq]
  exact tendsto_sSup_infDist_discNearOpt_zero hLC hlip hq hε_le hδ_le hε_lim hδ_lim

end HausdorffConvergenceMain

end Papers.arxiv_2308_01753

end
