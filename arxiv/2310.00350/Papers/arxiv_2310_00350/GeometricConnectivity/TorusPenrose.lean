module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.GeometricConnectivity.ComponentMoments

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Small-Diameter Component Bound on $\mathbb{T}^d$ ($d \ge 2$) via Bivariate Mecke

This module establishes the Step 2 bivariate Slivnyak–Mecke probability bound needed for the
supercritical connectivity threshold (Theorem 6.1, `thm:rg_conn`, $G(n, r)$ 1-branch) on the flat
torus $\mathbb{T}^d$ in all dimensions $d \ge 2$.

If a connected component $C$ of `gilbertConfigGraph r ω` has cardinality at least $2$ and diameter
at most $R_0 r$, then any pair $(x, y)$ of points in $C$ attaining the diameter $D = d(x, y)$ has
no other point of $\omega$ in the empty zone
$$(B_r(x) \cup B_r(y)) \setminus (B_D(x) \cap B_D(y)).$$
Splitting the bivariate Mecke integral at $D = \delta_0 r$ and applying
`crescent_volume_lower_bound` for $0 < D \le \delta_0 r$ and
`diameter_endpoint_empty_volume_lower_bound` for $\delta_0 r < D \le R_0 r$ yields an upper bound
that vanishes whenever $\Lambda_n = n \omega_d r_n^d = \log n + w(n)$ with $w(n) \to \infty$.

## Main declarations

- `Papers.arxiv_2310_00350.smallDiamEvent`: existence of diameter-endpoint pairs $(x, y)$ with
  distance $\le R_0 r$ and vacant endpoint zone.
- `Papers.arxiv_2310_00350.measurableSet_smallDiamEvent`: Borel measurability of
  `smallDiamEvent`.
- `Papers.arxiv_2310_00350.prob_smallDiamEvent_le`: bivariate Slivnyak–Mecke upper bound on
  the probability of `smallDiamEvent` for $d \ge 2$ and $R_0 > 0$.
- `Papers.arxiv_2310_00350.exists_smallDiamEvent_of_small_component`: deterministic implication
  from a component of size $\ge 2$ and diameter $\le R_0 r$ to `smallDiamEvent`.

## Source correspondence

- `main.tex` Section 6.1 (`thm:rg_conn`, lines 479–485): small-diameter component exclusion step
  for $G(n, r)$ on $\mathbb{T}^d$ ($d \ge 2$).

## Formalization Notes

- Requires $d \ge 2$; see `Papers.arxiv_2310_00350.GeometricConnectivity.DimOneDisproof` for the
  $d = 1$ counterexample.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Step 2: Small-diameter components via bivariate Mecke -/

section SmallDiameter

private noncomputable def endpointEmptyZone {d : ℕ} (r : ℝ) (x y : FlatTorus d) :
    Set (FlatTorus d) :=
  (Metric.closedBall x r ∪ Metric.closedBall y r) \
    (Metric.closedBall x (dist x y) ∩ Metric.closedBall y (dist x y))

/-- Event that the configuration `ω` contains two distinct points `x, y` at distance at most
`R₀ * r` whose endpoint empty zone `(B_r(x) ∪ B_r(y)) \ (B_{d(x,y)}(x) ∩ B_{d(x,y)}(y))` contains
no other point of `ω`. -/
def smallDiamEvent {d : ℕ} (r R₀ : ℝ) (ω : PointConfig (FlatTorus d)) : Prop :=
  ∃ x ∈ ω.pts, ∃ y ∈ ω.pts, x ≠ y ∧ dist x y ≤ R₀ * r ∧
    (ω.eraseSet {x, y}).pts ∩ endpointEmptyZone r x y = ∅

/-- Measurability of the small-diameter component event `smallDiamEvent r R₀`. -/
theorem measurableSet_smallDiamEvent {d : ℕ} (r R₀ : ℝ) :
    MeasurableSet {ω : PointConfig (FlatTorus d) | smallDiamEvent r R₀ ω} := by
  refine measurableSet_of_finGraphInvariant_torus fun m ↦ ?_
  let A : Set (Fin m → FlatTorus d) :=
    ⋃ i : Fin m, ⋃ j : Fin m, ⋃ _ : i ≠ j,
      {x | dist (x i) (x j) ≤ R₀ * r} ∩
      ⋂ l : Fin m, ⋂ _ : l ≠ i, ⋂ _ : l ≠ j,
        {x | (r < dist (x l) (x i) ∧ r < dist (x l) (x j)) ∨
          (dist (x l) (x i) ≤ dist (x i) (x j) ∧ dist (x l) (x j) ≤ dist (x i) (x j))}
  have hAm : MeasurableSet A := by
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ ?_
    have hdist (a b : Fin m) : Measurable fun x : Fin m → FlatTorus d ↦ dist (x a) (x b) :=
      ((continuous_apply a).dist (continuous_apply b)).measurable
    refine (measurableSet_le (hdist i j) measurable_const).inter ?_
    refine MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact ((measurableSet_lt measurable_const (hdist l i)).inter
        (measurableSet_lt measurable_const (hdist l j))).union
      ((measurableSet_le (hdist l i) (hdist i j)).inter
        (measurableSet_le (hdist l j) (hdist i j)))
  refine ⟨A, hAm, fun ω x _ hinj hrange ↦ ?_⟩
  simp only [smallDiamEvent, A, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨u, huω, v, hvω, huv, hdist_uv, hvoid⟩
    rcases hrange.symm ▸ huω with ⟨i, rfl⟩
    rcases hrange.symm ▸ hvω with ⟨j, rfl⟩
    refine ⟨i, j, fun hij ↦ huv (congrArg x hij), hdist_uv, fun l hli hlj ↦ ?_⟩
    have hnot : x l ∉ endpointEmptyZone r (x i) (x j) := by
      intro hmem
      have hmem' : x l ∈ (ω.eraseSet {x i, x j}).pts ∩ endpointEmptyZone r (x i) (x j) := by
        refine ⟨?_, hmem⟩
        rw [PointConfig.pts_eraseSet]
        exact ⟨hrange ▸ mem_range_self l, by
          simp only [mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨fun h ↦ hli (hinj h), fun h ↦ hlj (hinj h)⟩⟩
      rw [hvoid] at hmem'; exact hmem'
    simp only [endpointEmptyZone, Set.mem_sdiff, mem_union, mem_inter_iff,
      Metric.mem_closedBall] at hnot
    by_cases hball : dist (x l) (x i) ≤ r ∨ dist (x l) (x j) ≤ r
    · exact Or.inr (by tauto)
    · push Not at hball; exact Or.inl hball
  · rintro ⟨i, j, hij, hdist_ij, hall⟩
    refine ⟨x i, hrange ▸ mem_range_self i, x j, hrange ▸ mem_range_self j,
      fun h ↦ hij (hinj h), hdist_ij, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_er, hzE⟩
    rw [PointConfig.pts_eraseSet] at hz_er
    rcases hrange.symm ▸ hz_er.1 with ⟨l, rfl⟩
    have hli : l ≠ i := fun h ↦ hz_er.2 (by simp [h])
    have hlj : l ≠ j := fun h ↦ hz_er.2 (by simp [h])
    simp only [endpointEmptyZone, Set.mem_sdiff, mem_union, mem_inter_iff,
      Metric.mem_closedBall] at hzE
    rcases hall l hli hlj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hzE.1 with h | h <;> linarith
    · exact hzE.2 ⟨h1, h2⟩

private lemma flatTorusHaarMeasure_endpointEmptyZone {d : ℕ} (x₀ : FlatTorus d) {r R₀ : ℝ}
    (hr : 0 < r) (hR₀r : (R₀ + 1) * r < 1 / 2) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z‖ ≤ R₀ * r) :
    flatTorusHaarMeasure d (endpointEmptyZone r x₀ (x₀ + flatTorusQuotient d z)) =
      volume ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r) \
        (Metric.closedBall 0 ‖z‖ ∩ Metric.closedBall z ‖z‖)) := by
  let E_euc : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r) \
      (Metric.closedBall 0 ‖z‖ ∩ Metric.closedBall z ‖z‖)
  have hE_meas : MeasurableSet E_euc :=
    (measurableSet_closedBall.union measurableSet_closedBall).diff
      (measurableSet_closedBall.inter measurableSet_closedBall)
  have hB_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right]
    rcases hw with hw0 | hwz
    · have h1 : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw0
      have hR₀0 : 0 ≤ R₀ * r := (norm_nonneg z).trans hz
      linarith
    · have h1 : ‖w - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hwz
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
      linarith
  have hdist_z0 : dist x₀ (x₀ + flatTorusQuotient d z) = ‖z‖ := by
    have h1 : dist x₀ (x₀ + flatTorusQuotient d z) =
        dist (flatTorusQuotient d 0) (flatTorusQuotient d z) := by
      rw [map_zero, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]; simp
    rw [h1, dist_flatTorusQuotient_eq_of_dist_le_half (by
      rw [dist_zero_left]; linarith)]
    exact dist_zero_left z
  have hdist_eq_0 (w : EuclideanSpace ℝ (Fin d))
      (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r) :
      dist (x₀ + flatTorusQuotient d w) x₀ = dist w 0 := by
    have h1 : dist (x₀ + flatTorusQuotient d w) x₀ =
        dist (flatTorusQuotient d w) (flatTorusQuotient d 0) := by
      rw [map_zero, dist_eq_norm, dist_eq_norm, sub_zero, add_sub_cancel_left]
    rw [h1, dist_flatTorusQuotient_eq_of_dist_le_half]
    have hlt := Metric.mem_ball.mp (hB_sub hw); linarith
  have hdist_eq_z (w : EuclideanSpace ℝ (Fin d))
      (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r) :
      dist (x₀ + flatTorusQuotient d w) (x₀ + flatTorusQuotient d z) = dist w z := by
    rw [dist_add_left, dist_flatTorusQuotient_eq_of_dist_le_half]
    rcases hw with hw0 | hwz
    · have h1 : dist w 0 ≤ r := Metric.mem_closedBall.mp hw0
      calc dist w z ≤ dist w 0 + dist 0 z := dist_triangle w 0 z
        _ ≤ r + R₀ * r := by rw [dist_zero_left]; linarith
        _ ≤ 1 / 2 := by linarith
    · have h1 : dist w z ≤ r := Metric.mem_closedBall.mp hwz
      have hR₀0 : 0 ≤ R₀ * r := (norm_nonneg z).trans hz
      linarith
  have himg : (x₀ + ·) '' (flatTorusQuotient d '' E_euc) =
      endpointEmptyZone r x₀ (x₀ + flatTorusQuotient d z) := by
    ext u
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨w, ⟨hwB, hwL⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rcases hwB with hw0 | hwz
        · exact Or.inl (Metric.mem_closedBall.mpr
            (by rw [hdist_eq_0 w (Or.inl hw0)]; exact Metric.mem_closedBall.mp hw0))
        · exact Or.inr (Metric.mem_closedBall.mpr
            (by rw [hdist_eq_z w (Or.inr hwz)]; exact Metric.mem_closedBall.mp hwz))
      · rintro ⟨hu0, huz⟩
        apply hwL
        rw [hdist_z0] at hu0 huz
        exact ⟨Metric.mem_closedBall.mpr
            (by rw [← hdist_eq_0 w hwB]; exact Metric.mem_closedBall.mp hu0),
          Metric.mem_closedBall.mpr
            (by rw [← hdist_eq_z w hwB]; exact Metric.mem_closedBall.mp huz)⟩
    · rintro ⟨huB, huL⟩
      have hball_img : (x₀ + ·) '' (flatTorusQuotient d ''
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r)) =
          Metric.closedBall x₀ r ∪ Metric.closedBall (x₀ + flatTorusQuotient d z) r := by
        rw [image_union, image_union, image_flatTorusQuotient_closedBall,
          image_flatTorusQuotient_closedBall, map_zero]
        congr 1
        · ext v; simp only [mem_image, Metric.mem_closedBall]
          refine ⟨fun ⟨a, ha, hav⟩ ↦ by rw [← hav]; simpa [dist_eq_norm] using ha,
            fun hv ↦ ⟨-x₀ + v, ?_, add_neg_cancel_left x₀ v⟩⟩
          simpa [dist_eq_norm, sub_eq_add_neg, add_comm] using hv
        · ext v; simp only [mem_image, Metric.mem_closedBall]
          refine ⟨fun ⟨a, ha, hav⟩ ↦ by rw [← hav, dist_add_left]; exact ha,
            fun hv ↦ ⟨-x₀ + v, ?_, add_neg_cancel_left x₀ v⟩⟩
          have : dist (-x₀ + v) (flatTorusQuotient d z) = dist v (x₀ + flatTorusQuotient d z) := by
            rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
          rwa [this]
      rcases hball_img.symm ▸ huB with ⟨_, ⟨w, hwB, rfl⟩, rfl⟩
      refine ⟨w, ⟨hwB, ?_⟩, rfl⟩
      rintro ⟨hw0, hwz⟩
      apply huL
      rw [hdist_z0]
      exact ⟨Metric.mem_closedBall.mpr
          (by rw [hdist_eq_0 w hwB]; exact Metric.mem_closedBall.mp hw0),
        Metric.mem_closedBall.mpr
          (by rw [hdist_eq_z w hwB]; exact Metric.mem_closedBall.mp hwz)⟩
  rw [← himg, flatTorusHaarMeasure_image_add_left,
    flatTorusHaarMeasure_image_flatTorusQuotient hE_meas (Set.sdiff_subset.trans hB_sub)]

/-- Bivariate Slivnyak–Mecke upper bound for the small-diameter component event
`smallDiamEvent r R₀` on `FlatTorus d` (`2 ≤ d`, `0 < R₀`). -/
theorem prob_smallDiamEvent_le {d : ℕ} (hd : 2 ≤ d) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (C₁ η : ℝ), 0 < C₁ ∧ 0 < η ∧ ∀ {n : ℝ≥0} {r : ℝ}, 0 < r → (R₀ + 1) * r < 1 / 2 →
      1 ≤ (n : ℝ) * unitBallVolume d * r ^ d →
      (poissonConfigMeasure n (flatTorusHaarMeasure d))
          {ω | smallDiamEvent r R₀ ω} ≤
        ENNReal.ofReal (C₁ * (n : ℝ) * Real.exp (-((n : ℝ) * unitBallVolume d * r ^ d)) +
          R₀ ^ d * (n : ℝ) * ((n : ℝ) * unitBallVolume d * r ^ d) *
            Real.exp (-((1 + 2 * η) * ((n : ℝ) * unitBallVolume d * r ^ d)))) := by
  have hd1 : 1 ≤ d := by omega
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hcc_pos : 0 < crescentConst d := crescentConst_pos d
  set δ₀ : ℝ := min 1 (crescentConst d / (2 * unitBallVolume d))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_bound : δ₀ ^ (d - 1) * unitBallVolume d ≤ crescentConst d / 2 := by
    have hpow : δ₀ ^ (d - 1) ≤ δ₀ := by
      have h1 := pow_le_pow_of_le_one hδ₀_pos.le hδ₀_le1 (show 1 ≤ d - 1 by omega)
      simpa using h1
    calc δ₀ ^ (d - 1) * unitBallVolume d
        ≤ δ₀ * unitBallVolume d := mul_le_mul_of_nonneg_right hpow hω_pos.le
      _ ≤ (crescentConst d / (2 * unitBallVolume d)) * unitBallVolume d :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hω_pos.le
      _ = crescentConst d / 2 := by field_simp [hω_pos.ne']
  obtain ⟨η, hη_pos, hη_lb⟩ := diameter_endpoint_empty_volume_lower_bound hd hδ₀_pos hR₀
  set c_cr : ℝ := crescentConst d / (2 * unitBallVolume d)
  have hc_cr_pos : 0 < c_cr := by positivity
  set C₁ : ℝ := (2 * (d : ℝ) / c_cr) ^ d / unitBallVolume d
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, η, hC₁_pos, hη_pos, fun {n} {r} hr hR₀r hΛ ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  set P := poissonConfigMeasure n (flatTorusHaarMeasure d)
  set Λ : ℝ := (n : ℝ) * unitBallVolume d * r ^ d
  have hΛ_pos : 0 < Λ := by linarith
  let E_base : Set (Fin 2 → FlatTorus d) :=
    {x | 0 < dist (x 0) (x 1) ∧ dist (x 0) (x 1) ≤ R₀ * r}
  have hEbase_m : MeasurableSet E_base :=
    (measurableSet_lt measurable_const (((continuous_apply 0).dist (continuous_apply 1)).measurable)
      ).inter (measurableSet_le (((continuous_apply 0).dist (continuous_apply 1)).measurable)
      measurable_const)
  let A_zone : Set ((Fin 2 → FlatTorus d) × FlatTorus d) :=
    ({q | dist q.2 (q.1 0) ≤ r} ∪ {q | dist q.2 (q.1 1) ≤ r}) \
      ({q | dist q.2 (q.1 0) ≤ dist (q.1 0) (q.1 1)} ∩
        {q | dist q.2 (q.1 1) ≤ dist (q.1 0) (q.1 1)})
  have hAzone_m : MeasurableSet A_zone := by
    have hd0 : Measurable fun q : (Fin 2 → FlatTorus d) × FlatTorus d ↦ dist q.2 (q.1 0) :=
      (continuous_snd.dist ((continuous_apply 0).comp continuous_fst)).measurable
    have hd1' : Measurable fun q : (Fin 2 → FlatTorus d) × FlatTorus d ↦ dist q.2 (q.1 1) :=
      (continuous_snd.dist ((continuous_apply 1).comp continuous_fst)).measurable
    have hd01 : Measurable fun q : (Fin 2 → FlatTorus d) × FlatTorus d ↦ dist (q.1 0) (q.1 1) :=
      (((continuous_apply 0).comp continuous_fst).dist
        ((continuous_apply 1).comp continuous_fst)).measurable
    exact ((measurableSet_le hd0 measurable_const).union
      (measurableSet_le hd1' measurable_const)).diff
      ((measurableSet_le hd0 hd01).inter (measurableSet_le hd1' hd01))
  let Φ : (Fin 2 → FlatTorus d) × PointConfig (FlatTorus d) → ℝ≥0∞ :=
    fun p ↦ ∑' y : ↑(p.2.pts ∩ univ),
      A_zone.indicator (1 : ((Fin 2 → FlatTorus d) × FlatTorus d) → ℝ≥0∞) (p.1, y.1)
  have hΦ_m : Measurable Φ :=
    measurable_tsum_window_prod isCompact_univ.isBounded MeasurableSet.univ
      (measurable_one.indicator hAzone_m)
  let E_void : Set ((Fin 2 → FlatTorus d) × PointConfig (FlatTorus d)) :=
    {p | p.2.pts ∩ endpointEmptyZone r (p.1 0) (p.1 1) = ∅}
  have hEvoid_m : MeasurableSet E_void := by
    have heq : E_void = Φ ⁻¹' {0} := by
      ext ⟨x, ω⟩
      simp only [E_void, Φ, mem_ofPred_eq, mem_preimage, mem_singleton_iff, tsum_eq_zero_iff,
        Set.eq_empty_iff_forall_notMem, mem_inter_iff, not_and]
      constructor
      · intro h ⟨y, hy⟩
        have hynot : (x, y) ∉ A_zone := fun hmem ↦ h y hy.1 hmem
        exact indicator_of_notMem hynot (1 : ((Fin 2 → FlatTorus d) × FlatTorus d) → ℝ≥0∞)
      · intro h y hyω hyE
        have h1 := h ⟨y, hyω, mem_univ y⟩
        have hmem : (x, y) ∈ A_zone := hyE
        rw [indicator_of_mem hmem, Pi.one_apply] at h1
        exact one_ne_zero h1
    rw [heq]; exact hΦ_m (measurableSet_singleton 0)
  let F : (Fin 2 → FlatTorus d) × PointConfig (FlatTorus d) → ℝ≥0∞ :=
    ((E_base ×ˢ univ) ∩ E_void).indicator 1
  have hF_m : Measurable F :=
    measurable_one.indicator ((hEbase_m.prod MeasurableSet.univ).inter hEvoid_m)
  have hmarkov : P {ω | smallDiamEvent r R₀ ω} ≤
      ∫⁻ ω, (∑' t : distinctTuples 2 ω.pts, F (t.1, ω.eraseSet (range t.1))) ∂P := by
    rw [← one_mul (P {ω | smallDiamEvent r R₀ ω}),
      ← setLIntegral_const {ω | smallDiamEvent r R₀ ω} (1 : ℝ≥0∞)]
    refine (setLIntegral_mono' (measurableSet_smallDiamEvent r R₀) fun ω hω ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rcases hω with ⟨u, huω, v, hvω, huv, hdist, hvoid⟩
    let t : Fin 2 → FlatTorus d := ![u, v]
    have ht_inj : Injective t := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij huv
      · exact absurd hij.symm huv
      · rfl
    have ht_range : range t = {u, v} := by
      ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff, t]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all,
        fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
    have ht_mem : t ∈ distinctTuples 2 ω.pts :=
      mem_distinctTuples_iff.mpr ⟨ht_inj, by rw [ht_range]; exact pair_subset huω hvω⟩
    have hF_mem : (t, ω.eraseSet (range t)) ∈ (E_base ×ˢ univ) ∩ E_void := by
      refine ⟨⟨⟨dist_pos.mpr huv, hdist⟩, mem_univ _⟩, ?_⟩
      simpa [E_void, ht_range, t] using hvoid
    have hF_one : F (t, ω.eraseSet (range t)) = 1 := by
      dsimp only [F]
      rw [indicator_of_mem hF_mem, Pi.one_apply]
    rw [← hF_one]
    exact le_tsum (f := fun s : distinctTuples 2 ω.pts ↦ F (s.1, ω.eraseSet (range s.1)))
      ⟨t, ht_mem⟩
  have hmecke :
      ∫⁻ ω, (∑' t : distinctTuples 2 ω.pts, F (t.1, ω.eraseSet (range t.1))) ∂P =
        (n : ℝ≥0∞) ^ 2 * ∫⁻ x : Fin 2 → FlatTorus d, ∫⁻ ω, F (x, ω) ∂P
          ∂Measure.pi (fun _ : Fin 2 ↦ flatTorusHaarMeasure d) :=
    lintegral_tsum_distinctTuples_poissonConfigMeasure n (flatTorusHaarMeasure d) 2 hF_m
  have hinner (x : Fin 2 → FlatTorus d) :
      ∫⁻ ω, F (x, ω) ∂P = E_base.indicator
        (fun x ↦ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (endpointEmptyZone r (x 0) (x 1))) : ℝ≥0∞)) x := by
    by_cases hx : x ∈ E_base
    · rw [indicator_of_mem hx]
      have hW_m : MeasurableSet (endpointEmptyZone r (x 0) (x 1)) :=
        (measurableSet_closedBall.union measurableSet_closedBall).diff
          (measurableSet_closedBall.inter measurableSet_closedBall)
      have hslice : (fun ω : PointConfig (FlatTorus d) ↦ F (x, ω)) =
          {ω : PointConfig (FlatTorus d) |
            ω.pts ∩ endpointEmptyZone r (x 0) (x 1) = ∅}.indicator 1 := by
        funext ω
        dsimp only [F]
        by_cases hω : ω.pts ∩ endpointEmptyZone r (x 0) (x 1) = ∅
        · rw [indicator_of_mem (⟨⟨hx, mem_univ _⟩, hω⟩ : (x, ω) ∈ (E_base ×ˢ univ) ∩ E_void),
            indicator_of_mem hω]
          rfl
        · rw [indicator_of_notMem (fun h : (x, ω) ∈ (E_base ×ˢ univ) ∩ E_void ↦ hω h.2),
            indicator_of_notMem hω]
      rw [hslice, lintegral_indicator_one (measurableSet_pts_inter_eq_empty hW_m),
        poissonConfigMeasure_inter_eq_empty n (flatTorusHaarMeasure d) hW_m]
    · rw [indicator_of_notMem hx]
      simp_rw [show ∀ ω, F (x, ω) = 0 from fun ω ↦
        indicator_of_notMem (fun h : (x, ω) ∈ (E_base ×ˢ univ) ∩ E_void ↦ hx h.1.1) _]
      rw [lintegral_zero]
  simp_rw [hinner] at hmecke
  let A_zone2 : Set ((FlatTorus d × FlatTorus d) × FlatTorus d) :=
    ({q | dist q.2 q.1.1 ≤ r} ∪ {q | dist q.2 q.1.2 ≤ r}) \
      ({q | dist q.2 q.1.1 ≤ dist q.1.1 q.1.2} ∩ {q | dist q.2 q.1.2 ≤ dist q.1.1 q.1.2})
  have hAzone2_m : MeasurableSet A_zone2 := by
    have ha : Measurable fun q : (FlatTorus d × FlatTorus d) × FlatTorus d ↦ dist q.2 q.1.1 :=
      (continuous_snd.dist (continuous_fst.comp continuous_fst)).measurable
    have hb : Measurable fun q : (FlatTorus d × FlatTorus d) × FlatTorus d ↦ dist q.2 q.1.2 :=
      (continuous_snd.dist (continuous_snd.comp continuous_fst)).measurable
    have hab : Measurable fun q : (FlatTorus d × FlatTorus d) × FlatTorus d ↦ dist q.1.1 q.1.2 :=
      ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst)).measurable
    exact ((measurableSet_le ha measurable_const).union (measurableSet_le hb measurable_const)).diff
      ((measurableSet_le ha hab).inter (measurableSet_le hb hab))
  have hvol_m : Measurable fun p : FlatTorus d × FlatTorus d ↦
      flatTorusHaarMeasure d (endpointEmptyZone r p.1 p.2) := by
    have heq : (fun p : FlatTorus d × FlatTorus d ↦
        flatTorusHaarMeasure d (endpointEmptyZone r p.1 p.2)) =
        fun p ↦ ∫⁻ w, A_zone2.indicator 1 (p, w) ∂flatTorusHaarMeasure d := by
      funext p
      have hslice : (fun w : FlatTorus d ↦ A_zone2.indicator
          (1 : ((FlatTorus d × FlatTorus d) × FlatTorus d) → ℝ≥0∞) (p, w)) =
          (endpointEmptyZone r p.1 p.2).indicator 1 := by
        funext w
        by_cases hw : w ∈ endpointEmptyZone r p.1 p.2
        · rw [indicator_of_mem (show (p, w) ∈ A_zone2 from hw), indicator_of_mem hw]; rfl
        · rw [indicator_of_notMem (show (p, w) ∉ A_zone2 from hw), indicator_of_notMem hw]
      have hEm : MeasurableSet (endpointEmptyZone r p.1 p.2) :=
        (measurableSet_closedBall.union measurableSet_closedBall).diff
          (measurableSet_closedBall.inter measurableSet_closedBall)
      rw [hslice, lintegral_indicator_one hEm]
    rw [heq]; exact (measurable_one.indicator hAzone2_m).lintegral_prod_right'
  let E_base2 : Set (FlatTorus d × FlatTorus d) :=
    {p | 0 < dist p.1 p.2 ∧ dist p.1 p.2 ≤ R₀ * r}
  have hEbase2_m : MeasurableSet E_base2 :=
    (measurableSet_lt measurable_const (continuous_fst.dist continuous_snd).measurable).inter
      (measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const)
  let g_pair : FlatTorus d × FlatTorus d → ℝ≥0∞ :=
    E_base2.indicator fun p ↦ (ENNReal.expNeg
      ((n : ℝ≥0∞) * flatTorusHaarMeasure d (endpointEmptyZone r p.1 p.2)) : ℝ≥0∞)
  have hg_pair_m : Measurable g_pair :=
    ((measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp
      (measurable_const.mul hvol_m)).indicator hEbase2_m
  have houter_split : ∫⁻ x : Fin 2 → FlatTorus d,
      E_base.indicator (fun x ↦ (ENNReal.expNeg
        ((n : ℝ≥0∞) * flatTorusHaarMeasure d (endpointEmptyZone r (x 0) (x 1))) : ℝ≥0∞)) x
      ∂Measure.pi (fun _ : Fin 2 ↦ flatTorusHaarMeasure d) =
      ∫⁻ x₀ : FlatTorus d, ∫⁻ y : FlatTorus d, g_pair (x₀, y) ∂flatTorusHaarMeasure d
        ∂flatTorusHaarMeasure d := by
    let e2 := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ FlatTorus d)
    have hmp2 : MeasurePreserving e2.symm
        ((flatTorusHaarMeasure d).prod (flatTorusHaarMeasure d))
        (Measure.pi fun _ : Fin 2 ↦ flatTorusHaarMeasure d) :=
      (MeasureTheory.measurePreserving_piFinTwo
        (fun _ : Fin 2 ↦ flatTorusHaarMeasure d)).symm e2
    rw [← hmp2.lintegral_comp_emb e2.symm.measurableEmbedding]
    have hcomp : (fun p : FlatTorus d × FlatTorus d ↦
        E_base.indicator (fun x ↦ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (endpointEmptyZone r (x 0) (x 1))) : ℝ≥0∞))
          (e2.symm p)) = g_pair := by
      funext ⟨x₀, y⟩
      have h0 : e2.symm (x₀, y) 0 = x₀ := rfl
      have h1 : e2.symm (x₀, y) 1 = y := rfl
      by_cases h : (x₀, y) ∈ E_base2
      · have h' : e2.symm (x₀, y) ∈ E_base := by simpa [E_base, E_base2, h0, h1] using h
        dsimp only [g_pair]
        rw [indicator_of_mem h', indicator_of_mem h, h0, h1]
      · have h' : e2.symm (x₀, y) ∉ E_base := by simpa [E_base, E_base2, h0, h1] using h
        dsimp only [g_pair]
        rw [indicator_of_notMem h', indicator_of_notMem h]
    rw [hcomp, MeasureTheory.lintegral_prod _ hg_pair_m.aemeasurable]
  set α_cr : ℝ := c_cr * Λ / r
  have hα_cr_pos : 0 < α_cr := by positivity
  have hslice_bound (x₀ : FlatTorus d) :
      ∫⁻ y : FlatTorus d, g_pair (x₀, y) ∂flatTorusHaarMeasure d ≤
        ENNReal.ofReal (Real.exp (-Λ) * (2 * (d : ℝ) / α_cr) ^ d) +
          ENNReal.ofReal ((R₀ * r) ^ d * unitBallVolume d * Real.exp (-((1 + 2 * η) * Λ))) := by
    have hrest : ∫⁻ y : FlatTorus d, g_pair (x₀, y) ∂flatTorusHaarMeasure d =
        ∫⁻ y in Metric.closedBall x₀ (R₀ * r), g_pair (x₀, y) ∂flatTorusHaarMeasure d := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Metric.closedBall x₀ (R₀ * r)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have hnot : (x₀, y) ∉ E_base2 := fun h ↦ hy (Metric.mem_closedBall.mpr (by
          rw [dist_comm]; exact h.2))
        dsimp only [g_pair]
        rw [indicator_of_notMem hnot]
    have hg_x₀_m : Measurable fun y : FlatTorus d ↦ g_pair (x₀, y) :=
      hg_pair_m.comp (measurable_const.prodMk measurable_id)
    rw [hrest, lintegral_flatTorus_closedBall_eq x₀ (by linarith : R₀ * r < 1 / 2) hg_x₀_m]
    let h₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (Real.exp (-Λ)) * ENNReal.ofReal (Real.exp (-α_cr * ‖z‖))
    let h₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ * r)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-((1 + 2 * η) * Λ))))
    have hh₁_m : Measurable h₁ :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_norm.measurable)))
    have hpt : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ * r),
        g_pair (x₀, x₀ + flatTorusQuotient d z) ≤ h₁ z + h₂ z := by
      intro z hz
      have hz_le : ‖z‖ ≤ R₀ * r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hdist_z : dist x₀ (x₀ + flatTorusQuotient d z) = ‖z‖ := by
        have h1 : dist x₀ (x₀ + flatTorusQuotient d z) =
            dist (flatTorusQuotient d 0) (flatTorusQuotient d z) := by
          rw [map_zero, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]; simp
        rw [h1, dist_flatTorusQuotient_eq_of_dist_le_half (by rw [dist_zero_left]; linarith)]
        exact dist_zero_left z
      by_cases hz0 : ‖z‖ = 0
      · have hnot : (x₀, x₀ + flatTorusQuotient d z) ∉ E_base2 := fun h ↦ by
          linarith [h.1, hdist_z]
        dsimp only [g_pair]; rw [indicator_of_notMem hnot]; exact zero_le
      · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
        have hmem : (x₀, x₀ + flatTorusQuotient d z) ∈ E_base2 :=
          ⟨by linarith [hdist_z], by linarith [hdist_z]⟩
        dsimp only [g_pair]
        rw [indicator_of_mem hmem, flatTorusHaarMeasure_endpointEmptyZone x₀ hr hR₀r hz_le]
        let U : Set (EuclideanSpace ℝ (Fin d)) :=
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪ Metric.closedBall z r
        let L : Set (EuclideanSpace ℝ (Fin d)) :=
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖z‖ ∩ Metric.closedBall z ‖z‖
        by_cases hsmall : ‖z‖ ≤ δ₀ * r
        · have hzr : ‖z‖ ≤ r := hsmall.trans (by nlinarith)
          have hU_eq : U = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪
              (Metric.closedBall z r \ Metric.closedBall 0 r) := by
            ext w; by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r <;>
              simp [U, hw]
          have hU_lb : ENNReal.ofReal (r ^ d * unitBallVolume d +
              crescentConst d * r ^ (d - 1) * ‖z‖) ≤ volume U := by
            rw [hU_eq, measure_union disjoint_sdiff_self_right
              (measurableSet_closedBall.diff measurableSet_closedBall),
              volume_closedBall_eq_unitBallVolume _ hr.le]
            have hcr := crescent_volume_lower_bound hd1 hr z
            rw [min_eq_right hzr] at hcr
            rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg hr.le d) (unitBallVolume_nonneg d))
              (by positivity)]
            gcongr
          have hL_ub : volume L ≤ ENNReal.ofReal ((crescentConst d / 2) * r ^ (d - 1) * ‖z‖) := by
            have hsub : L ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖z‖ :=
              inter_subset_left
            have hpow : ‖z‖ ^ d ≤ δ₀ ^ (d - 1) * r ^ (d - 1) * ‖z‖ := by
              have h1 : ‖z‖ ^ d = ‖z‖ ^ (d - 1) * ‖z‖ := by
                rw [← pow_succ, Nat.sub_add_cancel hd1]
              rw [h1, ← mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg z) hsmall (d - 1)) (norm_nonneg z)
            have hreal : ‖z‖ ^ d * unitBallVolume d ≤
                (crescentConst d / 2) * r ^ (d - 1) * ‖z‖ := by
              calc ‖z‖ ^ d * unitBallVolume d
                  ≤ (δ₀ ^ (d - 1) * r ^ (d - 1) * ‖z‖) * unitBallVolume d :=
                      mul_le_mul_of_nonneg_right hpow hω_pos.le
                _ = (δ₀ ^ (d - 1) * unitBallVolume d) * (r ^ (d - 1) * ‖z‖) := by ring
                _ ≤ (crescentConst d / 2) * (r ^ (d - 1) * ‖z‖) :=
                      mul_le_mul_of_nonneg_right hδ₀_bound (by positivity)
                _ = (crescentConst d / 2) * r ^ (d - 1) * ‖z‖ := by ring
            exact (measure_mono hsub).trans ((volume_closedBall_eq_unitBallVolume _
              (norm_nonneg z)).le.trans (ENNReal.ofReal_le_ofReal hreal))
          have hL_fin : volume L ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono inter_subset_left) measure_closedBall_lt_top).ne
          have hdiff_lb : ENNReal.ofReal (r ^ d * unitBallVolume d +
              (crescentConst d / 2) * r ^ (d - 1) * ‖z‖) ≤ volume (U \ L) := by
            have h1 : ENNReal.ofReal (r ^ d * unitBallVolume d +
                (crescentConst d / 2) * r ^ (d - 1) * ‖z‖) + volume L ≤
                volume (U \ L) + volume L := by
              calc _ ≤ ENNReal.ofReal (r ^ d * unitBallVolume d +
                        (crescentConst d / 2) * r ^ (d - 1) * ‖z‖) +
                        ENNReal.ofReal ((crescentConst d / 2) * r ^ (d - 1) * ‖z‖) := by
                      gcongr
                _ = ENNReal.ofReal (r ^ d * unitBallVolume d +
                        crescentConst d * r ^ (d - 1) * ‖z‖) := by
                      rw [← ENNReal.ofReal_add (add_nonneg
                        (mul_nonneg (pow_nonneg hr.le d) (unitBallVolume_nonneg d)) (by positivity))
                        (by positivity)]
                      congr 1; ring
                _ ≤ volume U := hU_lb
                _ ≤ volume (U \ L ∪ L) := measure_mono (Set.subset_sdiff_union U L)
                _ ≤ volume (U \ L) + volume L := measure_union_le _ _
            exact (ENNReal.add_le_add_iff_right hL_fin).mp h1
          have hmul_lb : ENNReal.ofReal (Λ + α_cr * ‖z‖) ≤ (n : ℝ≥0∞) * volume (U \ L) := by
            have h1 := mul_le_mul_right hdiff_lb (n : ℝ≥0∞)
            refine le_trans (le_of_eq ?_) h1
            rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg n)]
            congr 1
            have hr_pow : r ^ d = r ^ (d - 1) * r := by
              rw [← pow_succ, Nat.sub_add_cancel hd1]
            dsimp only [α_cr, c_cr, Λ]
            rw [hr_pow]; field_simp [hω_pos.ne', hr.ne']
          have hexp_le : (ENNReal.expNeg ((n : ℝ≥0∞) * volume (U \ L)) : ℝ≥0∞) ≤ h₁ z := by
            have heq : h₁ z = (ENNReal.expNeg (ENNReal.ofReal (Λ + α_cr * ‖z‖)) : ℝ≥0∞) := by
              rw [expNeg_ofReal_eq (by positivity)]
              dsimp only [h₁]
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 2; ring
            rw [heq]
            exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmul_lb)
          exact hexp_le.trans le_self_add
        · push Not at hsmall
          have hvol_lb : ENNReal.ofReal ((1 + 2 * η) * r ^ d * unitBallVolume d) ≤
              volume (U \ L) := by
            simpa [U, L, dist_zero_left] using hη_lb hr 0 z
              (by simpa [dist_zero_left] using hsmall) (by simpa [dist_zero_left] using hz_le)
          have hmul_lb : ENNReal.ofReal ((1 + 2 * η) * Λ) ≤ (n : ℝ≥0∞) * volume (U \ L) := by
            have h1 := mul_le_mul_right hvol_lb (n : ℝ≥0∞)
            refine le_trans (le_of_eq ?_) h1
            rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg n)]
            congr 1; dsimp only [Λ]; ring
          have hexp_le : (ENNReal.expNeg ((n : ℝ≥0∞) * volume (U \ L)) : ℝ≥0∞) ≤ h₂ z := by
            dsimp only [h₂]; rw [indicator_of_mem hz, ← expNeg_ofReal_eq (by positivity)]
            exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmul_lb)
          exact hexp_le.trans le_add_self
    calc ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ * r),
            g_pair (x₀, x₀ + flatTorusQuotient d z) ∂volume
        ≤ ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ * r),
            (h₁ z + h₂ z) ∂volume := setLIntegral_mono' measurableSet_closedBall hpt
      _ ≤ ∫⁻ z : EuclideanSpace ℝ (Fin d), (h₁ z + h₂ z) ∂volume :=
            setLIntegral_le_lintegral _ _
      _ = (∫⁻ z, h₁ z ∂volume) + (∫⁻ z, h₂ z ∂volume) := lintegral_add_left hh₁_m _
      _ ≤ ENNReal.ofReal (Real.exp (-Λ) * (2 * (d : ℝ) / α_cr) ^ d) +
            ENNReal.ofReal ((R₀ * r) ^ d * unitBallVolume d * Real.exp (-((1 + 2 * η) * Λ))) := by
          gcongr
          · have h1 : ∫⁻ z, h₁ z ∂volume = ENNReal.ofReal (Real.exp (-Λ)) *
                ∫⁻ z, ENNReal.ofReal (Real.exp (-α_cr * ‖z‖)) ∂volume :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (Real.continuous_exp.measurable.comp
                  (measurable_const.mul continuous_norm.measurable)))
            rw [h1, ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact mul_le_mul_right (lintegral_exp_neg_mul_norm_euclidean hd1 hα_cr_pos) _
          · dsimp only [h₂]
            rw [lintegral_indicator_const measurableSet_closedBall,
              volume_closedBall_eq_unitBallVolume _ (by positivity),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]
  have hbound_tot : P {ω | smallDiamEvent r R₀ ω} ≤
      (n : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (Real.exp (-Λ) * (2 * (d : ℝ) / α_cr) ^ d) +
        ENNReal.ofReal ((R₀ * r) ^ d * unitBallVolume d * Real.exp (-((1 + 2 * η) * Λ)))) := by
    refine hmarkov.trans ?_
    rw [hmecke, houter_split]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ x₀ : FlatTorus d, ∫⁻ y : FlatTorus d, g_pair (x₀, y) ∂flatTorusHaarMeasure d
            ∂flatTorusHaarMeasure d
        ≤ ∫⁻ _ : FlatTorus d, (ENNReal.ofReal (Real.exp (-Λ) * (2 * (d : ℝ) / α_cr) ^ d) +
            ENNReal.ofReal ((R₀ * r) ^ d * unitBallVolume d * Real.exp (-((1 + 2 * η) * Λ))))
            ∂flatTorusHaarMeasure d := lintegral_mono hslice_bound
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  refine hbound_tot.trans ?_
  rw [show (n : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((n : ℝ) ^ 2) from by
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) d) (unitBallVolume_nonneg d))
          (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm1 : (n : ℝ) ^ 2 * (Real.exp (-Λ) * (2 * (d : ℝ) / α_cr) ^ d) ≤
      C₁ * (n : ℝ) * Real.exp (-Λ) := by
    have hΛ_pow : Λ ≤ Λ ^ d := by
      simpa using pow_le_pow_right₀ hΛ hd1
    have hcr_eq : (2 * (d : ℝ) / α_cr) ^ d =
        (2 * (d : ℝ) / c_cr) ^ d * (r ^ d / Λ ^ d) := by
      rw [← div_pow, ← mul_pow]
      congr 1
      dsimp only [α_cr]
      field_simp [hc_cr_pos.ne', hΛ_pos.ne', hr.ne']
    have hsimp : (n : ℝ) ^ 2 * (Real.exp (-Λ) * (2 * (d : ℝ) / α_cr) ^ d) =
        C₁ * (n : ℝ) * (Λ / Λ ^ d) * Real.exp (-Λ) := by
      rw [hcr_eq]; dsimp only [C₁, Λ]
      field_simp [hω_pos.ne', (pow_pos hΛ_pos d).ne']
    rw [hsimp]
    have hdiv_le : Λ / Λ ^ d ≤ 1 := (div_le_one (pow_pos hΛ_pos d)).mpr hΛ_pow
    have hnn : 0 ≤ C₁ * (n : ℝ) * Real.exp (-Λ) := by positivity
    calc C₁ * (n : ℝ) * (Λ / Λ ^ d) * Real.exp (-Λ)
        = (C₁ * (n : ℝ) * Real.exp (-Λ)) * (Λ / Λ ^ d) := by ring
      _ ≤ (C₁ * (n : ℝ) * Real.exp (-Λ)) * 1 := mul_le_mul_of_nonneg_left hdiv_le hnn
      _ = C₁ * (n : ℝ) * Real.exp (-Λ) := mul_one _
  have hterm2 : (n : ℝ) ^ 2 * ((R₀ * r) ^ d * unitBallVolume d * Real.exp (-((1 + 2 * η) * Λ))) =
      R₀ ^ d * (n : ℝ) * Λ * Real.exp (-((1 + 2 * η) * Λ)) := by
    rw [mul_pow]; dsimp only [Λ]; ring
  rw [mul_add, hterm2]; linarith

/-- Any connected component of `gilbertConfigGraph r ω` of cardinality at least `2` and diameter
at most `R₀ * r` witnesses `smallDiamEvent r R₀ ω` via a pair of diameter endpoints. -/
theorem exists_smallDiamEvent_of_small_component {d : ℕ} {r R₀ : ℝ}
    {ω : PointConfig (FlatTorus d)} (C : (gilbertConfigGraph r ω).ConnectedComponent)
    (hcard : 2 ≤ C.supp.ncard) (hdiam : ∀ u ∈ C.supp, ∀ v ∈ C.supp, dist u.1 v.1 ≤ R₀ * r) :
    smallDiamEvent r R₀ ω := by
  have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
  have hCfin : C.supp.Finite := Set.toFinite C.supp
  let S : Finset ω.pts := hCfin.toFinset
  have hScard : 2 ≤ S.card := by
    rw [← Set.ncard_coe_finset, hCfin.coe_toFinset]; exact hcard
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u, v⟩, huvS, hmax⟩ := Finset.exists_max_image (S ×ˢ S)
    (fun p : ω.pts × ω.pts ↦ dist p.1.1 p.2.1) (hS_ne.product hS_ne)
  have huC : u ∈ C.supp := hCfin.mem_toFinset.mp (Finset.mem_product.mp huvS).1
  have hvC : v ∈ C.supp := hCfin.mem_toFinset.mp (Finset.mem_product.mp huvS).2
  have huv_ne : u.1 ≠ v.1 := by
    obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hpos : 0 < dist a.1 b.1 := dist_pos.mpr (fun h ↦ hab (Subtype.ext h))
    have hle : dist a.1 b.1 ≤ dist u.1 v.1 := hmax (a, b) (Finset.mem_product.mpr ⟨haS, hbS⟩)
    exact dist_pos.mp (lt_of_lt_of_le hpos hle)
  refine ⟨u.1, u.2, v.1, v.2, huv_ne, hdiam u huC v hvC, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz_er, hz_ball, hz_not_lens⟩
  rw [PointConfig.pts_eraseSet] at hz_er
  have hz_ne_u : z ≠ u.1 := fun h ↦ hz_er.2 (by simp [h])
  have hz_ne_v : z ≠ v.1 := fun h ↦ hz_er.2 (by simp [h])
  let w : ω.pts := ⟨z, hz_er.1⟩
  have hwC : w ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC hvC ⊢
    rcases hz_ball with hzu | hzv
    · have hadj : (gilbertConfigGraph r ω).Adj w u :=
        (gilbertConfigGraph_adj_iff r ω w u).mpr ⟨fun h ↦ hz_ne_u (congrArg Subtype.val h),
          Metric.mem_closedBall.mp hzu⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans huC
    · have hadj : (gilbertConfigGraph r ω).Adj w v :=
        (gilbertConfigGraph_adj_iff r ω w v).mpr ⟨fun h ↦ hz_ne_v (congrArg Subtype.val h),
          Metric.mem_closedBall.mp hzv⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hvC
  have hwS : w ∈ S := hCfin.mem_toFinset.mpr hwC
  have h1 : dist z u.1 ≤ dist u.1 v.1 := hmax (w, u) (Finset.mem_product.mpr ⟨hwS,
    (Finset.mem_product.mp huvS).1⟩)
  have h2 : dist z v.1 ≤ dist u.1 v.1 := hmax (w, v) (Finset.mem_product.mpr ⟨hwS,
    (Finset.mem_product.mp huvS).2⟩)
  exact hz_not_lens ⟨Metric.mem_closedBall.mpr h1, Metric.mem_closedBall.mpr h2⟩

end SmallDiameter

end Papers.arxiv_2310_00350
