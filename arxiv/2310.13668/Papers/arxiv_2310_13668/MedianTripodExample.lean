module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.MedianUniqueCore
public import Papers.arxiv_2310_13668.MedianLeftRight
public import Papers.arxiv_2310_13668.MedianExtensionUnion
public import PaperLib.Topology.MetricSpace.TakahashiConvex

/-!
# Three-Ray Tripod Hadamard Space and Branching Counterexample (`rem:nearmedianunique` (ii))

Formalization of the canonical 3-ray metric tripod `Metric.MetricTripod`
(`PaperLib.Topology.MetricSpace.TakahashiConvex`) as a complete $\mathrm{CAT}(0)$ (Hadamard)
space, used to construct a counterexample showing that the set equality asserted in
`rem:nearmedianunique` (ii) (`sec_varineq_hadamard_median.tex:320-325`) can fail in branching
Hadamard spaces when $\gamma_{p \to m}$ is a proper subsegment of the median segment $M$ ending
at an interior branching vertex.

## Source correspondence

* `rem:nearmedianunique` (ii) counterexample ↔
  `rem_nearmedianunique_proper_subsegment_counterexample`.

## Formalization Notes

* In `sec_varineq_hadamard_median.tex:320-325` (`rem:nearmedianunique` (ii)), for arbitrary
  distinct $p, m \in M$, $\mathbb{P}(Y \in \mathcal{Y}) = 1$ and $L(\gamma_M) \cup \mathring\gamma_M
  \cup R(\gamma_M) \subseteq \mathcal{Y}$ always hold, with equality when $\gamma_{p \to m}$
  spans $M$ or $\mathcal{Q}$ is non-branching. On `Metric.MetricTripod` with
  $P = \frac{1}{2}\delta_{x_0} + \frac{1}{2}\delta_{y_0}$ ($x_0$ on ray 0 at distance $1$, $y_0$ on
  ray 1 at distance $2$), the median set is the segment $[x_0, y_0]$ passing through `origin`;
  taking $p = x_0, m = \mathrm{origin}$ places ray 2 inside
  $\mathcal{Y} = \mathrm{geodesicExtensionUnion}(\gamma_{p \to m})$ even though ray 2 avoids
  $L(\gamma_M) \cup \mathring\gamma_M \cup R(\gamma_M)$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

section TripodHadamard

private lemma dist_mkRay_same (a : Fin 3) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dist (Metric.MetricTripod.mkRay a r₁) (Metric.MetricTripod.mkRay a r₂) = |r₁ - r₂| := by
  rcases hr₁.eq_or_lt with rfl | h1
  · rw [Metric.MetricTripod.mkRay_zero, Metric.MetricTripod.dist_origin_eq_radius,
      Metric.MetricTripod.radius_mkRay _ hr₂, zero_sub, abs_neg, abs_of_nonneg hr₂]
  · rcases hr₂.eq_or_lt with rfl | h2
    · rw [Metric.MetricTripod.mkRay_zero, dist_comm, Metric.MetricTripod.dist_origin_eq_radius,
        Metric.MetricTripod.radius_mkRay _ hr₁, sub_zero, abs_of_pos h1]
    · rw [Metric.MetricTripod.mkRay_of_pos a h1, Metric.MetricTripod.mkRay_of_pos a h2,
        Metric.MetricTripod.dist_ray_ray_same]

private lemma dist_mkRay_ne {a₁ a₂ : Fin 3} (hne : a₁ ≠ a₂) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dist (Metric.MetricTripod.mkRay a₁ r₁) (Metric.MetricTripod.mkRay a₂ r₂) = r₁ + r₂ := by
  rcases hr₁.eq_or_lt with rfl | h1
  · rw [Metric.MetricTripod.mkRay_zero, Metric.MetricTripod.dist_origin_eq_radius,
      Metric.MetricTripod.radius_mkRay _ hr₂, zero_add]
  · rcases hr₂.eq_or_lt with rfl | h2
    · rw [Metric.MetricTripod.mkRay_zero, dist_comm, Metric.MetricTripod.dist_origin_eq_radius,
        Metric.MetricTripod.radius_mkRay _ hr₁, add_zero]
    · rw [Metric.MetricTripod.mkRay_of_pos a₁ h1, Metric.MetricTripod.mkRay_of_pos a₂ h2,
        Metric.MetricTripod.dist_ray_ray_ne hne]

private lemma cn_midpoint_same_arm (a : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (q : Metric.MetricTripod) :
    dist q (Metric.MetricTripod.mkRay a ((r + s) / 2)) ^ 2 ≤
      (dist (Metric.MetricTripod.mkRay a r) q ^ 2 +
        dist (Metric.MetricTripod.mkRay a s) q ^ 2) / 2 -
      dist (Metric.MetricTripod.mkRay a r) (Metric.MetricTripod.mkRay a s) ^ 2 / 4 := by
  have hm : 0 ≤ (r + s) / 2 := div_nonneg (add_nonneg hr hs) zero_le_two
  rw [dist_mkRay_same a hr hs, sq_abs]
  cases q with
  | origin =>
    rw [Metric.MetricTripod.dist_origin_eq_radius, Metric.MetricTripod.radius_mkRay _ hm,
      dist_comm, Metric.MetricTripod.dist_origin_eq_radius, Metric.MetricTripod.radius_mkRay _ hr,
      dist_comm, Metric.MetricTripod.dist_origin_eq_radius, Metric.MetricTripod.radius_mkRay _ hs]
    linarith
  | ray c t ht =>
    rw [← Metric.MetricTripod.mkRay_of_pos c ht]
    by_cases hca : c = a
    · subst hca
      rw [dist_mkRay_same c ht.le hm, dist_mkRay_same c hr ht.le, dist_mkRay_same c hs ht.le,
        sq_abs, sq_abs, sq_abs]
      linarith
    · rw [dist_mkRay_ne hca ht.le hm, dist_mkRay_ne (Ne.symm hca) hr ht.le,
        dist_mkRay_ne (Ne.symm hca) hs ht.le]
      linarith

private lemma cn_midpoint_diff_arm {a b : Fin 3} (hab : a ≠ b) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsr : s ≤ r) (q : Metric.MetricTripod) :
    dist q (Metric.MetricTripod.mkRay a ((r - s) / 2)) ^ 2 ≤
      (dist (Metric.MetricTripod.ray a r hr) q ^ 2 +
        dist (Metric.MetricTripod.ray b s hs) q ^ 2) / 2 -
      dist (Metric.MetricTripod.ray a r hr) (Metric.MetricTripod.ray b s hs) ^ 2 / 4 := by
  set u := (r - s) / 2
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.2 hsr) zero_le_two
  rw [Metric.MetricTripod.dist_ray_ray_ne hab]
  cases q with
  | origin =>
    rw [Metric.MetricTripod.dist_origin_eq_radius, Metric.MetricTripod.radius_mkRay _ hu,
      Metric.MetricTripod.dist_ray_origin, Metric.MetricTripod.dist_ray_origin]
    dsimp [u]; linarith
  | ray c t ht =>
    rw [← Metric.MetricTripod.mkRay_of_pos c ht]
    by_cases hca : c = a
    · subst hca
      rw [dist_mkRay_same c ht.le hu, sq_abs,
        ← Metric.MetricTripod.mkRay_of_pos c hr, dist_mkRay_same c hr.le ht.le, sq_abs,
        ← Metric.MetricTripod.mkRay_of_pos b hs, dist_mkRay_ne hab.symm hs.le ht.le]
      dsimp [u]; linarith
    · by_cases hcb : c = b
      · subst hcb
        rw [dist_mkRay_ne hca ht.le hu,
          ← Metric.MetricTripod.mkRay_of_pos a hr, dist_mkRay_ne hab hr.le ht.le,
          ← Metric.MetricTripod.mkRay_of_pos c hs, dist_mkRay_same c hs.le ht.le, sq_abs]
        dsimp [u]; linarith
      · rw [dist_mkRay_ne hca ht.le hu,
          ← Metric.MetricTripod.mkRay_of_pos a hr, dist_mkRay_ne (Ne.symm hca) hr.le ht.le,
          ← Metric.MetricTripod.mkRay_of_pos b hs, dist_mkRay_ne (Ne.symm hcb) hs.le ht.le]
        dsimp [u]
        nlinarith [mul_nonneg hs.le ht.le]

/-- `Metric.MetricTripod` satisfies the CN Hadamard condition `IsHadamardCN`. -/
theorem isHadamardCN_metricTripod : IsHadamardCN Metric.MetricTripod := by
  refine (isHadamardCN_iff).2 ⟨inferInstance, fun x y ↦ ?_⟩
  cases x with
  | origin =>
    cases y with
    | origin =>
      refine ⟨Metric.MetricTripod.origin, fun q ↦ ?_⟩
      simp only [dist_self, dist_comm q Metric.MetricTripod.origin]
      linarith
    | ray b s hs =>
      refine ⟨Metric.MetricTripod.mkRay b ((0 + s) / 2), fun q ↦ ?_⟩
      simpa only [Metric.MetricTripod.mkRay_zero, Metric.MetricTripod.mkRay_of_pos b hs] using
        cn_midpoint_same_arm b le_rfl hs.le q
  | ray a r hr =>
    cases y with
    | origin =>
      refine ⟨Metric.MetricTripod.mkRay a ((r + 0) / 2), fun q ↦ ?_⟩
      simpa only [Metric.MetricTripod.mkRay_zero, Metric.MetricTripod.mkRay_of_pos a hr] using
        cn_midpoint_same_arm a hr.le le_rfl q
    | ray b s hs =>
      by_cases hab : a = b
      · subst hab
        refine ⟨Metric.MetricTripod.mkRay a ((r + s) / 2), fun q ↦ ?_⟩
        simpa only [Metric.MetricTripod.mkRay_of_pos a hr, Metric.MetricTripod.mkRay_of_pos a hs]
          using cn_midpoint_same_arm a hr.le hs.le q
      · by_cases hsr : s ≤ r
        · exact ⟨Metric.MetricTripod.mkRay a ((r - s) / 2), cn_midpoint_diff_arm hab hr hs hsr⟩
        · refine ⟨Metric.MetricTripod.mkRay b ((s - r) / 2), fun q ↦ ?_⟩
          have hcn := cn_midpoint_diff_arm (Ne.symm hab) hs hr (le_of_not_ge hsr) q
          rw [dist_comm (Metric.MetricTripod.ray b s hs) (Metric.MetricTripod.ray a r hr),
            add_comm] at hcn
          exact hcn

end TripodHadamard

section TripodCounterexample

/-- Local `TauCeti.IsCATZeroSpace` instance on `Metric.MetricTripod`. -/
local instance instCATZeroMetricTripod : TauCeti.IsCATZeroSpace Metric.MetricTripod :=
  (isHadamardCN_iff_nonempty_isCATZeroSpace.1 isHadamardCN_metricTripod).2.some

/-- Local Borel `MeasurableSpace` instance on `Metric.MetricTripod`. -/
local instance instMeasurableSpaceMetricTripod : MeasurableSpace Metric.MetricTripod :=
  borel Metric.MetricTripod

/-- Local `BorelSpace` instance on `Metric.MetricTripod`. -/
local instance instBorelSpaceMetricTripod : BorelSpace Metric.MetricTripod := ⟨rfl⟩

private lemma tripod_half_dirac_integral {x₀ y₀ : Metric.MetricTripod}
    {f : Metric.MetricTripod → ℝ} (hf : Continuous f) :
    let P : Measure Metric.MetricTripod :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac y₀
    Integrable f P ∧ ∫ z, f z ∂P = (f x₀ + f y₀) / 2 := by
  intro P
  have hm : StronglyMeasurable f := hf.measurable.stronglyMeasurable
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
    (integrable_dirac (f := f) (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac y₀) :=
    (integrable_dirac (f := f) (by simp)).smul_measure (by norm_num)
  refine ⟨h1.add_measure h2, ?_⟩
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ x₀ hm, integral_dirac' _ y₀ hm]
  simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma isUnitSpeedGeodesicOn_metricTripod_twoArm {a₁ a₂ : Fin 3} (hne : a₁ ≠ a₂)
    {L₁ L₂ : ℝ} :
    let γ : ℝ → Metric.MetricTripod := fun t ↦
      if t ≤ L₁ then Metric.MetricTripod.mkRay a₁ (L₁ - t)
      else Metric.MetricTripod.mkRay a₂ (t - L₁)
    IsUnitSpeedGeodesicOn γ (Icc 0 (L₁ + L₂)) := by
  intro γ
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨convex_Icc 0 (L₁ + L₂), fun u hu v hv ↦ ?_⟩
  rcases le_or_gt u L₁ with hu1 | hu1 <;> rcases le_or_gt v L₁ with hv1 | hv1
  · dsimp [γ]; simp only [hu1, hv1, ↓reduceIte]
    rw [dist_mkRay_same a₁ (sub_nonneg.2 hu1) (sub_nonneg.2 hv1),
      show (L₁ - u) - (L₁ - v) = -(u - v) by ring, abs_neg]
  · dsimp [γ]; simp only [hu1, not_le.2 hv1, ↓reduceIte]
    rw [dist_mkRay_ne hne (sub_nonneg.2 hu1) (sub_nonneg.2 hv1.le),
      abs_of_nonpos (sub_nonpos.2 (hu1.trans hv1.le))]; ring
  · dsimp [γ]; simp only [not_le.2 hu1, hv1, ↓reduceIte]
    rw [dist_mkRay_ne hne.symm (sub_nonneg.2 hu1.le) (sub_nonneg.2 hv1),
      abs_of_nonneg (sub_nonneg.2 (hv1.trans hu1.le))]; ring
  · dsimp [γ]; simp only [not_le.2 hu1, not_le.2 hv1, ↓reduceIte]
    rw [dist_mkRay_same a₂ (sub_nonneg.2 hu1.le) (sub_nonneg.2 hv1.le),
      show (u - L₁) - (v - L₁) = u - v by ring]

/-- Branching counterexample to the general-pair equality in `rem:nearmedianunique` (ii)
(`sec_varineq_hadamard_median.tex:320-325`): in the canonical Hadamard tripod
`Metric.MetricTripod`, for $P = \frac{1}{2}\delta_{\mathrm{ray}(0,1)} +
\frac{1}{2}\delta_{\mathrm{ray}(1,2)}$, the median set $M$ is parametrized by a unit-speed
geodesic $\gamma_M : [0, 3] \to \mathrm{MetricTripod}$ from $p = \mathrm{ray}(0, 1)$ to
$\mathrm{ray}(1, 2)$ through $m = \mathrm{origin}$, yet the extension union of the subsegment
$\gamma_{p \to m}$ strictly contains $L(\gamma_M) \cup \mathring\gamma_M \cup R(\gamma_M)$ because
it includes the third ray. -/
theorem rem_nearmedianunique_proper_subsegment_counterexample :
    ∃ (P : Measure Metric.MetricTripod) (_ : IsProbabilityMeasure P)
      (o p m : Metric.MetricTripod) (γM : ℝ → Metric.MetricTripod),
      p ∈ frechetMedians P id o ∧ m ∈ frechetMedians P id o ∧ p ≠ m ∧
      IsUnitSpeedGeodesicOn γM (Icc 0 3) ∧
      γM '' Icc 0 3 = frechetMedians P id o ∧
      geodesicExtensionUnion (catZeroUnitGeodesic p m) (Icc 0 (dist p m)) ≠
        geodesicLeftSet γM (Icc 0 3) ∪ γM '' Ioo 0 3 ∪ geodesicRightSet γM (Icc 0 3) := by
  let x₀ : Metric.MetricTripod := Metric.MetricTripod.ray 0 1 zero_lt_one
  let y₀ : Metric.MetricTripod := Metric.MetricTripod.ray 1 2 (by norm_num)
  let o : Metric.MetricTripod := Metric.MetricTripod.origin
  let z : Metric.MetricTripod := Metric.MetricTripod.ray 2 1 zero_lt_one
  let P : Measure Metric.MetricTripod :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac y₀
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]
  let γM : ℝ → Metric.MetricTripod := fun t ↦
    if t ≤ 1 then Metric.MetricTripod.mkRay 0 (1 - t) else Metric.MetricTripod.mkRay 1 (t - 1)
  have hγM : IsUnitSpeedGeodesicOn γM (Icc 0 3) := by
    simpa [show (1 + 2 : ℝ) = 3 by norm_num] using
      isUnitSpeedGeodesicOn_metricTripod_twoArm (a₁ := 0) (a₂ := 1) (by decide) (L₁ := 1) (L₂ := 2)
  have hv_eval (q : Metric.MetricTripod) :
      Integrable (fun w ↦ dist w q - dist w o) P ∧
        varFunctional id P id o q = (dist x₀ q + dist y₀ q - 3) / 2 := by
    have hcont : Continuous (fun w : Metric.MetricTripod ↦ id (dist w q) - id (dist w o)) :=
      (continuous_id.dist continuous_const).sub (continuous_id.dist continuous_const)
    obtain ⟨hint, heval⟩ := tripod_half_dirac_integral (x₀ := x₀) (y₀ := y₀) hcont
    refine ⟨hint, ?_⟩
    rw [varFunctional_def]
    dsimp only [id_eq] at hint heval ⊢
    have hdxo : dist o x₀ = 1 := by simp [o, x₀]
    have hdyo : dist o y₀ = 2 := by simp [o, y₀]
    rw [heval, dist_comm x₀ o, dist_comm y₀ o, hdxo, hdyo]
    ring
  have hsum_ge_three (q : Metric.MetricTripod) : 3 ≤ dist x₀ q + dist y₀ q := by
    have htri := dist_triangle x₀ q y₀
    rw [dist_comm q y₀] at htri
    have hdxy : dist x₀ y₀ = 3 := by
      dsimp [x₀, y₀]
      rw [Metric.MetricTripod.dist_ray_ray_ne (by decide : (0 : Fin 3) ≠ 1)]
      norm_num
    linarith
  have hM_eq_img : γM '' Icc 0 3 = frechetMedians P id o := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_frechetMedians_iff, isTransformedFrechetMean_iff]
      refine ⟨fun q ↦ (hv_eval q).1, fun q ↦ ?_⟩
      rw [(hv_eval _).2, (hv_eval q).2]
      have hγ_sum : dist x₀ (γM t) + dist y₀ (γM t) = 3 := by
        have hx_eq : γM 0 = x₀ := by simp [γM, x₀]
        have hy_eq : γM 3 = y₀ := by
          dsimp [γM, y₀]
          simp only [show ¬ (3 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
            show (3 : ℝ) - 1 = 2 by norm_num,
            Metric.MetricTripod.mkRay_of_pos 1 (by norm_num : (0 : ℝ) < 2)]
        rw [← hx_eq, ← hy_eq,
          (isUnitSpeedGeodesicOn_iff.1 hγM).2 0 (left_mem_Icc.2 (by norm_num)) t ht,
          (isUnitSpeedGeodesicOn_iff.1 hγM).2 3 (right_mem_Icc.2 (by norm_num)) t ht,
          abs_of_nonpos (sub_nonpos.2 ht.1), abs_of_nonneg (sub_nonneg.2 ht.2)]
        ring
      linarith [hsum_ge_three q]
    · intro q hq
      have hq_le := (isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hq)).2 o
      rw [(hv_eval q).2, (hv_eval o).2, dist_comm x₀ o, dist_comm y₀ o] at hq_le
      have hdxo : dist o x₀ = 1 := by simp [o, x₀]
      have hdyo : dist o y₀ = 2 := by simp [o, y₀]
      rw [hdxo, hdyo] at hq_le
      have hq_sum : dist x₀ q + dist y₀ q = 3 := le_antisymm (by linarith) (hsum_ge_three q)
      cases q with
      | origin =>
        exact ⟨1, ⟨by norm_num, by norm_num⟩, by simp [γM]⟩
      | ray a r hr =>
        fin_cases a
        · dsimp [x₀, y₀] at hq_sum
          rw [Metric.MetricTripod.dist_ray_ray_same,
            Metric.MetricTripod.dist_ray_ray_ne (by decide : (1 : Fin 3) ≠ 0)] at hq_sum
          have hq01 : r ≤ 1 := by
            rcases abs_cases (1 - r) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
          refine ⟨1 - r, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [γM]
          simp only [show 1 - r ≤ 1 by linarith, ↓reduceIte, sub_sub_cancel,
            Metric.MetricTripod.mkRay_of_pos 0 hr]
        · dsimp [x₀, y₀] at hq_sum
          rw [Metric.MetricTripod.dist_ray_ray_ne (by decide : (0 : Fin 3) ≠ 1),
            Metric.MetricTripod.dist_ray_ray_same] at hq_sum
          have hq12 : r ≤ 2 := by
            rcases abs_cases (2 - r) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
          refine ⟨1 + r, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [γM]
          simp only [show ¬ 1 + r ≤ 1 by linarith, ↓reduceIte, add_sub_cancel_left,
            Metric.MetricTripod.mkRay_of_pos 1 hr]
        · dsimp [x₀, y₀] at hq_sum
          rw [Metric.MetricTripod.dist_ray_ray_ne (by decide : (0 : Fin 3) ≠ 2),
            Metric.MetricTripod.dist_ray_ray_ne (by decide : (1 : Fin 3) ≠ 2)] at hq_sum
          linarith
  have hx₀_mem : x₀ ∈ frechetMedians P id o :=
    hM_eq_img ▸ ⟨0, left_mem_Icc.2 (by norm_num), by simp [γM, x₀]⟩
  have ho_mem : o ∈ frechetMedians P id o :=
    hM_eq_img ▸ ⟨1, ⟨by norm_num, by norm_num⟩, by simp [γM, o]⟩
  have hxo_ne : x₀ ≠ o := by intro h; dsimp [x₀, o] at h; cases h
  have hdxo : dist x₀ o = 1 := by simp [x₀, o]
  have hz_in_ext : z ∈ geodesicExtensionUnion (catZeroUnitGeodesic x₀ o) (Icc 0 (dist x₀ o)) := by
    let γ' : ℝ → Metric.MetricTripod := fun t ↦
      if t ≤ 1 then Metric.MetricTripod.mkRay 0 (1 - t) else Metric.MetricTripod.mkRay 2 (t - 1)
    have hγ' : IsUnitSpeedGeodesicOn γ' (Icc 0 2) := by
      simpa [show (1 + 1 : ℝ) = 2 by norm_num] using
        isUnitSpeedGeodesicOn_metricTripod_twoArm (a₁ := 0) (a₂ := 2) (by decide)
          (L₁ := 1) (L₂ := 1)
    have hγ'_sub : Icc 0 (dist x₀ o) ⊆ Icc 0 2 := fun t ht ↦
      ⟨ht.1, ht.2.trans (by rw [hdxo]; norm_num)⟩
    have hγ'_eq : EqOn γ' (catZeroUnitGeodesic x₀ o) (Icc 0 (dist x₀ o)) := by
      have hγ'_res : IsUnitSpeedGeodesicOn γ' (Icc 0 (dist x₀ o)) :=
        hγ'.mono hγ'_sub (convex_Icc _ _)
      have h0 : γ' 0 = x₀ := by simp [γ', x₀]
      have h1 : γ' (dist x₀ o) = o := by rw [hdxo]; simp [γ', o]
      exact (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (q := x₀) (p := o) dist_nonneg hγ'_res h0
        (right_mem_Icc.2 dist_nonneg) h1).2
    have hγ'2 : γ' 2 = z := by
      dsimp [γ', z]
      simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
        show (2 : ℝ) - 1 = 1 by norm_num, Metric.MetricTripod.mkRay_of_pos 2 zero_lt_one]
    rw [mem_geodesicExtensionUnion_iff]
    exact ⟨γ', Icc 0 2, hγ', hγ'_sub, hγ'_eq, 2, right_mem_Icc.2 (by norm_num), hγ'2⟩
  have hz_not_in : z ∉ geodesicLeftSet γM (Icc 0 3) ∪ γM '' Ioo 0 3 ∪
      geodesicRightSet γM (Icc 0 3) := by
    have hx_eq : γM 0 = x₀ := by simp [γM, x₀]
    have hy_eq : γM 3 = y₀ := by
      dsimp [γM, y₀]
      simp only [show ¬ (3 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
        show (3 : ℝ) - 1 = 2 by norm_num,
        Metric.MetricTripod.mkRay_of_pos 1 (by norm_num : (0 : ℝ) < 2)]
    have hdzx : dist z (γM 0) = 2 := by
      rw [hx_eq]; dsimp [z, x₀]
      rw [Metric.MetricTripod.dist_ray_ray_ne (by decide : (2 : Fin 3) ≠ 0)]; norm_num
    have hdzy : dist z (γM 3) = 3 := by
      rw [hy_eq]; dsimp [z, y₀]
      rw [Metric.MetricTripod.dist_ray_ray_ne (by decide : (2 : Fin 3) ≠ 1)]; norm_num
    rintro ((hzL | ⟨t, ht, htz⟩) | hzR)
    · have := (mem_geodesicLeftSet_Icc_iff (by norm_num : (0 : ℝ) < 3) hγM).1 hzL
      linarith
    · have hz_med : z ∈ frechetMedians P id o :=
        hM_eq_img ▸ ⟨t, Ioo_subset_Icc_self ht, htz⟩
      have hz_le := (isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hz_med)).2 o
      rw [(hv_eval z).2, (hv_eval o).2, dist_comm x₀ o, dist_comm y₀ o] at hz_le
      have hdxo' : dist o x₀ = 1 := by simp [o, x₀]
      have hdyo' : dist o y₀ = 2 := by simp [o, y₀]
      have hdzx' : dist x₀ z = 2 := by rw [dist_comm, ← hx_eq]; exact hdzx
      have hdzy' : dist y₀ z = 3 := by rw [dist_comm, ← hy_eq]; exact hdzy
      linarith
    · have := (mem_geodesicRightSet_Icc_iff (by norm_num : (0 : ℝ) < 3) hγM).1 hzR
      linarith
  have hne : geodesicExtensionUnion (catZeroUnitGeodesic x₀ o) (Icc 0 (dist x₀ o)) ≠
      geodesicLeftSet γM (Icc 0 3) ∪ γM '' Ioo 0 3 ∪ geodesicRightSet γM (Icc 0 3) := fun h ↦
    hz_not_in (h ▸ hz_in_ext)
  exact ⟨P, hP, o, x₀, o, γM, hx₀_mem, ho_mem, hxo_ne, hγM, hM_eq_img, hne⟩

end TripodCounterexample

end

end Papers.arxiv_2310_13668
