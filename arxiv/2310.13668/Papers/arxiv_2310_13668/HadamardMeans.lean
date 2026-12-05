module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.GeneralMetric
public import Mathlib.MeasureTheory.Measure.Support
import Papers.arxiv_2310_13668.TransformationExamples
import Papers.arxiv_2310_13668.GeneralLimits
import Papers.arxiv_2310_13668.GConvexity
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Papers.arxiv_2310_13668.StrongConvexity
import Papers.arxiv_2310_13668.GConvexSecondDeriv

/-!
# Existence, Convexity, and Support Properties of $\tau$-Fréchet Means in Hadamard Spaces

Formalization of Section 5.1 (`lmm:closedBoundedConvex` and remarks, `sec_varineq_hadamard.tex`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`: geodesic convexity and continuity of the variance functional, nonemptiness,
closedness, boundedness, convexity, and reference independence of $\tau$-Fréchet mean sets,
compactness under local compactness (Hopf–Rinow), and separable closed convex hull containment.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

lemma varFunctional_sub_eq {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    {P : Measure Ω} {Y : Ω → Q} {τ : ℝ → ℝ} {o m q : Q}
    (hq : Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o)) P)
    (hm : Integrable (fun ω ↦ τ (dist (Y ω) m) - τ (dist (Y ω) o)) P) :
    varFunctional τ P Y m q = varFunctional τ P Y o q - varFunctional τ P Y o m := by
  simp only [varFunctional_def]
  rw [← integral_sub hq hm]
  refine integral_congr_ae (ae_of_all P fun ω ↦ by ring)

/-! ### Private analytic and geometric helpers -/

private lemma measurable_dist_pair_had {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (q : Q) : Measurable fun y : Q ↦ dist y q :=
  (continuous_id.dist continuous_const).measurable

/-- Measurability of $\omega \mapsto \tau(d(Y(\omega), q))$ for $\tau \in \mathcal{S}$. -/
lemma measurable_tau_dist_had {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ}
    (hτ : IsClassS τ) (q : Q) :
    Measurable (fun ω ↦ τ (dist (Y ω) q)) := by
  have hcont : Continuous (fun x : ℝ ↦ τ (max x 0)) :=
    (continuousOn_of_isClassS hτ).comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _
  have heq : (fun ω ↦ τ (dist (Y ω) q)) = fun ω ↦ τ (max (dist (Y ω) q) 0) := by
    ext ω; rw [max_eq_left dist_nonneg]
  rw [heq]
  exact hcont.measurable.comp ((measurable_dist_pair_had q).comp hY)

/-- Integrability of $\omega \mapsto \tau'(c + d(Y(\omega), p))$ in a metric space. -/
lemma integrable_tauDeriv_const_had {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}
    (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS τ) {o : Q}
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) {c : ℝ} (hc : 0 ≤ c) (p : Q) :
    Integrable (fun ω ↦ tauDeriv τ (c + dist (Y ω) p)) P := by
  have hint_p := (integrable_tauDeriv_iff hY hτ o).1 hint p
  have hcont : Continuous (fun x : ℝ ↦ tauDeriv τ (max x 0)) :=
    (continuousOn_tauDeriv_of_isClassS hτ).comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _
  have hmeas : Measurable (fun ω ↦ tauDeriv τ (c + dist (Y ω) p)) := by
    have heq : (fun ω ↦ tauDeriv τ (c + dist (Y ω) p)) =
        fun ω ↦ tauDeriv τ (max (c + dist (Y ω) p) 0) := by
      ext ω; rw [max_eq_left (add_nonneg hc dist_nonneg)]
    rw [heq]
    exact hcont.measurable.comp ((measurable_const.add (measurable_dist_pair_had p)).comp hY)
  refine Integrable.mono' ((integrable_const (tauDeriv τ c)).add hint_p)
    hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  have hnn := tauDeriv_nonneg hτ (c + dist (Y ω) p) (mem_Ici.2 (add_nonneg hc dist_nonneg))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact tauDeriv_add_le hτ hc dist_nonneg

private lemma isGeodesicallyConvexSet_of_convexOn_geod {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] {f : Q → ℝ} (hf : IsGeodesicallyConvexFun f) (a : ℝ) :
    IsGeodesicallyConvexSet {q : Q | f q ≤ a} := by
  rw [isGeodesicallyConvexSet_iff]
  intro q hq p hp hqp t ht
  by_cases hd0 : t = 0
  · subst hd0; simpa using hq
  by_cases hdl : t = dist q p
  · subst hdl; simpa using hp
  have hd_pos : 0 < dist q p := dist_pos.2 hqp
  set θ := t / dist q p
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 hd_pos.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hd_pos).2 ht.2)
  have hconv := (isGeodesicallyConvexFun_iff.1 hf q p hqp).2 (left_mem_Icc.2 hd_pos.le)
    (right_mem_Icc.2 hd_pos.le) hθ1 hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, catZeroUnitGeodesic_zero,
    catZeroUnitGeodesic_dist] at hconv
  have hθd : θ * dist q p = t := by dsimp [θ]; exact div_mul_cancel₀ _ hd_pos.ne'
  rw [hθd] at hconv
  change f (catZeroUnitGeodesic q p t) ≤ a
  calc f (catZeroUnitGeodesic q p t) ≤ (1 - θ) * f q + θ * f p := hconv
    _ ≤ (1 - θ) * a + θ * a :=
        add_le_add (mul_le_mul_of_nonneg_left hq hθ1) (mul_le_mul_of_nonneg_left hp hθ0)
    _ = a := by ring

private lemma nonempty_iInter_closed_bounded_convex {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    [TauCeti.IsCATZeroSpace Q] {C : ℕ → Set Q} (h_ne : ∀ n, (C n).Nonempty)
    (h_cl : ∀ n, IsClosed (C n)) (h_bdd : Bornology.IsBounded (C 0))
    (h_conv : ∀ n, IsGeodesicallyConvexSet (C n)) (h_anti : Antitone C) :
    (⋂ n, C n).Nonempty := by
  have o : Q := (h_ne 0).choose
  let x : ℕ → Q := fun n ↦
    Metric.catZeroProj (h_ne n) (h_cl n).isComplete
      (isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1 (h_conv n)) o
  have hx_mem (n : ℕ) : x n ∈ C n :=
    Metric.catZeroProj_mem (h_ne n) (h_cl n).isComplete
      (isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1 (h_conv n)) o
  have hdist_mono : Monotone (fun n ↦ dist o (x n)) := fun m n hmn ↦
    Metric.dist_catZeroProj_le (h_ne m) (h_cl m).isComplete
      (isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1 (h_conv m)) o
      (h_anti hmn (hx_mem n))
  have hdist_bdd : BddAbove (range (fun n ↦ dist o (x n))) := by
    obtain ⟨r, hr⟩ := h_bdd.subset_closedBall o
    refine ⟨r, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Metric.mem_closedBall'.1 (hr (h_anti (Nat.zero_le n) (hx_mem n)))
  have ht_dist : Tendsto (fun n ↦ dist o (x n)) atTop (𝓝 (⨆ n, dist o (x n))) :=
    tendsto_atTop_ciSup hdist_mono hdist_bdd
  have hc_sq : CauchySeq (fun n ↦ dist o (x n) ^ 2) := (ht_dist.pow 2).cauchySeq
  have h_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    wlog hjk : j ≤ k generalizing j k
    · rw [dist_comm]
      exact this k hk j hj (le_of_not_ge hjk)
    have hquad := Metric.dist_catZeroProj_sq_add_dist_sq_le (h_ne j) (h_cl j).isComplete
      (isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1 (h_conv j)) o (h_anti hjk (hx_mem k))
    have hdiff := hN k hk j hj
    rw [Real.dist_eq, abs_lt] at hdiff
    have hd_sq : dist (x j) (x k) ^ 2 < ε ^ 2 := by
      have : dist (x j) (x k) ^ 2 ≤ dist o (x k) ^ 2 - dist o (x j) ^ 2 := by
        simpa only [x] using (le_sub_iff_add_le'.2 hquad)
      linarith
    nlinarith [dist_nonneg (x := x j) (y := x k)]
  obtain ⟨m, hm_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨m, mem_iInter.2 fun n ↦ (h_cl n).mem_of_tendsto hm_lim ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  exact h_anti hk (hx_mem k)

/-! ### Convexity, existence, closedness, boundedness, and support (`lmm:closedBoundedConvex`) -/

section Basics

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [CompleteSpace Q]
  [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} {τ : ℝ → ℝ} {o : Q}

omit [CompleteSpace Q] in
/-- Proposition `lmm:closedBoundedConvex` (i): for $\tau \in \mathcal{S}_0^+$ with
$\mathbb{E}[\tau'(d(Y, o))] < \infty$, the variance functional $v$ is geodesically convex on
the Hadamard space $\mathcal{Q}$. -/
theorem varFunctional_isGeodesicallyConvexFun (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    IsGeodesicallyConvexFun (varFunctional τ P Y o) := by
  rw [isGeodesicallyConvexFun_iff]
  intro q p hqp
  refine ⟨convex_Icc 0 (dist q p), fun s hs t ht a b ha hb hab ↦ ?_⟩
  set γ := catZeroUnitGeodesic q p
  have hγ_geod : IsUnitSpeedGeodesicOn γ (Icc 0 (dist q p)) :=
    isUnitSpeedGeodesicOn_catZeroUnitGeodesic q p
  have hint_z (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
    integrable_tau_dist_sub hY hτ.toIsClassS hint z o
  have hpt : ∀ ω, τ (dist (Y ω) (γ (a • s + b • t))) - τ (dist (Y ω) o) ≤
      a * (τ (dist (Y ω) (γ s)) - τ (dist (Y ω) o)) +
        b * (τ (dist (Y ω) (γ t)) - τ (dist (Y ω) o)) := fun ω ↦ by
    have hgc : IsGConvexOn (fun u ↦ dist (Y ω) (γ u)) (Icc 0 (dist q p)) :=
      isGConvexOn_dist_geodesic hγ_geod (Y ω)
    have hconv_τ := convexOn_comp_of_isClassS hτ.toIsClassS (convex_Icc 0 (dist q p))
      (convexOn_of_isGConvexOn (convex_Icc 0 (dist q p)) hgc)
      (nonneg_of_isGConvexOn hgc)
    have hc := hconv_τ.2 hs ht ha hb hab
    simp only [Function.comp_apply, smul_eq_mul] at hc ⊢
    have h1 : (a + b) * τ (dist (Y ω) o) = τ (dist (Y ω) o) := by
      rw [show a + b = 1 from hab, one_mul]
    linarith
  have hm := integral_mono (hint_z (γ (a • s + b • t)))
    (((hint_z (γ s)).const_mul a).add ((hint_z (γ t)).const_mul b)) hpt
  have hrhs :
      ∫ ω, ((fun ω ↦ a * (τ (dist (Y ω) (γ s)) - τ (dist (Y ω) o))) +
        (fun ω ↦ b * (τ (dist (Y ω) (γ t)) - τ (dist (Y ω) o)))) ω ∂P =
      a * varFunctional τ P Y o (γ s) + b * varFunctional τ P Y o (γ t) := by
    change ∫ ω, a * (τ (dist (Y ω) (γ s)) - τ (dist (Y ω) o)) +
        b * (τ (dist (Y ω) (γ t)) - τ (dist (Y ω) o)) ∂P = _
    rw [integral_add ((hint_z (γ s)).const_mul a) ((hint_z (γ t)).const_mul b),
      integral_const_mul, integral_const_mul]
    simp only [varFunctional_def]
  simpa only [varFunctional_def, smul_eq_mul] using hm.trans_eq hrhs

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Continuity of the variance functional $q \mapsto \mathbb{E}[\tau(d(Y, q)) - \tau(d(Y, o))]$. -/
theorem continuous_varFunctional (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    Continuous (varFunctional τ P Y o) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hr_pos : 0 < dist p o + 1 := by positivity
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_varAbsDist_le_ball hY hτ hint hr_pos
  refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC_pos), fun {q} hq ↦ ?_⟩
  have hp_ball : p ∈ Metric.ball o (dist p o + 1) := by rw [Metric.mem_ball]; linarith
  have hq_ball : q ∈ Metric.ball o (dist p o + 1) := by
    rw [Metric.mem_ball]
    have hq1 : dist q p < 1 := hq.trans_le (min_le_left _ _)
    linarith [dist_triangle q p o]
  have h1 := (abs_varFunctional_sub_le_varAbsDist hY hτ hint o q p).trans (hC q hq_ball p hp_ball)
  have h2 : C * dist q p < C * (ε / C) :=
    mul_lt_mul_of_pos_left (hq.trans_le (min_le_right _ _)) hC_pos
  rw [mul_div_cancel₀ _ hC_pos.ne'] at h2
  exact h1.trans_lt h2

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Sublevel sets $\{q \in \mathcal{Q} \mid v(q) \le a\}$ of the variance functional are closed. -/
theorem isClosed_sublevel_varFunctional (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (a : ℝ) :
    IsClosed {q : Q | varFunctional τ P Y o q ≤ a} :=
  isClosed_le (continuous_varFunctional hY hτ hint) continuous_const

omit [CompleteSpace Q] in
/-- Sublevel sets $\{q \in \mathcal{Q} \mid v(q) \le a\}$ of the variance functional are
geodesically convex. -/
theorem isGeodesicallyConvexSet_sublevel_varFunctional (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (a : ℝ) :
    IsGeodesicallyConvexSet {q : Q | varFunctional τ P Y o q ≤ a} :=
  isGeodesicallyConvexSet_of_convexOn_geod (varFunctional_isGeodesicallyConvexFun hY hτ hint) a

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Sublevel sets of the variance functional are bounded for $\tau \in \mathcal{S}_0^+$. -/
theorem isBounded_sublevel_varFunctional (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (a : ℝ) :
    Bornology.IsBounded {q : Q | varFunctional τ P Y o q ≤ a} := by
  obtain ⟨r₀, hr₀⟩ :=
    varFunctional_div_tau_abs_sub_one_le hY hτ hint o (by norm_num : (0 : ℝ) < 1 / 2)
  have hnc : ∃ x ∈ Ici (0 : ℝ), τ x ≠ τ 0 :=
    ⟨1, mem_Ici.2 zero_le_one, by rw [hτ.map_zero]; exact (pos_of_isClassS0Plus hτ zero_lt_one).ne'⟩
  have hd1 : 0 < tauDeriv τ 1 := tauDeriv_pos_of_nonconstant hτ.toIsClassS hnc 1 zero_lt_one
  have ht_top : Tendsto τ atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (max 1 (1 + (b - τ 1) / tauDeriv τ 1))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hxb : (b - τ 1) / tauDeriv τ 1 ≤ x - 1 := by linarith [(le_max_right _ _).trans hx]
    have hquad := (tau_add_le_quadratic_tauRightSecondDeriv hτ.toIsClassS zero_lt_one
      (sub_nonneg.2 hx1)).1
    rw [add_sub_cancel] at hquad
    linarith [(div_le_iff₀ hd1).1 hxb]
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (ht_top.eventually_gt_atTop (2 * max a 0))
  set R := max (max r₀ r₁) 1
  refine (Metric.isBounded_iff_subset_closedBall o).2 ⟨R, fun q hq ↦ ?_⟩
  rw [Metric.mem_closedBall]
  by_contra! hgt
  have hq_r0 : r₀ ≤ dist q o := (le_max_left r₀ r₁).trans ((le_max_left _ _).trans hgt.le)
  have hq_r1 : r₁ ≤ dist q o := (le_max_right r₀ r₁).trans ((le_max_left _ _).trans hgt.le)
  have hq_pos : 0 < dist q o := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_right _ _)) hgt.le
  have hτq_pos : 0 < τ (dist q o) := pos_of_isClassS0Plus hτ hq_pos
  have hdiv := (abs_sub_le_iff.1 (hr₀ q hq_r0)).2
  have h1 : (1 / 2 : ℝ) * τ (dist q o) ≤ varFunctional τ P Y o q := by
    have := (le_div_iff₀ hτq_pos).1 (by linarith : 1 / 2 ≤ varFunctional τ P Y o q / τ (dist q o))
    linarith
  have h2 : 2 * max a 0 < τ (dist q o) := hr₁ (dist q o) hq_r1
  have hq_le : varFunctional τ P Y o q ≤ a := hq
  linarith [le_max_left a 0]

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- The variance functional is bounded below on $\mathcal{Q}$. -/
theorem varFunctional_bddBelow (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    BddBelow (range (varFunctional τ P Y o)) := by
  have hvo : varFunctional τ P Y o o = 0 := by simp [varFunctional_def]
  have hsub_bdd : Bornology.IsBounded {q : Q | varFunctional τ P Y o q ≤ 0} :=
    isBounded_sublevel_varFunctional hY hτ hint 0
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).1 hsub_bdd
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_varAbsDist_le_ball hY hτ.toIsClassS hint
    (by positivity : 0 < max R 1 + 1)
  refine ⟨-(C * (max R 1)), ?_⟩
  rintro _ ⟨q, rfl⟩
  by_cases hq0 : varFunctional τ P Y o q ≤ 0
  · have hq_ball : q ∈ Metric.ball o (max R 1 + 1) := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.1 (hR hq0)).trans_lt (by linarith [le_max_left R 1])
    have ho_ball : o ∈ Metric.ball o (max R 1 + 1) := Metric.mem_ball_self (by positivity)
    have h1 := (abs_varFunctional_sub_le_varAbsDist hY hτ.toIsClassS hint o q o).trans
      (hC q hq_ball o ho_ball)
    rw [hvo, sub_zero] at h1
    have h2 : dist q o ≤ max R 1 := (Metric.mem_closedBall.1 (hR hq0)).trans (le_max_left R 1)
    linarith [(abs_le.1 h1).1, mul_le_mul_of_nonneg_left h2 hC_pos.le]
  · linarith [mul_nonneg hC_pos.le (le_max_of_le_right zero_le_one : 0 ≤ max R 1)]

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Coercivity: $v(q) \to \infty$ as $d(q, o) \to \infty$. -/
theorem varFunctional_tendsto_atTop_dist (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    Tendsto (varFunctional τ P Y o) (atTop.comap (fun q ↦ dist q o)) atTop := by
  rw [tendsto_atTop]
  intro a
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).1
    (isBounded_sublevel_varFunctional hY hτ hint a)
  rw [eventually_comap]
  filter_upwards [eventually_gt_atTop R] with d hd q hqd
  by_contra! hle
  have := Metric.mem_closedBall.1 (hR hle.le)
  linarith [hqd]

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Independence of the reference point $o$ for $\tau$-Fréchet means
(`lmm:closedBoundedConvex` (ii)). -/
theorem transformedFrechetMeans_eq_of_ref (hY : Measurable Y) (hτ : IsClassS τ)
    {o₁ o₂ : Q} (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o₁)) P) :
    transformedFrechetMeans τ P Y o₁ = transformedFrechetMeans τ P Y o₂ := by
  have hint1 : ∀ q : Q, Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o₁)) P :=
    fun q ↦ integrable_tau_dist_sub hY hτ hint q o₁
  have hint' : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o₂)) P :=
    (integrable_tauDeriv_iff hY hτ o₁).1 hint o₂
  have hint2 : ∀ q : Q, Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o₂)) P :=
    fun q ↦ integrable_tau_dist_sub hY hτ hint' q o₂
  ext m
  simp only [mem_transformedFrechetMeans_iff, isTransformedFrechetMean_iff_zero_le hint1,
    isTransformedFrechetMean_iff_zero_le hint2]

/-- Proposition `lmm:closedBoundedConvex` (ii): the set of $\tau$-Fréchet means is nonempty. -/
theorem nonempty_transformedFrechetMeans (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    (transformedFrechetMeans τ P Y o).Nonempty := by
  let v := varFunctional τ P Y o
  have hne_range : (range v).Nonempty := ⟨v o, o, rfl⟩
  have hbdd : BddBelow (range v) := varFunctional_bddBelow hY hτ hint
  set μ := sInf (range v)
  let C : ℕ → Set Q := fun n ↦ {q : Q | v q ≤ μ + 1 / (n + 1 : ℝ)}
  have hC_ne : ∀ n, (C n).Nonempty := fun n ↦ by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (csInf_lt_iff hbdd hne_range).1
      (lt_add_of_pos_right μ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨q, hq.le⟩
  have hC_cl : ∀ n, IsClosed (C n) := fun n ↦
    isClosed_sublevel_varFunctional hY hτ.toIsClassS hint (μ + 1 / (n + 1 : ℝ))
  have hC_bdd : Bornology.IsBounded (C 0) :=
    isBounded_sublevel_varFunctional hY hτ hint (μ + 1 / ((0 : ℕ) + 1 : ℝ))
  have hC_conv : ∀ n, IsGeodesicallyConvexSet (C n) := fun n ↦
    isGeodesicallyConvexSet_sublevel_varFunctional hY hτ hint (μ + 1 / (n + 1 : ℝ))
  have hC_anti : Antitone C := fun m n hmn q hq ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hq' : v q ≤ μ + 1 / ((n : ℝ) + 1) := hq
    change v q ≤ μ + 1 / ((m : ℝ) + 1)
    linarith
  obtain ⟨m, hm⟩ := nonempty_iInter_closed_bounded_convex hC_ne hC_cl hC_bdd hC_conv hC_anti
  refine ⟨m, mem_transformedFrechetMeans_iff.2 (isTransformedFrechetMean_iff.2 ⟨fun q ↦
    integrable_tau_dist_sub hY hτ.toIsClassS hint q o, fun q ↦ ?_⟩)⟩
  have hm_le : v m ≤ μ := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ((mem_iInter.1 hm) n).trans (by linarith)
  exact hm_le.trans (csInf_le hbdd ⟨q, rfl⟩)

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Proposition `lmm:closedBoundedConvex` (ii): the set of $\tau$-Fréchet means is closed. -/
theorem isClosed_transformedFrechetMeans (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    IsClosed (transformedFrechetMeans τ P Y o) := by
  have : Nonempty Q := ⟨o⟩
  have heq : transformedFrechetMeans τ P Y o =
      {q : Q | varFunctional τ P Y o q ≤ sInf (range (varFunctional τ P Y o))} := by
    have hbdd := varFunctional_bddBelow hY hτ hint
    ext q
    simp only [mem_transformedFrechetMeans_iff, isTransformedFrechetMean_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ le_csInf (range_nonempty _) ?_, fun h ↦ ⟨fun p ↦
      integrable_tau_dist_sub hY hτ.toIsClassS hint p o, fun p ↦ h.trans (csInf_le hbdd ⟨p, rfl⟩)⟩⟩
    rintro _ ⟨p, rfl⟩
    exact h.2 p
  rw [heq]
  exact isClosed_sublevel_varFunctional hY hτ.toIsClassS hint _

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
/-- Proposition `lmm:closedBoundedConvex` (ii): the set of $\tau$-Fréchet means is bounded. -/
theorem isBounded_transformedFrechetMeans (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    Bornology.IsBounded (transformedFrechetMeans τ P Y o) := by
  refine (isBounded_sublevel_varFunctional hY hτ hint 0).subset fun m hm ↦ ?_
  have hle := (isTransformedFrechetMean_iff.1 (mem_transformedFrechetMeans_iff.1 hm)).2 o
  simpa [varFunctional_def] using hle

omit [CompleteSpace Q] in
/-- Proposition `lmm:closedBoundedConvex` (ii): the set of $\tau$-Fréchet means is geodesically
convex. -/
theorem isGeodesicallyConvexSet_transformedFrechetMeans (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    IsGeodesicallyConvexSet (transformedFrechetMeans τ P Y o) := by
  have : Nonempty Q := ⟨o⟩
  have heq : transformedFrechetMeans τ P Y o =
      {q : Q | varFunctional τ P Y o q ≤ sInf (range (varFunctional τ P Y o))} := by
    have hbdd := varFunctional_bddBelow hY hτ hint
    ext q
    simp only [mem_transformedFrechetMeans_iff, isTransformedFrechetMean_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ le_csInf (range_nonempty _) ?_, fun h ↦ ⟨fun p ↦
      integrable_tau_dist_sub hY hτ.toIsClassS hint p o, fun p ↦ h.trans (csInf_le hbdd ⟨p, rfl⟩)⟩⟩
    rintro _ ⟨p, rfl⟩
    exact h.2 p
  rw [heq]
  exact isGeodesicallyConvexSet_sublevel_varFunctional hY hτ hint _

/-- Proposition `lmm:closedBoundedConvex` (iii): if $Y$ is concentrated on a closed geodesically
convex set $\mathcal{Y} \subseteq \mathcal{Q}$, then $M \subseteq \mathcal{Y}$. -/
theorem transformedFrechetMeans_subset_of_ae_mem (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    {𝒴 : Set Q} (h𝒴_cl : IsClosed 𝒴) (h𝒴_conv : IsGeodesicallyConvexSet 𝒴)
    (hsupp : ∀ᵐ ω ∂P, Y ω ∈ 𝒴) :
    transformedFrechetMeans τ P Y o ⊆ 𝒴 := by
  intro q hq
  by_contra hq_nmem
  obtain ⟨ω₀, hω₀⟩ := hsupp.exists
  have h𝒴_ne : 𝒴.Nonempty := ⟨Y ω₀, hω₀⟩
  have h𝒴_gc : Metric.IsGeodesicallyConvex 𝒴 :=
    isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1 h𝒴_conv
  set p := Metric.catZeroProj h𝒴_ne h𝒴_cl.isComplete h𝒴_gc q
  have hp_mem : p ∈ 𝒴 := Metric.catZeroProj_mem h𝒴_ne h𝒴_cl.isComplete h𝒴_gc q
  have hpq : p ≠ q := fun h ↦ hq_nmem (h ▸ hp_mem)
  have hpq_pos : 0 < dist q p := dist_pos.2 hpq.symm
  have hint_all : ∀ z : Q, Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
    fun z ↦ integrable_tau_dist_sub hY hτ.toIsClassS hint z o
  have hle_zero : varFunctional τ P Y p q ≤ 0 := by
    have h := (isTransformedFrechetMean_iff_zero_le hint_all).1
      (mem_transformedFrechetMeans_iff.1 hq) p
    have hsub : varFunctional τ P Y q p = -varFunctional τ P Y p q := by
      simp only [varFunctional_def]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all P fun ω ↦ by ring)
    linarith
  have hpos_ae : ∀ᵐ ω ∂P, 0 < τ (dist (Y ω) q) - τ (dist (Y ω) p) := by
    filter_upwards [hsupp] with ω hω
    have hquad := Metric.dist_catZeroProj_sq_add_dist_sq_le h𝒴_ne h𝒴_cl.isComplete h𝒴_gc q hω
    rw [dist_comm q (Y ω), dist_comm p (Y ω)] at hquad
    have hlt_sq : dist (Y ω) p ^ 2 < dist (Y ω) q ^ 2 := by nlinarith [sq_pos_of_pos hpq_pos]
    have hlt : dist (Y ω) p < dist (Y ω) q := by
      nlinarith [dist_nonneg (x := Y ω) (y := p), dist_nonneg (x := Y ω) (y := q)]
    have hst := strictMonoOn_of_isClassS0Plus hτ (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg) hlt
    linarith
  have hint_qp : Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)) P :=
    ((hint_all q).sub (hint_all p)).congr (ae_of_all P fun ω ↦ by dsimp; ring)
  have hpos_int : 0 < varFunctional τ P Y p q := by
    rw [varFunctional_def, integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
      hint_qp]
    have hnull : P (Function.support (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)))ᶜ = 0 :=
      measure_mono_null (fun ω (hω : ω ∈ (Function.support _)ᶜ) ↦ by
        simp only [Function.mem_support, mem_compl_iff, not_not] at hω
        exact fun (hlt : 0 < τ (dist (Y ω) q) - τ (dist (Y ω) p)) ↦ hlt.ne' hω)
        (ae_iff.1 hpos_ae)
    have huniv : P univ ≤ P (Function.support (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p))) +
        P (Function.support (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)))ᶜ := by
      simpa only [union_compl_self] using measure_union_le
        (Function.support (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)))
        (Function.support (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)))ᶜ
    rw [measure_univ, hnull, add_zero] at huniv
    exact lt_of_lt_of_le zero_lt_one huniv
  linarith

/-- Remark (i) on `lmm:closedBoundedConvex`: in a locally compact Hadamard space, the
$\tau$-Fréchet mean set is compact (via the metric Hopf–Rinow theorem). -/
theorem isCompact_transformedFrechetMeans_of_locallyCompactSpace [LocallyCompactSpace Q]
    (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    IsCompact (transformedFrechetMeans τ P Y o) := by
  have : ProperSpace Q := TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_transformedFrechetMeans hY hτ hint) (isBounded_transformedFrechetMeans hY hτ hint)

/-- Remark (ii) on `lmm:closedBoundedConvex`: when $\mathcal{Q}$ is separable, the
$\tau$-Fréchet mean set is contained in the closed geodesically convex hull of the support of
$P \circ Y^{-1}$ (the intersection of all closed geodesically convex supersets of the support).
-/
theorem transformedFrechetMeans_subset_closedConvexHull_support [TopologicalSpace.SeparableSpace Q]
    (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) :
    transformedFrechetMeans τ P Y o ⊆
      ⋂₀ {C : Set Q | IsClosed C ∧ IsGeodesicallyConvexSet C ∧ (P.map Y).support ⊆ C} := by
  refine subset_sInter fun C ⟨hC_cl, hC_conv, hC_sub⟩ ↦ ?_
  have hae : ∀ᵐ ω ∂P, Y ω ∈ (P.map Y).support :=
    ae_of_ae_map hY.aemeasurable Measure.support_mem_ae
  exact transformedFrechetMeans_subset_of_ae_mem hY hτ hint hC_cl hC_conv
    (hae.mono fun _ hω ↦ hC_sub hω)

end Basics

end

end Papers.arxiv_2310_13668
