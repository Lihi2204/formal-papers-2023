module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14716.ZeroGaussianCurvature

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Flat Metric Identification and Completeness Classification for `K = 0` in `\widetilde{E}(2)`

This module completes the formalization of Section 7 (`\label{sec7}`, `main.tex:738, 796,
825–827`) of David Moya, *Vertically invariant minimal surfaces in unimodular semidirect products*
(`arXiv:2307.14716v1`), proving the full metric completeness/incompleteness classification of
Proposition 10 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_14716.coordMetricInner_e2Matrix_one_eq_inner`,
  `Papers.arxiv_2307_14716.toVecDiffeomorph_e2Matrix_one_preserves_inner`,
  `Papers.arxiv_2307_14716.toVecRiemannianIsometry`,
  `Papers.arxiv_2307_14716.isometry_toVec_e2Matrix_one`: identification of the flat
  left-invariant Riemannian metric of `TauCeti.SemidirectR2R (e2Matrix 1)` with Euclidean `E3`.
* `Papers.arxiv_2307_14716.isClosed_e2_cylinder`,
  `Papers.arxiv_2307_14716.isComplete_e2_cylinder`: closedness and metric completeness (both in
  `SemidirectR2R (e2Matrix 1)` under `EMetricSpace.ofRiemannianMetric` and in `E3`) of the
  `a = 0` vertical right circular cylinders `{p | p.x ^ 2 + p.y ^ 2 = r₀Sq}`.
* `Papers.arxiv_2307_14716.zeroGauss_polar_coords`: polar coordinate representation `(rt)` and
  `(at)` for arbitrary connected solutions of `(sistemagauss2)`.
* `Papers.arxiv_2307_14716.not_isClosed_and_not_isComplete_of_isOpen`: topological
  non-closedness and metric incompleteness of every vertically invariant `K = 0` surface with
  `a ≠ 0` on an open connected domain `s`.
* `Papers.arxiv_2307_14716.finite_length_curvature_blowup_of_maximal_zeroGauss`: finite-arc-length
  curvature blow-up (`|\theta'(t)| → ∞`, `|H(t)| → ∞`, `(x(t), y(t)) → L` with `|L|^2 = a^2 / 4`)
  at the singular boundary `a / 4 - r₀Sq / a` when `a ≠ 0`.
* `Papers.arxiv_2307_14716.zeroGauss_classification`: full Proposition 10 dichotomy.

## Source correspondence

* `main.tex` (`arXiv:2307.14716v1`), Section 7 (`\label{sec7}`,
  lines 738, 796, and Proposition 10 at lines 825–827).
-/

public section

open Bundle Filter Manifold Real Set Topology TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2307_14716

section FlatMetricIdentification

private theorem inner_expOp_e2Matrix_one (s : ℝ) (u w : E2) :
    inner ℝ (SemidirectR2R.expOp (e2Matrix 1) s u)
      (SemidirectR2R.expOp (e2Matrix 1) s w) = inner ℝ u w := by
  have hu : u = WithLp.toLp 2 ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  have hw : w = WithLp.toLp 2 ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  nth_rw 1 [hu, hw]
  rw [expOp_e2Matrix_one_eq_rot, expOp_e2Matrix_one_eq_rot]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  have htrig := Real.cos_sq_add_sin_sq s
  calc
    (w 0 * Real.cos s - w 1 * Real.sin s) * (u 0 * Real.cos s - u 1 * Real.sin s) +
        (w 0 * Real.sin s + w 1 * Real.cos s) * (u 0 * Real.sin s + u 1 * Real.cos s)
      = (w 0 * u 0 + w 1 * u 1) * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
    _ = w 0 * u 0 + w 1 * u 1 := by rw [htrig, mul_one]

/-- In standard flat `\widetilde{E}(2)` (`A = e2Matrix 1`), the coordinate-basis Riemannian inner
product `coordMetricInner (e2Matrix 1) z` coincides identically with the standard Euclidean inner
product on `E3` (`main.tex:738`). -/
theorem coordMetricInner_e2Matrix_one_eq_inner (z : ℝ) (u w : E3) :
    coordMetricInner (e2Matrix 1) z u w = inner ℝ u w := by
  rw [coordMetricInner_eq_inner (e2Matrix 1) 0 0 z u w, SemidirectR2R.inner_apply]
  simp only [SemidirectR2R.vert_mk, ContinuousLinearEquiv.apply_symm_apply,
    inner_expOp_e2Matrix_one, ← SemidirectR2R.inner_eq_horiz_add_vert]

/-- The global diffeomorphism `SemidirectR2R.toVecDiffeomorph (e2Matrix 1)` preserves the
Riemannian inner product of tangent vectors everywhere (`main.tex:738`). -/
theorem toVecDiffeomorph_e2Matrix_one_preserves_inner (p : SemidirectR2R (e2Matrix 1))
    (v w : TangentSpace J3 p) :
    inner ℝ (mfderiv J3 J3 (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)) p v)
        (mfderiv J3 J3 (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)) p w) =
      inner ℝ v w := by
  rw [SemidirectR2R.mfderiv_toVecDiffeomorph, SemidirectR2R.mfderiv_toVecDiffeomorph,
    SemidirectR2R.inner_apply, inner_expOp_e2Matrix_one, ← SemidirectR2R.inner_eq_horiz_add_vert]
  rfl

/-- `SemidirectR2R.toVecDiffeomorph (e2Matrix 1)` promoted to a smooth Riemannian isometry between
`SemidirectR2R (e2Matrix 1)` and Euclidean `E3`. -/
def toVecRiemannianIsometry : RiemannianIsometry J3 J3 (SemidirectR2R (e2Matrix 1)) E3 where
  toDiffeomorph := SemidirectR2R.toVecDiffeomorph (e2Matrix 1)
  inner_mfderiv' := toVecDiffeomorph_e2Matrix_one_preserves_inner

@[simp] theorem coe_toVecRiemannianIsometry :
    ⇑toVecRiemannianIsometry = ⇑(SemidirectR2R.toVec (e2Matrix 1)) :=
  SemidirectR2R.coe_toVecDiffeomorph

/-- Under `EMetricSpace.ofRiemannianMetric`, `SemidirectR2R.toVec (e2Matrix 1)` is a metric
isometry onto `E3`. -/
theorem isometry_toVec_e2Matrix_one :
    let _ : EMetricSpace (SemidirectR2R (e2Matrix 1)) :=
      have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
      EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))
    Isometry (SemidirectR2R.toVec (e2Matrix 1)) := by
  let _ : EMetricSpace (SemidirectR2R (e2Matrix 1)) :=
    have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
    EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))
  rw [← coe_toVecRiemannianIsometry]
  exact IsometryClass.isometry toVecRiemannianIsometry

end FlatMetricIdentification

section CylinderCompleteness

private theorem continuous_e2_x : Continuous (fun p : SemidirectR2R (e2Matrix 1) ↦ p.x) := by
  have hfun : (fun p : SemidirectR2R (e2Matrix 1) ↦ p.x) =
      fun p ↦ (SemidirectR2R.toVecDiffeomorph (e2Matrix 1) p) 0 := by
    ext p
    rw [SemidirectR2R.coe_toVecDiffeomorph]
    conv_rhs => rw [← SemidirectR2R.mk_x_y_z p, SemidirectR2R.toVec_mk]
    rfl
  rw [hfun]
  exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)).continuous

private theorem continuous_e2_y : Continuous (fun p : SemidirectR2R (e2Matrix 1) ↦ p.y) := by
  have hfun : (fun p : SemidirectR2R (e2Matrix 1) ↦ p.y) =
      fun p ↦ (SemidirectR2R.toVecDiffeomorph (e2Matrix 1) p) 1 := by
    ext p
    rw [SemidirectR2R.coe_toVecDiffeomorph]
    conv_rhs => rw [← SemidirectR2R.mk_x_y_z p, SemidirectR2R.toVec_mk]
    rfl
  rw [hfun]
  exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp
    (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)).continuous

/-- Every vertical right circular cylinder `{p | p.x ^ 2 + p.y ^ 2 = r₀Sq}` is closed in
`SemidirectR2R (e2Matrix 1)`. -/
theorem isClosed_e2_cylinder (r₀Sq : ℝ) :
    IsClosed {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq} :=
  isClosed_singleton.preimage ((continuous_e2_x.pow 2).add (continuous_e2_y.pow 2))

/-- Every vertical right circular cylinder `{p | p.x ^ 2 + p.y ^ 2 = r₀Sq}` is complete in
`SemidirectR2R (e2Matrix 1)` (under the Riemannian metric space structure) and its `toVec` image
is complete in Euclidean `E3` (`main.tex:738, 825–827`). -/
theorem isComplete_e2_cylinder (r₀Sq : ℝ) :
    @IsComplete (SemidirectR2R (e2Matrix 1))
        (have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
         (EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))).toUniformSpace)
        {p | p.x ^ 2 + p.y ^ 2 = r₀Sq} ∧
      IsComplete (SemidirectR2R.toVec (e2Matrix 1) ''
        {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq}) := by
  let _ : EMetricSpace (SemidirectR2R (e2Matrix 1)) :=
    have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
    EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))
  have : CompleteSpace (SemidirectR2R (e2Matrix 1)) :=
    SemidirectR2R.completeSpace_ofRiemannianMetric (e2Matrix 1)
  have hcomp : IsComplete {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq} :=
    (isClosed_e2_cylinder r₀Sq).isComplete
  refine ⟨hcomp, ?_⟩
  rw [isComplete_image_iff (isometry_toVec_e2Matrix_one).isUniformInducing]
  exact hcomp

end CylinderCompleteness

section PolarAndIncompleteness

private theorem eq_of_hasDerivAt_zero_on_connected {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsConnected s) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  suffices hle : ∀ u v, u ∈ s → v ∈ s → u ≤ v → f u = f v by
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ t₂ ht₁ ht₂ h
    · exact (hle t₂ t₁ ht₂ ht₁ h).symm
  intro u v hu hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rfl
  · have hseg : Set.Icc u v ⊆ s := hs.2.convex.ordConnected.out hu hv
    have hcont : ContinuousOn f (Set.Icc u v) := fun z hz ↦
      (hf z (hseg hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := fun z hz ↦
      (hf z (hseg (Set.Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hc0 : deriv f c = 0 := (hf c (hseg (Set.Ioo_subset_Icc_self hc))).deriv
    rw [hc0, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hden
    · linarith
    · exfalso; linarith

private theorem lipschitzOnWith_of_isFlatE2ZeroGauss {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) :
    LipschitzOnWith 1 x s ∧ LipschitzOnWith 1 y s := by
  have hbound : ∀ {f : ℝ → ℝ}, (∀ t ∈ s, ∃ f', HasDerivAt f f' t ∧ |f'| ≤ 1) →
      LipschitzOnWith 1 f s := by
    intro f hf
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    suffices hle : ∀ a b, a ∈ s → b ∈ s → a ≤ b → |f b - f a| ≤ b - a by
      rcases le_total u v with huv | hvu
      · rw [abs_sub_comm (f u) (f v), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact hle u v hu hv huv
      · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
        exact hle v u hv hu hvu
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hseg : Set.Icc a b ⊆ s := hs.2.convex.ordConnected.out ha hb
      have hcont : ContinuousOn f (Set.Icc a b) := fun z hz ↦ by
        obtain ⟨f', hf', _⟩ := hf z (hseg hz)
        exact hf'.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo a b) := fun z hz ↦ by
        obtain ⟨f', hf', _⟩ := hf z (hseg (Set.Ioo_subset_Icc_self hz))
        exact hf'.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
      obtain ⟨fc', hfc', hfc_bd⟩ := hf c (hseg (Set.Ioo_subset_Icc_self hc))
      rw [hfc'.deriv] at hslope
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : f b - f a = fc' * (b - a) := (div_eq_iff hba.ne').mp hslope.symm
      rw [heq, abs_mul, abs_of_pos hba]
      exact mul_le_of_le_one_left hba.le hfc_bd
  refine ⟨hbound fun t ht ↦ ?_, hbound fun t ht ↦ ?_⟩
  · exact ⟨Real.cos (θ t), ((isFlatE2ZeroGauss_iff x y θ s).mp h t ht).1, Real.abs_cos_le_one _⟩
  · exact ⟨Real.sin (θ t), ((isFlatE2ZeroGauss_iff x y θ s).mp h t ht).2.1, Real.abs_sin_le_one _⟩

private theorem exists_tendsto_nhdsWithin_of_lipschitzOnWith {f : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hf : LipschitzOnWith 1 f s) (hb : b ∈ closure s) :
    ∃ L : ℝ, Tendsto f (𝓝[s] b) (𝓝 L) := by
  have hne : (𝓝[s] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb
  have hcauchy : Cauchy (Filter.map f (𝓝[s] b)) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map f, fun ε hε ↦ ?_⟩
    refine ⟨f '' (s ∩ Metric.ball b (ε / 2)), ?_, ?_⟩
    · exact Filter.mem_map.mpr <| Filter.mem_of_superset
        (inter_mem_nhdsWithin s (Metric.ball_mem_nhds b (half_pos hε)))
        (Set.subset_preimage_image f _)
    · rintro _ ⟨u, ⟨hu_s, hu_ball⟩, rfl⟩ _ ⟨v, ⟨hv_s, hv_ball⟩, rfl⟩
      have hlip : dist (f u) (f v) ≤ dist u v := by
        simpa using hf.dist_le_mul u hu_s v hv_s
      have htri : dist u v ≤ dist u b + dist v b := dist_triangle_right u v b
      rw [Metric.mem_ball] at hu_ball hv_ball
      linarith
  exact CompleteSpace.complete hcauchy

/-- Every point of the vertically invariant surface generated by `(x, y)` in flat
`\widetilde{E}(2)` preserves the squared horizontal radius `x(t)^2 + y(t)^2`. -/
theorem verticallyInvariantParam_e2Matrix_one_radius_sq (x y : ℝ → ℝ) (t s : ℝ) :
    (verticallyInvariantParam (e2Matrix 1) x y t s).x ^ 2 +
        (verticallyInvariantParam (e2Matrix 1) x y t s).y ^ 2 =
      x t ^ 2 + y t ^ 2 := by
  rw [verticallyInvariantParam_apply, verticalTranslation_mk, expOp_e2Matrix_one_eq_rot,
    ← SemidirectR2R.horiz_apply_zero, ← SemidirectR2R.horiz_apply_one,
    SemidirectR2R.horiz_mkHorizVert]
  change (x t * Real.cos s - y t * Real.sin s) ^ 2 +
      (x t * Real.sin s + y t * Real.cos s) ^ 2 = x t ^ 2 + y t ^ 2
  have htrig := Real.cos_sq_add_sin_sq s
  calc
    (x t * Real.cos s - y t * Real.sin s) ^ 2 + (x t * Real.sin s + y t * Real.cos s) ^ 2
      = (x t ^ 2 + y t ^ 2) * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
    _ = x t ^ 2 + y t ^ 2 := by rw [htrig, mul_one]

/-- Polar coordinate representation `(rt)` and `(at)` (`main.tex:781, 818–822`) for any connected
solution `(x, y, θ)` of `(sistemagauss2)` on `s` containing `0`. -/
theorem zeroGauss_polar_coords {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    x t = Real.sqrt (zeroGaussDriftParam (x 0) (y 0) (θ 0) * t + (x 0 ^ 2 + y 0 ^ 2)) *
        Real.cos (zeroGaussPolarAngle (x 0) (y 0) (θ 0) (zeroGaussInitAngle (x 0) (y 0)) t) ∧
      y t = Real.sqrt (zeroGaussDriftParam (x 0) (y 0) (θ 0) * t + (x 0 ^ 2 + y 0 ^ 2)) *
        Real.sin (zeroGaussPolarAngle (x 0) (y 0) (θ 0) (zeroGaussInitAngle (x 0) (y 0)) t) := by
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  set r₀Sq := x 0 ^ 2 + y 0 ^ 2
  set ε := zeroGaussOrientationSign (x 0) (y 0) (θ 0)
  set α₀ := zeroGaussInitAngle (x 0) (y 0)
  let α : ℝ → ℝ := zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (a * τ + r₀Sq)
  let u : ℝ → ℝ := fun τ ↦ x τ / r τ
  let v : ℝ → ℝ := fun τ ↦ y τ / r τ
  let f : ℝ → ℝ := fun τ ↦ u τ * Real.cos (α τ) + v τ * Real.sin (α τ)
  have hr₀ : 0 < r₀Sq := isFlatE2ZeroGauss_radius_sq_pos h h0
  have hsub : s ⊆ zeroGaussOpenInterval a r₀Sq :=
    solution_domain_subset_zeroGaussOpenInterval h hs h0
  have hf_deriv : ∀ τ ∈ s, HasDerivAt f 0 τ := by
    intro τ hτ
    obtain ⟨hx, hy, _⟩ := (isFlatE2ZeroGauss_iff x y θ s).mp h τ hτ
    have hlin : 0 < a * τ + r₀Sq := linear_radius_sq_pos_of_mem_openInterval hr₀ (hsub hτ)
    have hr_pos : 0 < r τ := Real.sqrt_pos.mpr hlin
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hr_sq : r τ ^ 2 = a * τ + r₀Sq := Real.sq_sqrt hlin.le
    have hrad_τ : r τ ^ 2 = x τ ^ 2 + y τ ^ 2 := by
      rw [hr_sq, radius_sq_eq_linear h hs h0 hτ]
    have hlin_d : HasDerivAt (fun z ↦ a * z + r₀Sq) a τ := by
      have h1 := ((hasDerivAt_id τ).const_mul a).add (hasDerivAt_const τ r₀Sq)
      change HasDerivAt (fun z ↦ a * z + r₀Sq) (a * 1 + 0) τ at h1
      simpa using h1
    have hr_d : HasDerivAt r (a / (2 * r τ)) τ := by
      convert hlin_d.sqrt hlin.ne' using 1
    have hα_d : HasDerivAt α (ε * zeroGaussG a r₀Sq τ / (2 * (a * τ + r₀Sq))) τ :=
      hasDerivAt_zeroGaussPolarAngle hr₀ (hsub hτ)
    have hJ := zeroGaussFirstIntegral_eq_const h hs h0 hτ
    have hcross := cross_eq_orientationSign_mul_half_g h hs h0 hτ
    change x τ * Real.sin (θ τ) - y τ * Real.cos (θ τ) = ε * zeroGaussG a r₀Sq τ / 2 at hcross
    rw [zeroGaussFirstIntegral_def, zeroGaussFirstIntegral_def] at hJ
    have ha_eq : a = 2 * (x τ * Real.cos (θ τ) + y τ * Real.sin (θ τ)) := by
      dsimp only [a]; rw [zeroGaussDriftParam_def]; linarith
    have hu_d : HasDerivAt u
        (-(ε * zeroGaussG a r₀Sq τ / (2 * (a * τ + r₀Sq))) * v τ) τ := by
      convert hx.div hr_d hr_ne using 1
      dsimp only [v]
      field_simp [hr_ne]
      have halg : 2 * (a * τ + r₀Sq) * Real.cos (θ τ) - a * x τ =
          -(ε * zeroGaussG a r₀Sq τ * y τ) := by
        have hrad' : a * τ + r₀Sq = x τ ^ 2 + y τ ^ 2 := by rw [← hr_sq, hrad_τ]
        calc
          2 * (a * τ + r₀Sq) * Real.cos (θ τ) - a * x τ
            = 2 * (x τ ^ 2 + y τ ^ 2) * Real.cos (θ τ) -
                2 * (x τ * Real.cos (θ τ) + y τ * Real.sin (θ τ)) * x τ := by
              rw [hrad', ha_eq]
          _ = -2 * y τ * (x τ * Real.sin (θ τ) - y τ * Real.cos (θ τ)) := by ring
          _ = -(ε * zeroGaussG a r₀Sq τ * y τ) := by rw [hcross]; ring
      rw [hr_sq, halg]
      ring
    have hv_d : HasDerivAt v
        ((ε * zeroGaussG a r₀Sq τ / (2 * (a * τ + r₀Sq))) * u τ) τ := by
      convert hy.div hr_d hr_ne using 1
      dsimp only [u]
      field_simp [hr_ne]
      have halg : 2 * (a * τ + r₀Sq) * Real.sin (θ τ) - a * y τ =
          ε * zeroGaussG a r₀Sq τ * x τ := by
        have hrad' : a * τ + r₀Sq = x τ ^ 2 + y τ ^ 2 := by rw [← hr_sq, hrad_τ]
        calc
          2 * (a * τ + r₀Sq) * Real.sin (θ τ) - a * y τ
            = 2 * (x τ ^ 2 + y τ ^ 2) * Real.sin (θ τ) -
                2 * (x τ * Real.cos (θ τ) + y τ * Real.sin (θ τ)) * y τ := by
              rw [hrad', ha_eq]
          _ = 2 * x τ * (x τ * Real.sin (θ τ) - y τ * Real.cos (θ τ)) := by ring
          _ = ε * zeroGaussG a r₀Sq τ * x τ := by rw [hcross]; ring
      rw [hr_sq, halg]
      ring
    have hcos_d := (Real.hasDerivAt_cos (α τ)).comp τ hα_d
    have hsin_d := (Real.hasDerivAt_sin (α τ)).comp τ hα_d
    have hsum := (hu_d.mul hcos_d).add (hv_d.mul hsin_d)
    change HasDerivAt f _ τ at hsum
    convert hsum using 1
    dsimp only [Function.comp_apply]
    ring
  have hf_eq : f t = f 0 := eq_of_hasDerivAt_zero_on_connected hs hf_deriv ht h0
  obtain ⟨hx0, hy0⟩ := zeroGaussInitAngle_cos_sin hr₀
  have hf0 : f 0 = 1 := by
    have hr0_eq : r 0 = Real.sqrt r₀Sq := by simp [r]
    have hr0_ne : Real.sqrt r₀Sq ≠ 0 := (Real.sqrt_pos.mpr hr₀).ne'
    have hcos0 : x 0 / r 0 = Real.cos α₀ := by
      rw [hr0_eq]
      conv_lhs => rw [hx0]
      exact mul_div_cancel_left₀ _ hr0_ne
    have hsin0 : y 0 / r 0 = Real.sin α₀ := by
      rw [hr0_eq]
      conv_lhs => rw [hy0]
      exact mul_div_cancel_left₀ _ hr0_ne
    dsimp only [f, u, v, α]
    rw [zeroGaussPolarAngle_zero, hcos0, hsin0]
    simp only [← sq]
    exact Real.cos_sq_add_sin_sq α₀
  have hft : f t = 1 := hf_eq.trans hf0
  have hlin_t : 0 < a * t + r₀Sq := linear_radius_sq_pos_of_mem_openInterval hr₀ (hsub ht)
  have hr_pos : 0 < r t := Real.sqrt_pos.mpr hlin_t
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hr_sq : r t ^ 2 = x t ^ 2 + y t ^ 2 := by
    rw [Real.sq_sqrt hlin_t.le, radius_sq_eq_linear h hs h0 ht]
  have huv_sq : u t ^ 2 + v t ^ 2 = 1 := by
    dsimp only [u, v]
    field_simp [hr_ne]
    exact hr_sq.symm
  have htrig_t := Real.cos_sq_add_sin_sq (α t)
  have hsum_sq : (u t - Real.cos (α t)) ^ 2 + (v t - Real.sin (α t)) ^ 2 = 0 := by
    calc
      (u t - Real.cos (α t)) ^ 2 + (v t - Real.sin (α t)) ^ 2
        = (u t ^ 2 + v t ^ 2) + (Real.cos (α t) ^ 2 + Real.sin (α t) ^ 2) - 2 * f t := by
          dsimp only [f]; ring
      _ = 1 + 1 - 2 * 1 := by rw [huv_sq, htrig_t, hft]
      _ = 0 := by ring
  have hu_eq : u t = Real.cos (α t) := by
    nlinarith [sq_nonneg (u t - Real.cos (α t)), sq_nonneg (v t - Real.sin (α t))]
  have hv_eq : v t = Real.sin (α t) := by
    nlinarith [sq_nonneg (u t - Real.cos (α t)), sq_nonneg (v t - Real.sin (α t))]
  exact ⟨by dsimp only [u, r, α] at hu_eq; field_simp [hr_ne] at hu_eq ⊢; exact hu_eq,
    by dsimp only [v, r, α] at hv_eq; field_simp [hr_ne] at hv_eq ⊢; exact hv_eq⟩

/-- Topological non-closedness and metric incompleteness of every vertically invariant `K = 0`
surface with `a ≠ 0` defined on an open connected domain `s` (`main.tex:738, 796, 825–827`). -/
theorem not_isClosed_and_not_isComplete_of_isOpen {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s)
    (ha : zeroGaussDriftParam (x 0) (y 0) (θ 0) ≠ 0) (hs_open : IsOpen s) :
    let surf : Set (SemidirectR2R (e2Matrix 1)) :=
      (fun q : ℝ × ℝ ↦ verticallyInvariantParam (e2Matrix 1) x y q.1 q.2) '' (s ×ˢ Set.univ)
    ¬ IsClosed surf ∧
      ¬ @IsComplete (SemidirectR2R (e2Matrix 1))
        (have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
         (EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))).toUniformSpace)
        surf ∧
      ¬ IsComplete (SemidirectR2R.toVec (e2Matrix 1) '' surf) := by
  dsimp only
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  set r₀Sq := x 0 ^ 2 + y 0 ^ 2
  set surf : Set (SemidirectR2R (e2Matrix 1)) :=
    (fun q : ℝ × ℝ ↦ verticallyInvariantParam (e2Matrix 1) x y q.1 q.2) '' (s ×ˢ Set.univ)
  have hs_ne_univ : s ≠ Set.univ := no_global_solution_of_driftParam_ne_zero h hs h0 ha
  have hs_not_closed : ¬ IsClosed s := by
    intro hcl
    rcases isClopen_iff.mp ⟨hcl, hs_open⟩ with hemp | huniv
    · have : (0 : ℝ) ∈ (∅ : Set ℝ) := hemp ▸ h0
      exact this
    · exact hs_ne_univ huniv
  have hs_diff : (closure s \ s).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hs_not_closed (closure_eq_iff_isClosed.mp (hemp.antisymm subset_closure))
  obtain ⟨b, hb_cl, hb_not⟩ := hs_diff
  obtain ⟨hlip_x, hlip_y⟩ := lipschitzOnWith_of_isFlatE2ZeroGauss h hs
  obtain ⟨x_lim, hx_lim⟩ := exists_tendsto_nhdsWithin_of_lipschitzOnWith hlip_x hb_cl
  obtain ⟨y_lim, hy_lim⟩ := exists_tendsto_nhdsWithin_of_lipschitzOnWith hlip_y hb_cl
  have hne : (𝓝[s] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_cl
  have hnot_cl : ¬ IsClosed surf := by
    intro hcl
    let q_lim : SemidirectR2R (e2Matrix 1) := SemidirectR2R.mk x_lim y_lim 0
    let γ : ℝ → SemidirectR2R (e2Matrix 1) := fun τ ↦
      verticallyInvariantParam (e2Matrix 1) x y τ 0
    have hγ_eq : γ = fun τ ↦
        (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)).symm (WithLp.toLp 2 ![x τ, y τ, 0]) := by
      funext τ
      dsimp only [γ]
      have hmk : verticallyInvariantParam (e2Matrix 1) x y τ 0 =
          SemidirectR2R.mk (A := e2Matrix 1) (x τ) (y τ) 0 := by
        rw [verticallyInvariantParam_apply, verticalTranslation_mk, expOp_e2Matrix_one_eq_rot,
          Real.cos_zero, Real.sin_zero]
        apply SemidirectR2R.ext
        · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mkHorizVert]
          simp [SemidirectR2R.x_mk]
        · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mkHorizVert]
          simp [SemidirectR2R.y_mk]
        · rw [SemidirectR2R.z_mkHorizVert, add_zero, SemidirectR2R.z_mk]
      rw [hmk, SemidirectR2R.coe_toVecDiffeomorph_symm]
      exact (SemidirectR2R.toVec (e2Matrix 1)).eq_symm_apply.mpr
        (SemidirectR2R.toVec_mk (x τ) (y τ) 0)
    have hq_eq : q_lim =
        (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)).symm (WithLp.toLp 2 ![x_lim, y_lim, 0]) := by
      dsimp only [q_lim]
      rw [SemidirectR2R.coe_toVecDiffeomorph_symm]
      exact (SemidirectR2R.toVec (e2Matrix 1)).eq_symm_apply.mpr
        (SemidirectR2R.toVec_mk x_lim y_lim 0)
    have hvec_lim : Tendsto (fun τ ↦ WithLp.toLp 2 ![x τ, y τ, (0 : ℝ)])
        (𝓝[s] b) (𝓝 (WithLp.toLp 2 ![x_lim, y_lim, 0])) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp ?_
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      · exact hx_lim
      · exact hy_lim
      · exact tendsto_const_nhds
    have hγ_lim : Tendsto γ (𝓝[s] b) (𝓝 q_lim) := by
      rw [hγ_eq, hq_eq]
      exact (SemidirectR2R.toVecDiffeomorph (e2Matrix 1)).symm.continuous.continuousAt.tendsto.comp
        hvec_lim
    have hmem_surf : q_lim ∈ surf := by
      refine hcl.mem_of_tendsto hγ_lim ?_
      filter_upwards [eventually_mem_nhdsWithin] with τ hτ
      exact ⟨(τ, 0), ⟨hτ, trivial⟩, rfl⟩
    obtain ⟨⟨t', s'⟩, ⟨ht', _⟩, hpt⟩ := hmem_surf
    have hrad_t' : q_lim.x ^ 2 + q_lim.y ^ 2 = a * t' + r₀Sq := by
      rw [← hpt, verticallyInvariantParam_e2Matrix_one_radius_sq,
        radius_sq_eq_linear h hs h0 ht']
    have hrad_lim : Tendsto (fun τ ↦ x τ ^ 2 + y τ ^ 2) (𝓝[s] b)
        (𝓝 (x_lim ^ 2 + y_lim ^ 2)) :=
      (hx_lim.pow 2).add (hy_lim.pow 2)
    have hlin_lim : Tendsto (fun τ ↦ a * τ + r₀Sq) (𝓝[s] b) (𝓝 (a * b + r₀Sq)) :=
      (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).add
        tendsto_const_nhds
    have hrad_eq : EventuallyEq (𝓝[s] b) (fun τ ↦ x τ ^ 2 + y τ ^ 2) (fun τ ↦ a * τ + r₀Sq) := by
      filter_upwards [eventually_mem_nhdsWithin] with τ hτ
      exact radius_sq_eq_linear h hs h0 hτ
    have hlim_eq : x_lim ^ 2 + y_lim ^ 2 = a * b + r₀Sq :=
      tendsto_nhds_unique (hrad_lim.congr' hrad_eq) hlin_lim
    have hq_xy : q_lim.x ^ 2 + q_lim.y ^ 2 = x_lim ^ 2 + y_lim ^ 2 := by
      dsimp only [q_lim]; rw [SemidirectR2R.x_mk, SemidirectR2R.y_mk]
    have ht'_eq : t' = b := mul_left_cancel₀ ha (by linarith)
    exact hb_not (ht'_eq ▸ ht')
  refine ⟨hnot_cl, ?_, ?_⟩
  · let _ : EMetricSpace (SemidirectR2R (e2Matrix 1)) :=
      have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
      EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))
    exact mt IsComplete.isClosed hnot_cl
  · let _ : EMetricSpace (SemidirectR2R (e2Matrix 1)) :=
      have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
      EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))
    rw [isComplete_image_iff (isometry_toVec_e2Matrix_one).isUniformInducing]
    exact mt IsComplete.isClosed hnot_cl

/-- Any initial datum `(x₀, y₀, θ₀)` satisfying the nondegeneracy condition
`y₀ cos θ₀ - x₀ sin θ₀ ≠ 0` has `0` in its maximal open interval `zeroGaussOpenInterval a r₀Sq`.
-/
theorem zero_mem_zeroGaussOpenInterval_of_cross_ne {x₀ y₀ θ₀ : ℝ}
    (hcross : y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀ ≠ 0) :
    (0 : ℝ) ∈ zeroGaussOpenInterval (zeroGaussDriftParam x₀ y₀ θ₀) (x₀ ^ 2 + y₀ ^ 2) := by
  have htrig := Real.cos_sq_add_sin_sq θ₀
  have hid : (x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀) ^ 2 +
      (y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀) ^ 2 = x₀ ^ 2 + y₀ ^ 2 := by
    linear_combination (x₀ ^ 2 + y₀ ^ 2) * htrig
  have hsq_pos : 0 < (y₀ * Real.cos θ₀ - x₀ * Real.sin θ₀) ^ 2 := sq_pos_of_ne_zero hcross
  have hr₀ : 0 < x₀ ^ 2 + y₀ ^ 2 := by nlinarith [sq_nonneg (x₀ * Real.cos θ₀ + y₀ * Real.sin θ₀)]
  rw [mem_zeroGaussOpenInterval_iff_radicand_pos hr₀,
    zeroGaussRadicand_def, zeroGaussDriftParam_def]
  nlinarith

/-- Finite-arc-length singularity and curvature blow-up (`main.tex:738, 796, 825–827`):
along any maximal solution `(x, y, θ)` on `zeroGaussOpenInterval a r₀Sq` with `a ≠ 0` and
`0 ∈ zeroGaussOpenInterval a r₀Sq`, approaching the finite singular boundary
`t_* = a / 4 - r₀^2 / a` yields `|\theta'(t)| → ∞`, `|H(t)| → ∞`, and convergence of
`(x(t), y(t))` to a point `L` with `|L|^2 = a^2 / 4`. -/
theorem finite_length_curvature_blowup_of_maximal_zeroGauss {x y θ : ℝ → ℝ}
    (h : IsFlatE2ZeroGauss x y θ
      (zeroGaussOpenInterval (zeroGaussDriftParam (x 0) (y 0) (θ 0)) (x 0 ^ 2 + y 0 ^ 2)))
    (h0 : (0 : ℝ) ∈
      zeroGaussOpenInterval (zeroGaussDriftParam (x 0) (y 0) (θ 0)) (x 0 ^ 2 + y 0 ^ 2))
    (ha : zeroGaussDriftParam (x 0) (y 0) (θ 0) ≠ 0) :
    let a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
    let r₀Sq := x 0 ^ 2 + y 0 ^ 2
    let s := zeroGaussOpenInterval a r₀Sq
    let tStar := a / 4 - r₀Sq / a
    Tendsto (fun t ↦ |deriv θ t|) (𝓝[s] tStar) atTop ∧
      Tendsto (fun t ↦ |meanCurvatureValue (e2Matrix 1) (x t) (y t) (θ t) (deriv θ t)|)
        (𝓝[s] tStar) atTop ∧
      ∃ L : ℝ × ℝ, Tendsto (fun t ↦ (x t, y t)) (𝓝[s] tStar) (𝓝 L) ∧
        L.1 ^ 2 + L.2 ^ 2 = a ^ 2 / 4 := by
  dsimp only
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  set r₀Sq := x 0 ^ 2 + y 0 ^ 2
  set s := zeroGaussOpenInterval a r₀Sq
  set tStar := a / 4 - r₀Sq / a
  have hr₀ : 0 < r₀Sq := isFlatE2ZeroGauss_radius_sq_pos h h0
  have hs_conn : IsConnected s := ⟨⟨0, h0⟩, (convex_zeroGaussOpenInterval a r₀Sq).isPreconnected⟩
  have htStar_cl : tStar ∈ closure s := by
    dsimp only [s]
    rw [zeroGaussOpenInterval_def]
    split_ifs with ha_pos ha_neg
    · rw [closure_Ioi]
      exact Set.mem_Ici.mpr le_rfl
    · rw [closure_Iio]
      exact Set.mem_Iic.mpr le_rfl
    · exact False.elim (ha (le_antisymm (not_lt.mp ha_pos) (not_lt.mp ha_neg)))
  have hne : (𝓝[s] tStar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp htStar_cl
  have hrad_factor : ∀ t : ℝ, zeroGaussRadicand a r₀Sq t = 4 * a * (t - tStar) := by
    intro t
    dsimp only [tStar]
    rw [zeroGaussRadicand_def]
    field_simp [ha]
    ring
  have hrad_tend : Tendsto (zeroGaussRadicand a r₀Sq) (𝓝[s] tStar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hfun : zeroGaussRadicand a r₀Sq = fun t ↦ 4 * a * (t - tStar) := funext hrad_factor
      rw [hfun]
      have h0_eq : (0 : ℝ) = 4 * a * (tStar - tStar) := by ring
      rw [h0_eq]
      exact (tendsto_const_nhds.mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds))
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact (mem_zeroGaussOpenInterval_iff_radicand_pos hr₀).mp ht
  have hg_tend_nhds : Tendsto (zeroGaussG a r₀Sq) (𝓝[s] tStar) (𝓝 0) := by
    have hfun : zeroGaussG a r₀Sq = fun t ↦ Real.sqrt (zeroGaussRadicand a r₀Sq t) :=
      funext (zeroGaussG_def a r₀Sq)
    rw [hfun, ← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp hrad_tend).1
  have hg_tend : Tendsto (zeroGaussG a r₀Sq) (𝓝[s] tStar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hg_tend_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [zeroGaussG_def]
    exact Real.sqrt_pos.mpr ((mem_zeroGaussOpenInterval_iff_radicand_pos hr₀).mp ht)
  have hderiv_eq : ∀ t ∈ s, |deriv θ t| = 2 / zeroGaussG a r₀Sq t := by
    intro t ht
    obtain ⟨_, _, θ', hθ', hrel⟩ := (isFlatE2ZeroGauss_iff x y θ s).mp h t ht
    rw [hθ'.deriv]
    have h4 := zeroGaussRadicand_eq_four_cross_sq h hs_conn h0 ht
    have hg_abs : zeroGaussG a r₀Sq t = 2 * |y t * Real.cos (θ t) - x t * Real.sin (θ t)| := by
      rw [zeroGaussG_def, h4, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq_eq_abs]
    have habs_mul : |y t * Real.cos (θ t) - x t * Real.sin (θ t)| * |θ'| = 1 := by
      rw [← abs_mul, hrel]; norm_num
    have hcross_ne : |y t * Real.cos (θ t) - x t * Real.sin (θ t)| ≠ 0 :=
      abs_ne_zero.mpr (isFlatE2ZeroGauss_cross_ne_zero h ht)
    rw [hg_abs]
    field_simp [hcross_ne]
    linarith
  have htheta_tend : Tendsto (fun t ↦ |deriv θ t|) (𝓝[s] tStar) atTop := by
    have h2inv : Tendsto (fun t ↦ 2 / zeroGaussG a r₀Sq t) (𝓝[s] tStar) atTop := by
      have hmul := (tendsto_inv_nhdsGT_zero.comp hg_tend).const_mul_atTop zero_lt_two
      simpa only [Function.comp_apply, ← div_eq_mul_inv] using hmul
    refine h2inv.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (hderiv_eq t ht).symm
  have hH_tend : Tendsto
      (fun t ↦ |meanCurvatureValue (e2Matrix 1) (x t) (y t) (θ t) (deriv θ t)|)
      (𝓝[s] tStar) atTop := by
    set D : ℝ := 2 * (1 + (a / 2) ^ 2) ^ ((3 : ℝ) / 2)
    have hD_pos : 0 < D := by positivity
    have hlower : Tendsto (fun t ↦ (|deriv θ t| - zeroGaussG a r₀Sq t / 2) / D)
        (𝓝[s] tStar) atTop := by
      have hsub : Tendsto (fun t ↦ |deriv θ t| + (-(zeroGaussG a r₀Sq t / 2)))
          (𝓝[s] tStar) atTop :=
        htheta_tend.atTop_add (hg_tend_nhds.div_const 2).neg
      simpa only [← sub_eq_add_neg] using hsub.atTop_div_const hD_pos
    refine Filter.tendsto_atTop_mono' (𝓝[s] tStar) ?_ hlower
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [meanCurvatureValue_e2Matrix_one]
    have hJ : x t * Real.cos (θ t) + y t * Real.sin (θ t) = a / 2 := by
      have hJ0 := zeroGaussFirstIntegral_eq_const h hs_conn h0 ht
      rw [zeroGaussFirstIntegral_def, zeroGaussFirstIntegral_def] at hJ0
      dsimp only [a]; rw [zeroGaussDriftParam_def]; linarith
    have hden_eq : 2 * (1 + (x t * Real.cos (θ t) + y t * Real.sin (θ t)) ^ 2) ^ ((3 : ℝ) / 2) =
        D := by
      rw [hJ]
    rw [hden_eq, abs_div, abs_of_pos hD_pos]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    have hcross : |x t * Real.sin (θ t) - y t * Real.cos (θ t)| = zeroGaussG a r₀Sq t / 2 := by
      have h4 := zeroGaussRadicand_eq_four_cross_sq h hs_conn h0 ht
      rw [zeroGaussG_def, h4, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq_eq_abs, ← abs_neg (y t * Real.cos (θ t) - x t * Real.sin (θ t))]
      ring_nf
    have hrad_nn : 0 ≤ x t ^ 2 + y t ^ 2 := by positivity
    have h1_le : |deriv θ t| ≤ (1 + x t ^ 2 + y t ^ 2) * |deriv θ t| := by
      nlinarith [abs_nonneg (deriv θ t)]
    have htri : |(1 + x t ^ 2 + y t ^ 2) * deriv θ t| -
        |x t * Real.sin (θ t) - y t * Real.cos (θ t)| ≤
        |x t * Real.sin (θ t) - y t * Real.cos (θ t) -
          (1 + x t ^ 2 + y t ^ 2) * deriv θ t| := by
      rw [abs_sub_comm (x t * Real.sin (θ t) - y t * Real.cos (θ t))]
      exact abs_sub_abs_le_abs_sub _ _
    have hmul_abs : |(1 + x t ^ 2 + y t ^ 2) * deriv θ t| =
        (1 + x t ^ 2 + y t ^ 2) * |deriv θ t| := by
      rw [abs_mul, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hlip_x, hlip_y⟩ := lipschitzOnWith_of_isFlatE2ZeroGauss h hs_conn
  obtain ⟨x_lim, hx_lim⟩ := exists_tendsto_nhdsWithin_of_lipschitzOnWith hlip_x htStar_cl
  obtain ⟨y_lim, hy_lim⟩ := exists_tendsto_nhdsWithin_of_lipschitzOnWith hlip_y htStar_cl
  have hxy_lim : Tendsto (fun t ↦ (x t, y t)) (𝓝[s] tStar) (𝓝 (x_lim, y_lim)) :=
    hx_lim.prodMk_nhds hy_lim
  have hrad_lim : Tendsto (fun t ↦ x t ^ 2 + y t ^ 2) (𝓝[s] tStar)
      (𝓝 (x_lim ^ 2 + y_lim ^ 2)) :=
    (hx_lim.pow 2).add (hy_lim.pow 2)
  have hlin_lim : Tendsto (fun t ↦ a * t + r₀Sq) (𝓝[s] tStar) (𝓝 (a * tStar + r₀Sq)) :=
    (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).add
      tendsto_const_nhds
  have hrad_eq : EventuallyEq (𝓝[s] tStar)
      (fun t ↦ x t ^ 2 + y t ^ 2) (fun t ↦ a * t + r₀Sq) := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact radius_sq_eq_linear h hs_conn h0 ht
  have hL_sq : x_lim ^ 2 + y_lim ^ 2 = a ^ 2 / 4 := by
    have heq := tendsto_nhds_unique (hrad_lim.congr' hrad_eq) hlin_lim
    dsimp only [tStar] at heq
    rw [heq]
    field_simp [ha]
    ring
  exact ⟨htheta_tend, hH_tend, ⟨(x_lim, y_lim), hxy_lim, hL_sq⟩⟩

/-- Full classification of vertically invariant surfaces of zero Gaussian curvature in flat
`\widetilde{E}(2)` (`Proposition 10`, `main.tex:738, 825–827`). -/
theorem zeroGauss_classification {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2ZeroGauss x y θ s) (hs : IsConnected s) (h0 : (0 : ℝ) ∈ s) :
    let a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
    let r₀Sq := x 0 ^ 2 + y 0 ^ 2
    let ε := zeroGaussOrientationSign (x 0) (y 0) (θ 0)
    let α₀ := zeroGaussInitAngle (x 0) (y 0)
    let r₀ := Real.sqrt r₀Sq
    let surf : Set (SemidirectR2R (e2Matrix 1)) :=
      (fun q : ℝ × ℝ ↦ verticallyInvariantParam (e2Matrix 1) x y q.1 q.2) '' (s ×ˢ Set.univ)
    (a = 0 ∧
      (∀ t ∈ s, x t = r₀ * Real.cos (α₀ + ε * t / r₀) ∧
          y t = r₀ * Real.sin (α₀ + ε * t / r₀)) ∧
      IsFlatE2ZeroGauss (zeroGaussSolX (x 0) (y 0) (θ 0)) (zeroGaussSolY (x 0) (y 0) (θ 0))
        (zeroGaussSolTheta (x 0) (y 0) (θ 0)) Set.univ ∧
      surf ⊆ {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq} ∧
      (s = Set.univ → verticallyInvariantSurface (e2Matrix 1) x y =
        {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq}) ∧
      verticallyInvariantSurface (e2Matrix 1)
          (zeroGaussSolX (x 0) (y 0) (θ 0)) (zeroGaussSolY (x 0) (y 0) (θ 0)) =
        {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq} ∧
      IsClosed {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq} ∧
      @IsComplete (SemidirectR2R (e2Matrix 1))
        (have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
         (EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))).toUniformSpace)
        {p | p.x ^ 2 + p.y ^ 2 = r₀Sq} ∧
      IsComplete (SemidirectR2R.toVec (e2Matrix 1) ''
        {p : SemidirectR2R (e2Matrix 1) | p.x ^ 2 + p.y ^ 2 = r₀Sq})) ∨
    (a ≠ 0 ∧
      s ⊆ zeroGaussOpenInterval a r₀Sq ∧
      zeroGaussOpenInterval a r₀Sq ≠ Set.univ ∧
      (∀ t ∈ s, x t = Real.sqrt (a * t + r₀Sq) *
          Real.cos (zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t) ∧
        y t = Real.sqrt (a * t + r₀Sq) *
          Real.sin (zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t)) ∧
      (IsOpen s → ¬ IsClosed surf ∧
        ¬ @IsComplete (SemidirectR2R (e2Matrix 1))
          (have _ := topologicalGroup_of_lieGroup J3 ∞ (G := SemidirectR2R (e2Matrix 1))
           (EMetricSpace.ofRiemannianMetric J3 (SemidirectR2R (e2Matrix 1))).toUniformSpace)
          surf ∧
        ¬ IsComplete (SemidirectR2R.toVec (e2Matrix 1) '' surf)) ∧
      (s = zeroGaussOpenInterval a r₀Sq →
        Tendsto (fun t ↦ |deriv θ t|) (𝓝[s] (a / 4 - r₀Sq / a)) atTop ∧
        Tendsto (fun t ↦ |meanCurvatureValue (e2Matrix 1) (x t) (y t) (θ t) (deriv θ t)|)
          (𝓝[s] (a / 4 - r₀Sq / a)) atTop ∧
        ∃ L : ℝ × ℝ, Tendsto (fun t ↦ (x t, y t)) (𝓝[s] (a / 4 - r₀Sq / a)) (𝓝 L) ∧
          L.1 ^ 2 + L.2 ^ 2 = a ^ 2 / 4)) := by
  dsimp only
  set a := zeroGaussDriftParam (x 0) (y 0) (θ 0)
  set r₀Sq := x 0 ^ 2 + y 0 ^ 2
  set ε := zeroGaussOrientationSign (x 0) (y 0) (θ 0)
  set α₀ := zeroGaussInitAngle (x 0) (y 0)
  set r₀ := Real.sqrt r₀Sq
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (isFlatE2ZeroGauss_radius_sq_pos h h0)
  have hr₀_sq : r₀ ^ 2 = r₀Sq := Real.sq_sqrt (isFlatE2ZeroGauss_radius_sq_pos h h0).le
  have hcross : y 0 * Real.cos (θ 0) - x 0 * Real.sin (θ 0) ≠ 0 :=
    isFlatE2ZeroGauss_cross_ne_zero h h0
  have hε : ε ∈ ({-1, 1} : Set ℝ) := zeroGaussOrientationSign_mem_pair hcross
  by_cases ha0 : a = 0
  · have hpolar_xy : ∀ t ∈ s,
        x t = r₀ * Real.cos (α₀ + ε * t / r₀) ∧ y t = r₀ * Real.sin (α₀ + ε * t / r₀) := by
      intro t ht
      obtain ⟨hx, hy⟩ := zeroGauss_polar_coords h hs h0 ht
      have hang : zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t = α₀ + ε * t / r₀ := by
        rw [zeroGaussPolarAngle_def]
        change (if a = 0 then α₀ + ε * t / r₀ else _) = _
        simp [ha0]
      change x t = Real.sqrt (a * t + r₀Sq) *
        Real.cos (zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t) at hx
      change y t = Real.sqrt (a * t + r₀Sq) *
        Real.sin (zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t) at hy
      rw [hx, hy, hang, ha0, zero_mul, zero_add]
      exact ⟨rfl, rfl⟩
    have hsol : IsFlatE2ZeroGauss (zeroGaussSolX (x 0) (y 0) (θ 0))
        (zeroGaussSolY (x 0) (y 0) (θ 0)) (zeroGaussSolTheta (x 0) (y 0) (θ 0)) Set.univ := by
      have h1 := zeroGaussSol_isFlatE2ZeroGauss hcross
      have hint : zeroGaussOpenInterval a r₀Sq = Set.univ := by
        rw [zeroGaussOpenInterval_def, ha0]; simp
      rwa [hint] at h1
    refine Or.inl ⟨ha0, hpolar_xy, hsol, ?_, ?_, ?_, isClosed_e2_cylinder r₀Sq,
        isComplete_e2_cylinder r₀Sq⟩
    · rintro p ⟨⟨t, s'⟩, ⟨ht, _⟩, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [verticallyInvariantParam_e2Matrix_one_radius_sq]
      rw [radius_sq_eq_linear h hs h0 ht]
      change a * t + r₀Sq = r₀Sq
      rw [ha0, zero_mul, zero_add]
    · intro hs_univ
      have hX_eq : x = fun t ↦ r₀ * Real.cos (α₀ + ε * t / r₀) := by
        ext t; exact (hpolar_xy t (hs_univ ▸ Set.mem_univ t)).1
      have hY_eq : y = fun t ↦ r₀ * Real.sin (α₀ + ε * t / r₀) := by
        ext t; exact (hpolar_xy t (hs_univ ▸ Set.mem_univ t)).2
      rw [hX_eq, hY_eq, verticallyInvariantSurface_circle_eq_cylinder hr₀_pos hε, hr₀_sq]
    · obtain ⟨hX0, hY0, hΘ0⟩ := zeroGaussSol_init hcross
      have hsol_polar : ∀ t : ℝ,
          zeroGaussSolX (x 0) (y 0) (θ 0) t = r₀ * Real.cos (α₀ + ε * t / r₀) ∧
          zeroGaussSolY (x 0) (y 0) (θ 0) t = r₀ * Real.sin (α₀ + ε * t / r₀) := by
        intro t
        have hxy := zeroGauss_polar_coords hsol isConnected_univ (Set.mem_univ 0) (Set.mem_univ t)
        rw [hX0, hY0, hΘ0] at hxy
        have hang : zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t = α₀ + ε * t / r₀ := by
          rw [zeroGaussPolarAngle_def]
          change (if a = 0 then α₀ + ε * t / r₀ else _) = _
          simp [ha0]
        change zeroGaussSolX (x 0) (y 0) (θ 0) t =
          Real.sqrt (a * t + r₀Sq) *
            Real.cos (zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t) ∧
          zeroGaussSolY (x 0) (y 0) (θ 0) t =
          Real.sqrt (a * t + r₀Sq) *
            Real.sin (zeroGaussPolarAngle (x 0) (y 0) (θ 0) α₀ t) at hxy
        rw [hang, ha0, zero_mul, zero_add] at hxy
        exact hxy
      have hX_eq : zeroGaussSolX (x 0) (y 0) (θ 0) = fun t ↦ r₀ * Real.cos (α₀ + ε * t / r₀) :=
        funext fun t ↦ (hsol_polar t).1
      have hY_eq : zeroGaussSolY (x 0) (y 0) (θ 0) = fun t ↦ r₀ * Real.sin (α₀ + ε * t / r₀) :=
        funext fun t ↦ (hsol_polar t).2
      rw [hX_eq, hY_eq, verticallyInvariantSurface_circle_eq_cylinder hr₀_pos hε, hr₀_sq]
  · refine Or.inr ⟨ha0, solution_domain_subset_zeroGaussOpenInterval h hs h0,
        zeroGaussOpenInterval_ne_univ ha0, ?_, ?_, ?_⟩
    · exact fun t ht ↦ zeroGauss_polar_coords h hs h0 ht
    · exact fun hs_open ↦ not_isClosed_and_not_isComplete_of_isOpen h hs h0 ha0 hs_open
    · intro hs_eq
      have hmax : IsFlatE2ZeroGauss x y θ (zeroGaussOpenInterval a r₀Sq) := hs_eq ▸ h
      have h0max : (0 : ℝ) ∈ zeroGaussOpenInterval a r₀Sq := hs_eq ▸ h0
      simpa only [hs_eq] using finite_length_curvature_blowup_of_maximal_zeroGauss hmax h0max ha0

end PolarAndIncompleteness

end Papers.arxiv_2307_14716
