module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some generalizations of
   Hadamard's inversion theorem beyond differentiability", arXiv:2309.12277v1,
   https://arxiv.org/abs/2309.12277v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2309_12277.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.VariationalAnalysis.Coderivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2309_12277.CoderivativeRegularity
import Papers.arxiv_2309_12277.Section2A

/-!
# Metric Injectivity, Strong Regularity, and Global Inversion via Estimators

Formalization of Section 2.2 (`Pall2.tex:613-1248`) of Amos Uderzo, *"On some generalizations of
Hadamard's inversion theorem beyond differentiability"* (`arXiv:2309.12277`, `Pall2.tex`):
metric injectivity remarks, linear and positively homogeneous scalar examples, stability under
Lipschitz perturbations (`pro:minjsta`, `ex:minjlinmap`, `cor:minjest`), global inversion
(`pro:gloinvest`, `thm:gloinvest`, Corollary), strong regularity (`def:strreg`, `eq:lipreglop`,
`pro:strrelchar`), and example `ex:gloinvnotlip`.

## Main declarations

- `Papers.«arxiv-2309.12277».injBound_eq_liminf`, `linear_metricallyInjective_tfae`,
  `injBound_linear_eq_infEDist_sphere`, `lopBound_linear_eq_infEDist_adjoint_sphere`,
  `ker_orthogonal_eq_range_adjoint`, `phScalarFun`, `phScalarFun_metricallyInjective_tfae`,
  `injBound_phScalarFun_zero`, `isMetricallyInjectiveAround_add`,
  `cube_injective_not_metricallyInjective_around_zero`,
  `isMetricallyInjectiveAround_of_isStrictMuEstimator`,
  `globallyInvertible_of_estimators_minj_lop`,
  `stronglyRegular_iff_exists_lipschitz_localInverse`,
  `isStronglyRegularAround_iff_metricallyRegular_and_metricallyInjective`,
  `globallyInvertible_of_stronglyRegular_estimators`,
  `globallyInvertible_of_strictFirstOrderApprox`, `nonLipExampleFun`, `nonLipExampleInv`,
  `nonLipEstimator`, `nonLipExampleFun_globallyInvertible_via_thm`

## Source correspondence

Corresponds to `Pall2.tex:613-1248` (`arXiv:2309.12277`).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2309_12277

private lemma pos_of_lt_ofReal {a : ℝ≥0∞} {x : ℝ} (h : a < ENNReal.ofReal x) : 0 < x := by
  by_contra! hx; rw [ENNReal.ofReal_eq_zero.mpr hx] at h; exact not_lt_zero h

private lemma le_of_forall_lt_ofReal {a b : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < a → ENNReal.ofReal r ≤ b) : a ≤ b := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0; · exact zero_le
  exact (ENNReal.ofReal_toReal hc.ne_top).symm.trans_le <| h c.toReal (ENNReal.toReal_pos
    hc0 hc.ne_top) (by simpa [ENNReal.ofReal_toReal hc.ne_top] using hc)

private lemma ofReal_le_lipBound_of_slope {g : ℝ → ℝ} {x K : ℝ}
    (hslope : ∀ r > (0 : ℝ), ∃ y ∈ Metric.ball x r, y ≠ x ∧ K * ‖y - x‖ ≤ ‖g y - g x‖) :
    ENNReal.ofReal K ≤ lipBound g x := by
  rw [lipBound_def]; refine le_sInf fun q ⟨ℓ, hℓ, hq⟩ ↦ hq ▸ ?_
  obtain ⟨_, U, hU, hlipU⟩ := isLocallyLipschitzWithAt_iff.mp hℓ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU; obtain ⟨y, hy_b, hyx, hK_bd⟩ := hslope r hr
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right (hK_bd.trans
    (hlipU y (hball hy_b) x (mem_of_mem_nhds hU))) (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)))

/-! ### 1. Metric Injectivity Remarks (`Pall2.tex:629-642`) -/

section MetricInjectivityRemarks

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Every mapping metrically injective around `xBar` is locally injective around `xBar`
(`Pall2.tex:630-632`). -/
theorem isLocallyInjectiveAt_of_isMetricallyInjectiveAround {f : E → F} {xBar : E}
    (h : isMetricallyInjectiveAround f xBar) : ∃ U ∈ 𝓝 xBar, Set.InjOn f U := by
  obtain ⟨β, hβ⟩ := isMetricallyInjectiveAround_iff.mp h
  obtain ⟨_, δ, hδ, hinj⟩ := isMetricallyInjectiveWithAround_iff.mp hβ
  refine ⟨Metric.closedBall xBar δ, Metric.closedBall_mem_nhds xBar hδ, fun x₁ hx₁ x₂ hx₂ hf ↦ ?_⟩
  have hle := hinj x₁ hx₁ x₂ hx₂; rw [hf, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (by nlinarith [isMetricallyInjectiveWithAround_pos hβ]))

/-- If `f` is metrically injective around every point, then `f` is locally injective. -/
theorem isLocallyInjective_of_forall_isMetricallyInjectiveAround {f : E → F}
    (h : ∀ x : E, isMetricallyInjectiveAround f x) : isLocallyInjective f :=
  isLocallyInjective_iff.mpr fun x ↦ isLocallyInjectiveAt_of_isMetricallyInjectiveAround (h x)

/-- Exact `liminf` displacement-rate characterization of `injBound` (`Pall2.tex:635-641`). -/
theorem injBound_eq_liminf (f : E → F) (xBar : E) :
    injBound f xBar = Filter.liminf
      (fun p : E × E ↦ ENNReal.ofReal (‖f p.1 - f p.2‖ / ‖p.1 - p.2‖))
      ((𝓝 xBar ×ˢ 𝓝 xBar) ⊓ Filter.principal {p : E × E | p.1 ≠ p.2}) := by
  refine le_antisymm ?_ (le_of_forall_lt_ofReal fun r hr_pos hc ↦ ?_)
  · rw [injBound_def]; refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨_, δ, hδ, hinj⟩ := isMetricallyInjectiveWithAround_iff.mp hβ
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_; rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.prod_mem_prod (Metric.closedBall_mem_nhds xBar hδ)
      (Metric.closedBall_mem_nhds xBar hδ)] with p hp hne
    exact ENNReal.ofReal_le_ofReal
      ((le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr (hinj p.1 hp.1 p.2 hp.2))
  · obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp
      (Filter.eventually_inf_principal.mp (Filter.eventually_lt_of_lt_liminf hc))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
    refine ofReal_le_injBound (isMetricallyInjectiveWithAround_iff.mpr
      ⟨hr_pos, δ / 2, half_pos hδ, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩)
    rcases eq_or_ne x₁ x₂ with rfl | hne; · simp
    have hlt := hsub (Set.mk_mem_prod
      (hball (Metric.closedBall_subset_ball (half_lt_self hδ) hx₁)).1
      (hball (Metric.closedBall_subset_ball (half_lt_self hδ) hx₂)).2) hne
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp
      (le_of_not_gt fun hgt ↦ hlt.not_ge (ENNReal.ofReal_le_ofReal hgt.le))

end MetricInjectivityRemarks

/-! ### 2. Linear Mappings Example (`Pall2.tex:644-710`) -/

section GeneralNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local metric injectivity of a continuous linear map implies global metric injectivity with the
same constant. -/
theorem isGloballyMetricallyInjectiveWith_of_around_linear {β : ℝ} {l : E →L[ℝ] F} {x : E}
    (h : isMetricallyInjectiveWithAround β l x) : isGloballyMetricallyInjectiveWith β l := by
  obtain ⟨hβ, δ, hδ, hinj⟩ := isMetricallyInjectiveWithAround_iff.mp h
  refine isGloballyMetricallyInjectiveWith_iff.mpr ⟨hβ, fun x₁ x₂ ↦ ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | _; · simp
  let t : ℝ := δ / (‖x₁ - x₂‖ + 1); have ht_pos : 0 < t := div_pos hδ (by positivity)
  have hle := hinj (x + t • (x₁ - x₂)) (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x₁ - x₂)]) x (Metric.mem_closedBall_self hδ.le)
  rw [add_sub_cancel_left, map_add, map_smul, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_of_nonneg ht_pos.le, map_sub] at hle
  exact le_of_mul_le_mul_left (by linarith : t * (β * ‖x₁ - x₂‖) ≤ t * ‖l x₁ - l x₂‖) ht_pos

/-- Any continuous linear map metrically injective around a point is globally injective. -/
theorem injective_of_isMetricallyInjectiveAround_linear {l : E →L[ℝ] F} {x : E}
    (h : isMetricallyInjectiveAround l x) : Function.Injective l := by
  obtain ⟨β, hβ⟩ := isMetricallyInjectiveAround_iff.mp h
  obtain ⟨hβ_pos, hglob⟩ := isGloballyMetricallyInjectiveWith_iff.mp
    (isGloballyMetricallyInjectiveWith_of_around_linear hβ)
  refine (injective_iff_map_eq_zero l).mpr fun v hv ↦ norm_le_zero_iff.mp ?_
  have h0 := hglob v 0; rw [sub_zero, hv, map_zero, sub_zero, norm_zero] at h0; nlinarith

/-- Necessary dimensional condition `dim E ≤ dim F` (`Pall2.tex:646-650`). -/
theorem finrank_le_of_isMetricallyInjectiveAround_linear [FiniteDimensional ℝ F]
    {l : E →L[ℝ] F} {x : E} (h : isMetricallyInjectiveAround l x) :
    Module.finrank ℝ E ≤ Module.finrank ℝ F :=
  LinearMap.finrank_le_finrank_of_injective (injective_of_isMetricallyInjectiveAround_linear h)

/-- `injBound l x = globalInjBound l` for any continuous linear map `l` (`Pall2.tex:692-693`). -/
theorem injBound_linear_eq_globalInjBound (l : E →L[ℝ] F) (x : E) :
    injBound l x = globalInjBound l := by
  refine le_antisymm ?_ (globalInjBound_le_injBound l x); rw [injBound_def]
  exact sSup_le fun _ ⟨β, hβ, heq⟩ ↦
    heq ▸ ofReal_le_globalInjBound (isGloballyMetricallyInjectiveWith_of_around_linear hβ)

/-- `globalInjBound l = Metric.infEDist 0 (l '' Metric.sphere 0 1)` (`Pall2.tex:693-695`). -/
theorem globalInjBound_linear_eq_infEDist_sphere (l : E →L[ℝ] F) :
    globalInjBound l = Metric.infEDist (0 : F) (l '' Metric.sphere (0 : E) 1) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [eq_top_iff.mpr <| le_of_forall_lt_ofReal fun r hr _ ↦ ofReal_le_globalInjBound
      (isGloballyMetricallyInjectiveWith_iff.mpr ⟨hr, fun x₁ x₂ ↦ by
        simp [Subsingleton.elim x₁ x₂]⟩), show Metric.sphere (0 : E) 1 = ∅ by
      ext u; simp [Subsingleton.elim u 0], Set.image_empty, Metric.infEDist_empty]
  · refine le_antisymm ?_ (le_of_forall_lt_ofReal fun r hr_pos hc ↦ ofReal_le_globalInjBound
      (isGloballyMetricallyInjectiveWith_iff.mpr ⟨hr_pos, fun x₁ x₂ ↦ ?_⟩))
    · rw [globalInjBound_def]; refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
      refine le_infEDist.mpr ?_; rintro _ ⟨u, hu, rfl⟩
      have hle := (isGloballyMetricallyInjectiveWith_iff.mp hβ).2 u 0
      rw [sub_zero, map_zero, sub_zero, mem_sphere_zero_iff_norm.mp hu, mul_one] at hle
      simpa [edist_dist, dist_zero_left] using ENNReal.ofReal_le_ofReal hle
    · rcases eq_or_ne x₁ x₂ with rfl | hne; · simp
      have hnorm_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hed := hc.le.trans (Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem l
        (show ‖x₁ - x₂‖⁻¹ • (x₁ - x₂) ∈ Metric.sphere (0 : E) 1 by
          simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'])))
      rw [edist_dist, dist_zero_left, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), map_sub,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed
      exact (mul_le_mul_of_nonneg_right hed (norm_nonneg _)).trans_eq
        (by field_simp [hnorm_pos.ne'])

/-- `injBound l x = Metric.infEDist 0 (l '' Metric.sphere 0 1)` (`Pall2.tex:692-695`). -/
theorem injBound_linear_eq_infEDist_sphere (l : E →L[ℝ] F) (x : E) :
    injBound l x = Metric.infEDist (0 : F) (l '' Metric.sphere (0 : E) 1) :=
  (injBound_linear_eq_globalInjBound l x).trans (globalInjBound_linear_eq_infEDist_sphere l)

/-- Characterization of metric injectivity of a continuous linear map (`Pall2.tex:652-664`). -/
theorem linear_metricallyInjective_tfae (l : E →L[ℝ] F) : List.TFAE
    [∃ β, isGloballyMetricallyInjectiveWith β l, isMetricallyInjectiveAround l 0,
     0 < Metric.infEDist (0 : F) (l '' Metric.sphere (0 : E) 1)] := by
  tfae_have 1 → 2 := fun ⟨β, hβ⟩ ↦
    isMetricallyInjectiveAround_iff.mpr ⟨β, hβ.isMetricallyInjectiveWithAround 0⟩
  tfae_have 2 → 3 := fun h ↦ injBound_linear_eq_infEDist_sphere l 0 ▸ (injBound_pos_iff l 0).mpr h
  tfae_have 3 → 1 := fun hpos ↦ by
    rw [← globalInjBound_linear_eq_infEDist_sphere, globalInjBound_def] at hpos
    obtain ⟨_, ⟨β, hβ, rfl⟩, _⟩ := lt_sSup_iff.mp hpos; exact ⟨β, hβ⟩
  tfae_finish

/-- In finite dimensions, a linear map is injective iff it is metrically injective around `0`
(`Pall2.tex:646-650`). -/
theorem linear_injective_iff_isMetricallyInjectiveAround_zero [FiniteDimensional ℝ E]
    (l : E →L[ℝ] F) : Function.Injective l ↔ isMetricallyInjectiveAround l 0 := by
  refine ⟨fun hinj ↦ ?_, injective_of_isMetricallyInjectiveAround_linear⟩
  rw [show isMetricallyInjectiveAround l 0 ↔
      0 < Metric.infEDist (0 : F) (l '' Metric.sphere (0 : E) 1) from
    (linear_metricallyInjective_tfae l).out 2 3]
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [show Metric.sphere (0 : E) 1 = ∅ by ext u; simp [Subsingleton.elim u 0]]
  · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) l.continuous.norm.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
    have hlu₀_pos : 0 < ‖l u₀‖ := norm_pos_iff.mpr fun h0 ↦ hu₀_ne (hinj (by simpa using h0))
    refine (ENNReal.ofReal_pos.mpr hlu₀_pos).trans_le (le_infEDist.mpr fun y ⟨u, hu, hy⟩ ↦ ?_)
    rw [← hy, edist_dist, dist_zero_left]; exact ENNReal.ofReal_le_ofReal (hmin hu)

end GeneralNormed

section LinearInnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma covBound_linear_le_infEDist_adjoint_sphere (l : E →L[ℝ] F) (x : E) :
    covBound l x ≤
      Metric.infEDist (0 : E) (ContinuousLinearMap.adjoint l '' Metric.sphere (0 : F) 1) := by
  rw [covBound_def]; refine sSup_le ?_; rintro _ ⟨α, hα, rfl⟩
  obtain ⟨hα_pos, hcov⟩ := coveringAt_iff.mp hα; obtain ⟨r, hr, hsub⟩ := hcov 1 zero_lt_one
  refine le_infEDist.mpr ?_; rintro u ⟨w, hw, rfl⟩
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  obtain ⟨z, hz_ball, hlz⟩ := hsub (show l x + (α * r) • w ∈ Metric.closedBall (l x) (α * r) by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
      Real.norm_of_nonneg (mul_nonneg hα_pos.le hr.1.le)])
  have h1 : α * r = ⟪ContinuousLinearMap.adjoint l w, z - x⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hlz, add_sub_cancel_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
  have hcs : α * r ≤ ‖ContinuousLinearMap.adjoint l w‖ * r := h1 ▸
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball) (norm_nonneg _))
  simpa [edist_dist, dist_zero_left] using
    ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hcs hr.1)

/-- Exact Banach constant / linear openness bound (`Pall2.tex:696-703`):
`lopBound l x = Metric.infEDist 0 (ContinuousLinearMap.adjoint l '' Metric.sphere 0 1)`. -/
theorem lopBound_linear_eq_infEDist_adjoint_sphere (l : E →L[ℝ] F) (x : E) :
    lopBound l x =
      Metric.infEDist (0 : E) (ContinuousLinearMap.adjoint l '' Metric.sphere (0 : F) 1) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · rw [eq_top_iff.mpr <| le_of_forall_lt_ofReal fun r hr _ ↦ ofReal_le_lopBound
      (isLinearlyOpenAtRateAround_iff.mpr ⟨hr, Set.univ, Filter.univ_mem, Set.univ,
        Filter.univ_mem, fun z _ r' hr' y _ ↦ ⟨z, Metric.mem_ball_self hr',
          Subsingleton.elim (l z) y⟩⟩), show Metric.sphere (0 : F) 1 = ∅ by
      ext w; simp [Subsingleton.elim w 0], Set.image_empty, Metric.infEDist_empty]
  · refine le_antisymm ((lopBound_le_covBound l x).trans
        (covBound_linear_le_infEDist_adjoint_sphere l x))
      (le_of_forall_lt_ofReal fun r hr_pos hc ↦ ?_)
    refine ofReal_le_lopBound_of_innerRegularCoderivative_bound
      Filter.univ_mem l.continuous.continuousOn hr_pos fun z _ w hw u hu ↦ ?_
    rw [VariationalAnalysis.innerRegularCoderivative_singleton_eq_singleton_adjoint_of_hasFDerivAt
      (l.hasFDerivAt (x := z)) w, Set.mem_singleton_iff] at hu; subst hu
    have hed := hc.le.trans (Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem _ hw))
    rw [edist_dist, dist_zero_left] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hed

/-- `lopBound l x = lopBound l 0` for a linear map (`Pall2.tex:701`). -/
theorem lopBound_linear_eq_zero (l : E →L[ℝ] F) (x : E) : lopBound l x = lopBound l 0 := by
  simp only [lopBound_linear_eq_infEDist_adjoint_sphere]

/-- `lopBound l 0 = covBound l 0` for a linear map (`Pall2.tex:701`). -/
theorem lopBound_linear_eq_covBound_zero (l : E →L[ℝ] F) : lopBound l 0 = covBound l 0 :=
  le_antisymm (lopBound_le_covBound l 0) <|
    (covBound_linear_le_infEDist_adjoint_sphere l 0).trans_eq
      (lopBound_linear_eq_infEDist_adjoint_sphere l 0).symm

/-- Annihilator identity `(ker l)ᗮ = range l†` (`Pall2.tex:707-709`). -/
theorem ker_orthogonal_eq_range_adjoint (l : E →L[ℝ] F) : (LinearMap.ker (l : E →ₗ[ℝ] F))ᗮ =
    LinearMap.range (ContinuousLinearMap.adjoint l : F →ₗ[ℝ] E) :=
  LinearMap.orthogonal_ker (l : E →ₗ[ℝ] F)

end LinearInnerProduct

/-! ### 3. Positively Homogeneous Scalar Functions (`Pall2.tex:712-749`) -/

/-- Piecewise linear positively homogeneous scalar function with slopes `θp` on `[0, ∞)` and
`θm` on `(-∞, 0)` (`Pall2.tex:715-722`). -/
noncomputable def phScalarFun (θp θm x : ℝ) : ℝ := if 0 ≤ x then θp * x else θm * x

theorem phScalarFun_def (θp θm x : ℝ) :
    phScalarFun θp θm x = if 0 ≤ x then θp * x else θm * x := by rfl

@[simp] theorem phScalarFun_apply (θp θm x : ℝ) :
    phScalarFun θp θm x = if 0 ≤ x then θp * x else θm * x := by rfl

theorem phScalarFun_of_nonneg {θp θm x : ℝ} (hx : 0 ≤ x) :
    phScalarFun θp θm x = θp * x := by rw [phScalarFun_apply, ite_eq_left hx]

theorem phScalarFun_of_neg {θp θm x : ℝ} (hx : x < 0) :
    phScalarFun θp θm x = θm * x := by rw [phScalarFun_apply, ite_eq_right hx.not_ge]

private lemma neg_phScalarFun (θp θm : ℝ) : -phScalarFun θp θm = phScalarFun (-θp) (-θm) := by
  ext x; rw [Pi.neg_apply, phScalarFun_apply, phScalarFun_apply]; split_ifs <;> ring

/-- `phScalarFun θp θm` is positively homogeneous (`Pall2.tex:713`). -/
theorem isPositivelyHomogeneous_phScalarFun (θp θm : ℝ) :
    isPositivelyHomogeneous (phScalarFun θp θm) := by
  rw [isPositivelyHomogeneous_iff]; intro lam hlam x
  rcases eq_or_lt_of_le hlam with rfl | hpos; · simp
  rcases le_or_gt 0 x with hx | hx <;> [simp [hx, mul_nonneg hlam hx, smul_eq_mul];
    simp [hx.not_ge, (mul_neg_of_pos_of_neg hpos hx).not_ge, smul_eq_mul]] <;> ring

/-- `phScalarFun θp θm` is continuous on `ℝ` (`Pall2.tex:713`). -/
theorem continuous_phScalarFun (θp θm : ℝ) : Continuous (phScalarFun θp θm) := by
  rw [show phScalarFun θp θm = fun x : ℝ ↦ if (0 : ℝ) ≤ x then θp * x else θm * x from
    funext (phScalarFun_def θp θm)]
  exact Continuous.if_le (continuous_const.mul continuous_id) (continuous_const.mul continuous_id)
    continuous_const continuous_id fun x hx ↦ by simp [← hx]

private lemma isGloballyMetricallyInjectiveWith_phScalarFun {θp θm : ℝ} (hpos : 0 < θm * θp) :
    isGloballyMetricallyInjectiveWith (min |θp| |θm|) (phScalarFun θp θm) := by
  wlog hp : 0 < θp generalizing θp θm
  · obtain ⟨hpos', hbd⟩ := isGloballyMetricallyInjectiveWith_iff.mp
      (this (θp := -θp) (θm := -θm) (by nlinarith)
        (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) fun h0 ↦ by simp [h0] at hpos)))
    rw [abs_neg, abs_neg] at hpos' hbd
    exact isGloballyMetricallyInjectiveWith_iff.mpr ⟨hpos', fun x₁ x₂ ↦ by
      simpa only [← neg_phScalarFun, Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hbd x₁ x₂⟩
  have hm : 0 < θm := by nlinarith [mul_pos_iff.mp hpos]
  refine isGloballyMetricallyInjectiveWith_iff.mpr ⟨by positivity, fun x₁ x₂ ↦ ?_⟩
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [norm_sub_rev x₁ x₂, norm_sub_rev (phScalarFun θp θm x₁)]
    exact this x₂ x₁ (le_of_not_ge hle)
  have hsub : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hm, abs_sub_comm x₁ x₂,
    abs_sub_comm (phScalarFun θp θm x₁), abs_of_nonneg hsub]
  rcases le_or_gt 0 x₁ with hx₁ | hx₁ <;> rcases le_or_gt 0 x₂ with hx₂ | hx₂
  · rw [phScalarFun_of_nonneg hx₁, phScalarFun_of_nonneg hx₂, ← mul_sub,
      abs_of_nonneg (mul_nonneg hp.le hsub)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hsub
  · linarith
  · rw [phScalarFun_of_neg hx₁, phScalarFun_of_nonneg hx₂, abs_of_nonneg (by nlinarith)]
    nlinarith [min_le_left θp θm, min_le_right θp θm]
  · rw [phScalarFun_of_neg hx₁, phScalarFun_of_neg hx₂, ← mul_sub,
      abs_of_nonneg (mul_nonneg hm.le hsub)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hsub

private lemma phScalarFun_pos_mul_of_injOn_nhds {θp θm : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (hinj : Set.InjOn (phScalarFun θp θm) U) : 0 < θm * θp := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have h0U : (0 : ℝ) ∈ U := mem_of_mem_nhds hU; have hr2 : 0 < r / 2 := half_pos hr
  have ball_mem {z : ℝ} (hz : |z| < r) : z ∈ U := hball (by simpa [Real.dist_eq] using hz)
  have hθp_ne : θp ≠ 0 := fun h0 ↦ hr2.ne' <|
    hinj (ball_mem (by rw [abs_of_pos hr2]; exact half_lt_self hr)) h0U (by simp [h0, hr2.le])
  have hθm_ne : θm ≠ 0 := fun h0 ↦ hr2.ne' <| neg_eq_zero.mp <|
    hinj (ball_mem (by rw [abs_neg, abs_of_pos hr2]; exact half_lt_self hr)) h0U
      (by rw [phScalarFun_of_neg (neg_lt_zero.mpr hr2), phScalarFun_of_nonneg le_rfl, h0]; ring)
  by_contra! hle
  have hneg : θm * θp < 0 := lt_of_le_of_ne hle (mul_ne_zero hθm_ne hθp_ne)
  wlog hp_pos : 0 < θp generalizing θp θm
  · refine this (fun a ha b hb hab ↦ hinj ha hb ?_) (neg_ne_zero.mpr hθp_ne)
      (neg_ne_zero.mpr hθm_ne) (by linarith) (by nlinarith)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp_pos) hθp_ne))
    simpa only [← neg_phScalarFun, Pi.neg_apply, neg_inj] using hab
  · have hm_neg : θm < 0 := by nlinarith [mul_neg_iff.mp hneg]
    let den : ℝ := θp - θm + 1; have hden : 0 < den := by dsimp [den]; linarith
    let x₁ : ℝ := (r / 2) * (-θm) / den; let x₂ : ℝ := -(r / 2) * θp / den
    have hx₁_pos : 0 < x₁ := div_pos (mul_pos hr2 (neg_pos.mpr hm_neg)) hden
    have hx₂_neg : x₂ < 0 := div_neg_of_neg_of_pos (by nlinarith) hden
    linarith [hinj (ball_mem <| by rw [abs_of_pos hx₁_pos]; exact
        ((div_lt_iff₀ hden).mpr (by dsimp [den]; nlinarith)).trans (half_lt_self hr))
      (ball_mem <| by
        rw [abs_of_neg hx₂_neg, show -x₂ = (r / 2) * θp / den by dsimp [x₂]; ring]
        exact ((div_lt_iff₀ hden).mpr (by dsimp [den]; nlinarith)).trans (half_lt_self hr))
      (by rw [phScalarFun_of_nonneg hx₁_pos.le, phScalarFun_of_neg hx₂_neg]
          dsimp [x₁, x₂]; ring)]

private lemma strictMono_phScalarFun_of_pos {θp θm : ℝ} (hm : 0 < θm) (hp : 0 < θp) :
    StrictMono (phScalarFun θp θm) := fun x₁ x₂ hlt ↦ by
  rcases le_or_gt 0 x₁ with hx₁ | hx₁ <;> rcases le_or_gt 0 x₂ with hx₂ | hx₂
  · rw [phScalarFun_of_nonneg hx₁, phScalarFun_of_nonneg hx₂]; gcongr
  · linarith
  · rw [phScalarFun_of_neg hx₁, phScalarFun_of_nonneg hx₂]
    exact (mul_neg_of_pos_of_neg hm hx₁).trans_le (mul_nonneg hp.le hx₂)
  · rw [phScalarFun_of_neg hx₁, phScalarFun_of_neg hx₂]; gcongr

/-- Five-way characterization of metric injectivity for `phScalarFun θp θm`
(`Pall2.tex:724-730`, `\label{in:monotthetacond}`). -/
theorem phScalarFun_metricallyInjective_tfae (θp θm : ℝ) : List.TFAE
    [isMetricallyInjectiveAround (phScalarFun θp θm) 0,
     ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn (phScalarFun θp θm) U, Function.Injective (phScalarFun θp θm),
     StrictMono (phScalarFun θp θm) ∨ StrictAnti (phScalarFun θp θm), 0 < θm * θp] := by
  tfae_have 1 → 2 := isLocallyInjectiveAt_of_isMetricallyInjectiveAround
  tfae_have 2 → 5 := fun ⟨_, hU, hinj⟩ ↦ phScalarFun_pos_mul_of_injOn_nhds hU hinj
  tfae_have 5 → 4 := fun hpos ↦ (mul_pos_iff.mp hpos).elim
    (fun ⟨hm, hp⟩ ↦ Or.inl (strictMono_phScalarFun_of_pos hm hp)) fun ⟨hm, hp⟩ ↦ Or.inr <| by
      have heq : (fun x ↦ -phScalarFun (-θp) (-θm) x) = phScalarFun θp θm := by
        ext x; rw [← Pi.neg_apply, neg_phScalarFun, neg_neg, neg_neg]
      exact heq ▸ (strictMono_phScalarFun_of_pos (neg_pos.mpr hm) (neg_pos.mpr hp)).neg
  tfae_have 4 → 3 := fun h ↦ h.elim StrictMono.injective StrictAnti.injective
  tfae_have 3 → 2 := fun hinj ↦ ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h ↦ hinj h⟩
  tfae_have 5 → 1 := fun hpos ↦ isMetricallyInjectiveAround_iff.mpr ⟨min |θp| |θm|,
    (isGloballyMetricallyInjectiveWith_phScalarFun hpos).isMetricallyInjectiveWithAround 0⟩
  tfae_finish

/-- Exact metric injection bound of `phScalarFun θp θm` around `0` (`Pall2.tex:739-740`). -/
theorem injBound_phScalarFun_zero {θp θm : ℝ} (hpos : 0 < θm * θp) :
    injBound (phScalarFun θp θm) 0 = ENNReal.ofReal (min |θp| |θm|) := by
  refine le_antisymm ?_ ((globalInjBound_le_injBound _ 0).trans'
    (ofReal_le_globalInjBound (isGloballyMetricallyInjectiveWith_phScalarFun hpos)))
  rw [injBound_def]; refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨_, δ, hδ, hinj⟩ := isMetricallyInjectiveWithAround_iff.mp hβ
  have hp := hinj δ (by simp [abs_of_pos hδ]) 0 (Metric.mem_closedBall_self hδ.le)
  have hm := hinj (-δ) (by simp [abs_of_pos hδ]) 0 (Metric.mem_closedBall_self hδ.le)
  simp only [sub_zero, phScalarFun_of_nonneg hδ.le, phScalarFun_of_neg (neg_lt_zero.mpr hδ),
    phScalarFun_of_nonneg le_rfl, mul_zero, Real.norm_eq_abs, abs_of_pos hδ, abs_neg, abs_mul]
    at hp hm
  exact ENNReal.ofReal_le_ofReal
    (le_min (le_of_mul_le_mul_right (by linarith) hδ) (le_of_mul_le_mul_right (by linarith) hδ))

/-- `phScalarFun θp θm` is sublinear iff `θm ≤ θp`. -/
theorem isSublinear_phScalarFun_iff (θp θm : ℝ) :
    Subadditive.IsSublinear (phScalarFun θp θm) ↔ θm ≤ θp := by
  rw [Subadditive.isSublinear_iff]; refine ⟨fun ⟨hsub, _⟩ ↦ ?_, fun hle ↦ ⟨?_, fun c x hc ↦ ?_⟩⟩
  · have h1 := hsub 1 (-1)
    rw [add_neg_cancel, phScalarFun_of_nonneg le_rfl, phScalarFun_of_nonneg zero_le_one,
      phScalarFun_of_neg (by norm_num : (-1 : ℝ) < 0)] at h1; linarith
  · rw [subadditive_iff]; intro x y
    have hmax (z : ℝ) : phScalarFun θp θm z = max (θp * z) (θm * z) := by
      rcases le_or_gt 0 z with hz | hz
      · rw [phScalarFun_of_nonneg hz, max_eq_left (mul_le_mul_of_nonneg_right hle hz)]
      · rw [phScalarFun_of_neg hz, max_eq_right (mul_le_mul_of_nonpos_right hle hz.le)]
    rw [hmax, hmax, hmax, mul_add, mul_add]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  · simpa [smul_eq_mul] using
      (isPositivelyHomogeneous_iff.mp (isPositivelyHomogeneous_phScalarFun θp θm)) c hc x

/-- `-phScalarFun θp θm` is sublinear (i.e. `phScalarFun θp θm` is superlinear) iff `θp ≤ θm`. -/
theorem isSublinear_neg_phScalarFun_iff (θp θm : ℝ) :
    Subadditive.IsSublinear (-phScalarFun θp θm) ↔ θp ≤ θm := by
  rw [neg_phScalarFun, isSublinear_phScalarFun_iff, neg_le_neg_iff]

/-- Exact convex subdifferential of `phScalarFun θp θm` at `0` (`Pall2.tex:731-736`). -/
theorem subdifferential_phScalarFun_zero (θp θm : ℝ) :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (phScalarFun θp θm x : EReal)) 0 =
      Set.Icc θm θp := by
  ext y; rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [phScalarFun_of_nonneg le_rfl, mul_zero, zero_add, sub_zero, LinearMap.mul_apply',
    Set.mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ x' ↦ ?_⟩
  · have hm := h (-1); rw [phScalarFun_of_neg (by norm_num : (-1 : ℝ) < 0)] at hm; linarith
  · have hp := h 1; rw [phScalarFun_of_nonneg zero_le_one] at hp; linarith
  · rcases le_or_gt 0 x' with hx' | hx'
    · rw [phScalarFun_of_nonneg hx', mul_comm θp x']; exact mul_le_mul_of_nonneg_left hhi hx'
    · rw [phScalarFun_of_neg hx', mul_comm θm x']; exact mul_le_mul_of_nonpos_left hlo hx'.le

/-- Membership in the concave superdifferential `-∂(-f)(xBar)` of a real scalar function. -/
theorem mem_neg_subdifferential_neg_iff {f : ℝ → ℝ} {xBar y : ℝ} :
    y ∈ -TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (-f x : EReal)) xBar ↔
      ∀ x' : ℝ, f x' ≤ f xBar + (x' - xBar) * y := by
  rw [Set.mem_neg, show (fun x : ℝ ↦ (-f x : EReal)) = fun x ↦ (((-f) x : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_coe_iff]
  simp only [Pi.neg_apply, LinearMap.mul_apply', mul_neg]
  exact ⟨fun h x' ↦ by linarith [h x'], fun h x' ↦ by linarith [h x']⟩

/-- Exact concave superdifferential `-∂(-h)(0)` of `phScalarFun θp θm` at `0`
(`Pall2.tex:733-738`). -/
theorem superdifferential_phScalarFun_zero (θp θm : ℝ) :
    -TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (fun x : ℝ ↦ (-phScalarFun θp θm x : EReal)) 0 = Set.Icc θp θm := by
  rw [show (fun x : ℝ ↦ (-phScalarFun θp θm x : EReal)) = fun x : ℝ ↦
      (phScalarFun (-θp) (-θm) x : EReal) from
      funext fun x ↦ congrArg ((↑) : ℝ → EReal) (congrFun (neg_phScalarFun θp θm) x),
    subdifferential_phScalarFun_zero]
  ext y; simp only [Set.mem_neg, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma infEDist_zero_Icc_eq_ofReal_min {a b : ℝ} (hpos : 0 < a * b) (hle : a ≤ b) :
    (0 : ℝ) ∉ Set.Icc a b ∧
      Metric.infEDist (0 : ℝ) (Set.Icc a b) = ENNReal.ofReal (min |a| |b|) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ by rcases mul_pos_iff.mp hpos with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith, ?_⟩
  rcases mul_pos_iff.mp hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmin : min |a| |b| = a := by rw [abs_of_pos ha, abs_of_pos hb, min_eq_left hle]
    rw [hmin]; refine le_antisymm ((Metric.infEDist_le_edist_of_mem (s := Set.Icc a b)
      (x := (0 : ℝ)) (y := a) ⟨le_rfl, hle⟩).trans_eq (by
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs, abs_of_pos ha]))
      (le_infEDist.mpr fun y hy ↦ by
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs, abs_of_pos (ha.trans_le hy.1)]
        exact ENNReal.ofReal_le_ofReal hy.1)
  · have hmin : min |a| |b| = -b := by
      rw [abs_of_neg ha, abs_of_neg hb, min_eq_right (neg_le_neg hle)]
    rw [hmin]; refine le_antisymm ((Metric.infEDist_le_edist_of_mem (s := Set.Icc a b)
      (x := (0 : ℝ)) (y := b) ⟨hle, le_rfl⟩).trans_eq (by
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs, abs_of_neg hb]))
      (le_infEDist.mpr fun y hy ↦ by
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs, abs_of_neg (hy.2.trans_lt hb)]
        exact ENNReal.ofReal_le_ofReal (neg_le_neg hy.2))

/-- Subdifferential distance characterization of `injBound (phScalarFun θp θm) 0` in the sublinear
regimes `0 < θm ≤ θp` and `θm ≤ θp < 0` (`Pall2.tex:731-747`). -/
theorem injBound_phScalarFun_zero_sublinear {θp θm : ℝ} (hpos : 0 < θm * θp) (hle : θm ≤ θp) :
    let sub := TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (fun x : ℝ ↦ (phScalarFun θp θm x : EReal)) 0
    Subadditive.IsSublinear (phScalarFun θp θm) ∧ (0 : ℝ) ∉ sub ∧
      injBound (phScalarFun θp θm) 0 = Metric.infEDist (0 : ℝ) sub := by
  intro sub; have hsub_eq : sub = Set.Icc θm θp := subdifferential_phScalarFun_zero θp θm
  obtain ⟨h0, hd⟩ := infEDist_zero_Icc_eq_ofReal_min hpos hle
  refine ⟨(isSublinear_phScalarFun_iff θp θm).mpr hle, hsub_eq ▸ h0, ?_⟩
  rw [injBound_phScalarFun_zero hpos, hsub_eq, hd, min_comm]

/-- Superdifferential distance characterization of `injBound (phScalarFun θp θm) 0` in the
superlinear regimes `0 < θp ≤ θm` and `θp ≤ θm < 0` (`Pall2.tex:733-747`). -/
theorem injBound_phScalarFun_zero_superlinear {θp θm : ℝ} (hpos : 0 < θm * θp) (hle : θp ≤ θm) :
    let sup := -TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (fun x : ℝ ↦ (-phScalarFun θp θm x : EReal)) 0
    Subadditive.IsSublinear (-phScalarFun θp θm) ∧ (0 : ℝ) ∉ sup ∧
      injBound (phScalarFun θp θm) 0 = Metric.infEDist (0 : ℝ) sup := by
  intro sup; have hsup_eq : sup = Set.Icc θp θm := superdifferential_phScalarFun_zero θp θm
  obtain ⟨h0, hd⟩ := infEDist_zero_Icc_eq_ofReal_min (mul_comm θp θm ▸ hpos) hle
  refine ⟨(isSublinear_neg_phScalarFun_iff θp θm).mpr hle, hsup_eq ▸ h0, ?_⟩
  rw [injBound_phScalarFun_zero hpos, hsup_eq, hd]

/-! ### 4. Stability of Metric Injectivity and Estimators (`Pall2.tex:754-853`) -/

section MetricInjectivityStability

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Stability of metric injectivity under additive locally Lipschitz perturbations
(`Pall2.tex`, Proposition `\ref{pro:minjsta}`, `Pall2.tex:754-809`). -/
theorem isMetricallyInjectiveAround_add {g h : E → F} {xBar : E}
    (hg : isMetricallyInjectiveAround g xBar) (hlip : lipBound h xBar < injBound g xBar) :
    isMetricallyInjectiveAround (g + h) xBar ∧
      injBound g xBar - lipBound h xBar ≤ injBound (g + h) xBar := by
  have hstep {β ℓ : ℝ} (hlt : ℓ < β) (hgβ : isMetricallyInjectiveWithAround β g xBar)
      (hhℓ : isLocallyLipschitzWithAt ℓ h xBar) :
      isMetricallyInjectiveWithAround (β - ℓ) (g + h) xBar := by
    obtain ⟨_, δ₁, hδ₁, hinjg⟩ := isMetricallyInjectiveWithAround_iff.mp hgβ
    obtain ⟨_, δ₂, hδ₂, hliph⟩ := isLocallyLipschitzWithAt_iff_closedBall.mp hhℓ
    refine isMetricallyInjectiveWithAround_iff.mpr
      ⟨sub_pos.mpr hlt, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have htri := norm_sub_le ((g + h) x₁ - (g + h) x₂) (h x₁ - h x₂)
    rw [show ((g + h) x₁ - (g + h) x₂) - (h x₁ - h x₂) = g x₁ - g x₂ by simp; abel] at htri
    linarith [hinjg x₁ (Metric.closedBall_subset_closedBall (min_le_left _ _) hx₁) x₂
      (Metric.closedBall_subset_closedBall (min_le_left _ _) hx₂), hliph x₁
      (Metric.closedBall_subset_closedBall (min_le_right _ _) hx₁) x₂
      (Metric.closedBall_subset_closedBall (min_le_right _ _) hx₂),
      show (β - ℓ) * ‖x₁ - x₂‖ = β * ‖x₁ - x₂‖ - ℓ * ‖x₁ - x₂‖ by ring]
  have hinj_add : isMetricallyInjectiveAround (g + h) xBar := by
    rcases eq_or_ne (lipBound h xBar) 0 with h0 | _
    · obtain ⟨β₀, hβ₀⟩ := isMetricallyInjectiveAround_iff.mp hg
      have hβ_half := half_pos (isMetricallyInjectiveWithAround_pos hβ₀)
      exact isMetricallyInjectiveAround_iff.mpr ⟨β₀ - β₀ / 2, hstep
        (half_lt_self (isMetricallyInjectiveWithAround_pos hβ₀)) hβ₀
        (isLocallyLipschitzWithAt_of_lipBound_lt hβ_half.le
          (h0 ▸ ENNReal.ofReal_pos.mpr hβ_half))⟩
    · obtain ⟨r₁, _, hr₁_lo, hr₁_hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlip
      obtain ⟨r₂, _, hr₂_lo, hr₂_hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr₁_hi
      have hr₁ := pos_of_lt_ofReal hr₁_lo; have hr₂ := pos_of_lt_ofReal hr₂_lo
      exact isMetricallyInjectiveAround_iff.mpr ⟨r₂ - r₁, hstep
        ((ENNReal.ofReal_lt_ofReal_iff hr₂).mp hr₂_lo)
        (isMetricallyInjectiveWithAround_of_lt_injBound hr₂ hr₂_hi)
        (isLocallyLipschitzWithAt_of_lipBound_lt hr₁.le hr₁_lo)⟩
  refine ⟨hinj_add, le_of_forall_lt_ofReal fun r hr_pos hc ↦ ?_⟩
  obtain ⟨ℓ, _, hℓ_lo, hℓ_hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_of_not_ge fun hle ↦ hc.not_ge (tsub_le_iff_left.mpr (tsub_le_iff_right.mp hle)))
  have hℓ := pos_of_lt_ofReal hℓ_lo
  exact ofReal_le_injBound <| (add_sub_cancel_right r ℓ) ▸ hstep (by linarith : ℓ < r + ℓ)
    (isMetricallyInjectiveWithAround_of_lt_injBound (by positivity) (by
      rw [ENNReal.ofReal_add hr_pos.le hℓ.le]
      exact lt_of_not_ge fun hle ↦ hℓ_hi.not_ge (tsub_le_iff_left.mpr hle)))
    (isLocallyLipschitzWithAt_of_lipBound_lt hℓ.le hℓ_lo)

/-- Counterexample showing mere injectivity is not stable under arbitrarily small linear
perturbations (`Pall2.tex`, Example `\ref{ex:minjlinmap}`, `Pall2.tex:815-833`). -/
theorem cube_injective_not_metricallyInjective_around_zero :
    Function.Injective (fun x : ℝ ↦ x ^ 3) ∧
      ¬ isMetricallyInjectiveAround (fun x : ℝ ↦ x ^ 3) 0 ∧
      ∀ δ > (0 : ℝ), ∃ ζ ∈ Set.Ioo (0 : ℝ) δ,
        ¬ Set.InjOn (fun x : ℝ ↦ x ^ 3 - ζ ^ 2 * x) (Metric.closedBall 0 δ) ∧
          lipBound (fun x : ℝ ↦ -(ζ ^ 2 * x)) 0 = ENNReal.ofReal (ζ ^ 2) := by
  refine ⟨fun _ _ hxy ↦ (Odd.strictMono_pow (by decide : Odd 3)).injective hxy, ?_, ?_⟩
  · rw [isMetricallyInjectiveAround_iff]; rintro ⟨β, hβ⟩
    obtain ⟨hβ_pos, δ, hδ, hinj⟩ := isMetricallyInjectiveWithAround_iff.mp hβ
    let x : ℝ := min (δ / 2) (Real.sqrt (β / 2))
    have hx_pos : 0 < x := lt_min (half_pos hδ) (Real.sqrt_pos.mpr (half_pos hβ_pos))
    have hle := hinj x (Metric.mem_closedBall.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans (half_le_self hδ.le))) 0 (Metric.mem_closedBall_self hδ.le)
    simp only [sub_zero, zero_pow (by norm_num : 3 ≠ 0), Real.norm_eq_abs, abs_of_pos hx_pos,
      abs_of_pos (pow_pos hx_pos 3)] at hle
    nlinarith [mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hx_pos.le (min_le_right _ _)
      2).trans_eq (Real.sq_sqrt (half_pos hβ_pos).le)) hx_pos.le]
  · intro δ hδ; let ζ : ℝ := δ / 2
    refine ⟨ζ, ⟨half_pos hδ, half_lt_self hδ⟩, fun hinj ↦ (half_pos hδ).ne (hinj
      (Metric.mem_closedBall_self hδ.le) (Metric.mem_closedBall.mpr <| by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact (half_lt_self hδ).le)
      (by dsimp [ζ]; ring)), le_antisymm (lipBound_le_ofReal (isLocallyLipschitzWithAt_iff.mpr
        ⟨sq_nonneg ζ, Set.univ, Filter.univ_mem, fun x₁ _ x₂ _ ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, show -(ζ ^ 2 * x₁) - -(ζ ^ 2 * x₂) =
            -(ζ ^ 2) * (x₁ - x₂) by ring, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ζ)]⟩))
      (ofReal_le_lipBound_of_slope fun r hr ↦ ⟨r / 2, by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
        exact half_lt_self hr, (half_pos hr).ne', by
        rw [mul_zero, neg_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ζ), abs_of_pos (half_pos hr)]⟩)⟩

/-- Metric injectivity inherited from a strict `η`-estimator (`Pall2.tex`, Corollary
`\ref{cor:minjest}`, `Pall2.tex:839-848`). -/
theorem isMetricallyInjectiveAround_of_isStrictMuEstimator {η : ℝ} {f h : E → F} {xBar : E}
    (hest : isStrictMuEstimator η f h xBar) (hinj : ENNReal.ofReal η < injBound h xBar) :
    isMetricallyInjectiveAround f xBar ∧
      injBound h xBar - ENNReal.ofReal η ≤ injBound f xBar := by
  rw [isStrictMuEstimator_iff] at hest
  have hgh := isMetricallyInjectiveAround_add
    ((injBound_pos_iff h xBar).mp (lt_of_le_of_lt zero_le hinj)) (hest.2.2.trans_lt hinj)
  rw [add_sub_cancel] at hgh
  exact ⟨hgh.1, (tsub_le_tsub_left hest.2.2 (injBound h xBar)).trans hgh.2⟩

end MetricInjectivityStability

/-! ### 5. Global Inversion via Metric Injectivity and Openness Estimators (`pro:gloinvest`) -/

section PropositionGloinvest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hasLocallyClosedGraphAt_of_continuous_estimator {F : Type*} [NormedAddCommGroup F]
    {μ : ℝ} {f h : E → F} {x : E} (hf : Continuous f) (hest : isStrictMuEstimator μ f h x) :
    hasLocallyClosedGraphAt h x := by
  rw [isStrictMuEstimator_iff] at hest
  obtain ⟨U, hU, hsub_cont⟩ := continuousOn_nhds_of_isLocallyLipschitzWithAt
    (isLocallyLipschitzWithAt_of_lipBound_lt (by linarith [hest.1]) (hest.2.2.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hest.1])).mpr (lt_add_one μ))))
  exact hasLocallyClosedGraphAt_of_continuousOn_nhds hU
    ((hf.continuousOn.sub hsub_cont).congr fun z _ ↦ by simp)

/-- **Proposition `pro:gloinvest`** (`Pall2.tex:858-903`): global Lipschitz invertibility from
pointwise metric-injectivity estimators and a uniform linear-openness bound `σ_f > μ`. -/
theorem globallyInvertible_of_estimators_minj_lop {f : E → E} {h : E → E → E} {μ : ℝ}
    (hf : Continuous f) (hμ : 0 ≤ μ)
    (hinj_est : ∀ x : E, ∃ η ≥ (0 : ℝ), ∃ g : E → E,
      isStrictMuEstimator η f g x ∧ ENNReal.ofReal η < injBound g x)
    (hlop_est : ∀ x : E, isStrictMuEstimator μ f (h x) x)
    (hlop : ENNReal.ofReal μ < ⨅ x : E, lopBound (h x) x) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      ∀ y₁ y₂ : E, ‖finv y₁ - finv y₂‖ ≤
        ((⨅ x : E, lopBound (h x) x) - ENNReal.ofReal μ)⁻¹.toReal * ‖y₁ - y₂‖ := by
  let σ : ℝ≥0∞ := ⨅ x : E, lopBound (h x) x
  have hinj_loc : isLocallyInjective f := isLocallyInjective_of_forall_isMetricallyInjectiveAround
    fun x ↦ let ⟨_, _, _, hest, hlt⟩ := hinj_est x
      (isMetricallyInjectiveAround_of_isStrictMuEstimator hest hlt).1
  have hcov_of_lt {α : ℝ} (hα : 0 < α) (hlt : ENNReal.ofReal (α + μ) < σ) (x : E) :
      coveringAt α f x :=
    coveringAt_of_isStrictMuEstimator hα (hlop_est x) (hlt.trans_le (iInf_le _ x))
      (hasLocallyClosedGraphAt_of_continuous_estimator hf (hlop_est x))
  obtain ⟨q, _, hμ_lt_q, hq_lt_σ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlop
  have hq_pos := pos_of_lt_ofReal hμ_lt_q
  have hq_lt : μ < q := (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hμ_lt_q
  obtain ⟨finv, hleft, hright, _⟩ := globallyInvertible_of_continuous_locallyInjective_coveringAt
    hf hinj_loc (hcov_of_lt (half_pos (sub_pos.mpr hq_lt))
      (((ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (by linarith)).trans hq_lt_σ))
  have hrate {α : ℝ} (hα : 0 < α) (hlt : ENNReal.ofReal (α + μ) < σ) (y₁ y₂ : E) :
      ‖finv y₁ - finv y₂‖ ≤ α⁻¹ * ‖y₁ - y₂‖ := by
    obtain ⟨finv', hleft', _, hlip'⟩ :=
      globallyInvertible_of_continuous_locallyInjective_coveringAt hf hinj_loc (hcov_of_lt hα hlt)
    have heq (y : E) : finv' y = finv y := by rw [← hright y, hleft' (finv y), hright y]
    simpa [heq, dist_eq_norm, Real.coe_toNNReal α⁻¹ (inv_nonneg.mpr hα.le)] using
      hlip'.dist_le_mul y₁ y₂
  refine ⟨finv, hleft, hright, fun y₁ y₂ ↦ ?_⟩
  rcases eq_or_ne σ ⊤ with hσ | hσ
  · rcases subsingleton_or_nontrivial E with _ | _
    · rw [Subsingleton.elim (finv y₁) (finv y₂), sub_self, norm_zero]; positivity
    · exfalso; obtain ⟨e, he⟩ := exists_ne (0 : E)
      have hpos_d : 0 < ‖finv e - finv 0‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq ↦
        he (by simpa [hright e, hright 0] using congrArg f heq)
      have hα_pos : 0 < (‖e - 0‖ + 1) / ‖finv e - finv 0‖ := div_pos (by positivity) hpos_d
      have hbd := hrate hα_pos (by rw [hσ]; exact ENNReal.ofReal_lt_top) e 0
      linarith [(le_inv_mul_iff₀ hα_pos).mp hbd, div_mul_cancel₀ (‖e - 0‖ + 1) hpos_d.ne']
  · let s : ℝ := (σ - ENNReal.ofReal μ).toReal
    have hnt : σ - ENNReal.ofReal μ ≠ ⊤ := ne_top_of_le_ne_top hσ tsub_le_self
    have hs_pos : 0 < s := ENNReal.toReal_pos (tsub_pos_of_lt hlop).ne' hnt
    have hs_eq : ENNReal.ofReal s = σ - ENNReal.ofReal μ := ENNReal.ofReal_toReal hnt
    rw [show (⨅ x, lopBound (h x) x) = σ from rfl, ← hs_eq,
      ← ENNReal.ofReal_inv_of_pos hs_pos, ENNReal.toReal_ofReal (by positivity)]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let ε₁ : ℝ := ε * s / (‖y₁ - y₂‖ + 1); let α : ℝ := s / (1 + ε₁)
    have hα_lt_σ : ENNReal.ofReal (α + μ) < σ := by
      rw [ENNReal.ofReal_add (by positivity) hμ]
      exact (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hs_eq ▸
        (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (div_lt_self hs_pos
          (by linarith [show 0 < ε₁ by positivity])))).trans_eq (tsub_add_cancel_of_le hlop.le)
    calc ‖finv y₁ - finv y₂‖ ≤ α⁻¹ * ‖y₁ - y₂‖ := hrate (by positivity) hα_lt_σ y₁ y₂
      _ = s⁻¹ * ‖y₁ - y₂‖ + ε * (‖y₁ - y₂‖ / (‖y₁ - y₂‖ + 1)) := by
          dsimp [α, ε₁]; field_simp [hs_pos.ne']
      _ < s⁻¹ * ‖y₁ - y₂‖ + ε := by
          nlinarith [(div_lt_one (by positivity : 0 < ‖y₁ - y₂‖ + 1)).mpr (lt_add_one _)]

/-- Nontrivial-space `LipschitzWith` corollary of `pro:gloinvest` (`Pall2.tex:881-882`). -/
theorem globallyInvertible_of_estimators_minj_lop_of_nontrivial [Nontrivial E]
    {f : E → E} {h : E → E → E} {μ : ℝ} (hf : Continuous f) (hμ : 0 ≤ μ)
    (hinj_est : ∀ x : E, ∃ η ≥ (0 : ℝ), ∃ g : E → E,
      isStrictMuEstimator η f g x ∧ ENNReal.ofReal η < injBound g x)
    (hlop_est : ∀ x : E, isStrictMuEstimator μ f (h x) x)
    (hlop : ENNReal.ofReal μ < ⨅ x : E, lopBound (h x) x) :
    (⨅ x : E, lopBound (h x) x) < ⊤ ∧
      ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal (((⨅ x : E, lopBound (h x) x).toReal - μ)⁻¹)) finv := by
  obtain ⟨finv, hleft, hright, hlip⟩ :=
    globallyInvertible_of_estimators_minj_lop hf hμ hinj_est hlop_est hlop
  have hlt_top : (⨅ x : E, lopBound (h x) x) < ⊤ := lt_top_iff_ne_top.mpr fun heq ↦ by
    rw [heq, ENNReal.top_sub ENNReal.ofReal_ne_top, ENNReal.inv_top, ENNReal.toReal_zero] at hlip
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have h0 := hlip e 0; simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
    exact he (by simpa [hright e, hright 0] using congrArg f h0)
  refine ⟨hlt_top, finv, hleft, hright, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hpos : 0 < (⨅ x : E, lopBound (h x) x).toReal - μ := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlt_top.ne).mpr hlop
    rw [ENNReal.toReal_ofReal hμ] at this; linarith
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le),
    ← ENNReal.toReal_ofReal hμ, ← ENNReal.toReal_sub_of_le hlop.le hlt_top.ne,
    ← ENNReal.toReal_inv]
  exact hlip y₁ y₂

end PropositionGloinvest

/-! ### 6. Strong Metric Regularity (`def:strreg`, `eq:lipreglop`, `pro:strrelchar`) -/

section StrongRegularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Exact modulus identity `\label{eq:lipreglop}` (`[DonRoc14, Prop. 3G.1]`, `Pall2.tex:931-939`):
for any single-valued local inverse `fs` of `f` around `(f xBar, xBar)` where `f` is continuous
at `xBar`, `lipBound fs (f xBar) = regBound f xBar`. -/
theorem lipBound_eq_regBound_of_localInverse {f : E → F} {xBar : E} (hf : ContinuousAt f xBar)
    {U : Set E} (hU : U ∈ 𝓝 xBar) {V : Set F} (hV : V ∈ 𝓝 (f xBar)) {fs : F → E}
    (hmap : ∀ y ∈ V, fs y ∈ U ∧ f (fs y) = y) (hinv : ∀ x ∈ U, f x ∈ V → fs (f x) = x) :
    lipBound fs (f xBar) = regBound f xBar := by
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top; · exact le_top
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hc).ne' hc_top
    rw [← ENNReal.ofReal_toReal hc_top] at hc ⊢
    obtain ⟨_, U₁, hU₁, V₁, hV₁, hreg⟩ := isMetricallyRegularWithConstantAround_iff.mp
      (isMetricallyRegularWithConstantAround_of_regBound_lt hc_pos hc)
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hU₁)
    let r2 : ℝ := r / 2; have hr2_pos : 0 < r2 := half_pos hr
    have h2r2_ball : Metric.ball xBar (2 * r2) ⊆ U ∩ U₁ := by
      simpa [r2, mul_div_cancel₀] using hr_ball
    let V' : Set F := V ∩ V₁ ∩ Metric.ball (f xBar) (r2 / (2 * c.toReal))
    have hV' : V' ∈ 𝓝 (f xBar) := Filter.inter_mem (Filter.inter_mem hV hV₁)
      (Metric.ball_mem_nhds (f xBar) (div_pos hr2_pos (by positivity)))
    have hfs_ball {y : F} (hy : y ∈ V') : fs y ∈ Metric.ball xBar r2 := by
      have hlt_r2 : ENNReal.ofReal c.toReal * edist y (f xBar) < ENNReal.ofReal r2 := by
        rw [edist_dist, ← ENNReal.ofReal_mul hc_pos.le]
        have h1 : c.toReal * dist y (f xBar) < r2 / 2 := (mul_lt_mul_of_pos_left
          (Metric.mem_ball.mp hy.2) hc_pos).trans_eq (by field_simp [hc_pos.ne'])
        exact (ENNReal.ofReal_lt_ofReal_iff hr2_pos).mpr (by linarith)
      obtain ⟨z, hfz, hz_dist⟩ := Metric.infEDist_lt_iff.mp
        ((hreg xBar (mem_of_mem_nhds hU₁) y hy.1.2).trans_lt hlt_r2)
      have hz_lt : dist z xBar < r2 := dist_comm xBar z ▸
        (ENNReal.ofReal_lt_ofReal_iff hr2_pos).mp (edist_dist xBar z ▸ hz_dist)
      have hfz_eq : f z = y := by simpa using hfz
      exact (hfz_eq ▸ hinv z (h2r2_ball (Metric.ball_subset_ball (by linarith) hz_lt)).1
        (hfz_eq.symm ▸ hy.1.1)) ▸ hz_lt
    refine lipBound_le_ofReal
      (isLocallyLipschitzWithAt_iff.mpr ⟨hc_pos.le, V', hV', fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩)
    rw [← dist_eq_norm, ← dist_eq_norm]; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let x₁ : E := fs y₁; have hx₁_ball := hfs_ball hy₁
    have hdist_y : dist y₂ y₁ < r2 / c.toReal := (dist_triangle y₂ (f xBar) y₁).trans_lt <| by
      linarith [Metric.mem_ball.mp hy₂.2, dist_comm y₁ (f xBar) ▸ Metric.mem_ball.mp hy₁.2,
        show r2 / (2 * c.toReal) + r2 / (2 * c.toReal) = r2 / c.toReal by ring]
    let ε' : ℝ := min ε ((r2 - c.toReal * dist y₂ y₁) / 2)
    have hε'_pos : 0 < ε' := lt_min hε (half_pos (sub_pos.mpr ((lt_div_iff₀' hc_pos).mp hdist_y)))
    have hinf_lt :
        Metric.infEDist x₁ (f ⁻¹' {y₂}) < ENNReal.ofReal (c.toReal * dist y₂ y₁ + ε') := by
      refine (hreg x₁ (h2r2_ball (Metric.ball_subset_ball (by linarith) hx₁_ball)).2
        y₂ hy₂.1.2).trans_lt ?_
      rw [(hmap y₁ hy₁.1.1).2, edist_dist, ← ENNReal.ofReal_mul hc_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    obtain ⟨z, hfz, hz_dist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
    have hz_lt : dist x₁ z < c.toReal * dist y₂ y₁ + ε' :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (edist_dist x₁ z ▸ hz_dist)
    have hfz_eq : f z = y₂ := by simpa using hfz
    have hfs_y₂ : fs y₂ = z := hfz_eq ▸ hinv z (h2r2_ball ((dist_triangle z x₁ xBar).trans_lt <|
      by rw [dist_comm z x₁]; linarith [Metric.mem_ball.mp hx₁_ball,
        min_le_right ε ((r2 - c.toReal * dist y₂ y₁) / 2)])).1 (hfz_eq.symm ▸ hy₂.1.1)
    rw [hfs_y₂, dist_comm y₁ y₂]; change dist x₁ z < _
    linarith [hz_lt, min_le_left ε ((r2 - c.toReal * dist y₂ y₁) / 2)]
  · rcases eq_or_ne c ⊤ with rfl | hc_top; · exact le_top
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hc).ne' hc_top
    rw [← ENNReal.ofReal_toReal hc_top] at hc ⊢
    obtain ⟨_, W, hW, hlip⟩ := isLocallyLipschitzWithAt_iff.mp
      (isLocallyLipschitzWithAt_of_lipBound_lt hc_pos.le hc)
    refine regBound_le_ofReal (isMetricallyRegularWithConstantAround_iff.mpr ⟨hc_pos,
      U ∩ f ⁻¹' (V ∩ W), Filter.inter_mem hU (hf.preimage_mem_nhds (Filter.inter_mem hV hW)),
      V ∩ W, Filter.inter_mem hV hW, fun x hx y hy ↦ ?_⟩)
    calc Metric.infEDist x (f ⁻¹' {y}) ≤ edist (fs (f x)) (fs y) := by
          rw [hinv x hx.1 hx.2.1]
          exact Metric.infEDist_le_edist_of_mem (by simpa using (hmap y hy.1).2)
      _ ≤ ENNReal.ofReal c.toReal * edist y (f x) := by
          rw [edist_comm y (f x), edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
            ← ENNReal.ofReal_mul hc_pos.le]
          exact ENNReal.ofReal_le_ofReal (hlip (f x) hx.2.2 y hy.2)

/-- **Equation `\label{eq:lipreglop}`** (`[DonRoc14, Prop. 3G.1]`, `Pall2.tex:931-939`):
strong metric regularity around `xBar` is equivalent to existence of a locally Lipschitz
single-valued local inverse around `(f xBar, xBar)`. -/
theorem stronglyRegular_iff_exists_lipschitz_localInverse {f : E → F} {xBar : E}
    (hf : ContinuousAt f xBar) :
    isStronglyRegularAround f xBar ↔
      ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar), ∃ fs : F → E, (∀ y ∈ V, fs y ∈ U ∧ f (fs y) = y) ∧
        (∀ x ∈ U, f x ∈ V → fs (f x) = x) ∧ lipBound fs (f xBar) < ⊤ := by
  rw [isStronglyRegularAround_iff]; constructor
  · rintro ⟨hreg, U, hU, V, hV, huniq⟩; classical
    let fs : F → E := fun y ↦ if hy : y ∈ V then (huniq y hy).exists.choose else xBar
    have hmap : ∀ y ∈ V, fs y ∈ U ∧ f (fs y) = y := fun y hy ↦ by
      dsimp [fs]; rw [dite_eq_left hy]; exact (huniq y hy).exists.choose_spec
    have hinv : ∀ x ∈ U, f x ∈ V → fs (f x) = x := fun x hx hfx ↦
      (huniq (f x) hfx).unique (hmap (f x) hfx) ⟨hx, rfl⟩
    obtain ⟨κ, hκ⟩ := isMetricallyRegularAround_iff.mp hreg
    refine ⟨U, hU, V, hV, fs, hmap, hinv, ?_⟩
    rw [lipBound_eq_regBound_of_localInverse hf hU hV hmap hinv]
    exact (regBound_le_ofReal hκ).trans_lt ENNReal.ofReal_lt_top
  · rintro ⟨U, hU, V, hV, fs, hmap, hinv, hlip⟩
    rw [lipBound_eq_regBound_of_localInverse hf hU hV hmap hinv] at hlip
    obtain ⟨κ, _, hreg_κ, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlip
    refine ⟨isMetricallyRegularAround_iff.mpr
        ⟨κ, isMetricallyRegularWithConstantAround_of_regBound_lt
          (pos_of_lt_ofReal hreg_κ) hreg_κ⟩,
      U ∩ f ⁻¹' V, Filter.inter_mem hU
      (hf.preimage_mem_nhds hV), V, hV, fun y hy ↦ ⟨fs y, ⟨⟨(hmap y hy).1, by
        simpa [(hmap y hy).2] using hy⟩, (hmap y hy).2⟩, fun x ⟨⟨hxU, _⟩, hfx⟩ ↦ by
          rw [← hfx]; exact (hinv x hxU (hfx ▸ hy)).symm⟩⟩

private lemma isMetricallyInjectiveWithAround_of_localInverse_lip {f : E → F} {xBar : E}
    (hf : ContinuousAt f xBar) {U : Set E} (hU : U ∈ 𝓝 xBar) {V : Set F} (hV : V ∈ 𝓝 (f xBar))
    {fs : F → E} (hinv : ∀ x ∈ U, f x ∈ V → fs (f x) = x)
    {κ : ℝ} (hκ : 0 < κ) (hlip : lipBound fs (f xBar) < ENNReal.ofReal κ) :
    isMetricallyInjectiveWithAround κ⁻¹ f xBar := by
  obtain ⟨_, W, hW, hlipW⟩ := isLocallyLipschitzWithAt_iff.mp
    (isLocallyLipschitzWithAt_of_lipBound_lt hκ.le hlip)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (hf.preimage_mem_nhds (Filter.inter_mem hV hW)))
  refine isMetricallyInjectiveWithAround_iff.mpr ⟨inv_pos.mpr hκ, δ / 2, half_pos hδ,
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hx₁' := hball (Metric.closedBall_subset_ball (half_lt_self hδ) hx₁)
  have hx₂' := hball (Metric.closedBall_subset_ball (half_lt_self hδ) hx₂)
  have hineq := hlipW (f x₁) hx₁'.2.2 (f x₂) hx₂'.2.2
  rw [hinv x₁ hx₁'.1 hx₁'.2.1, hinv x₂ hx₂'.1 hx₂'.2.1] at hineq
  exact (mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hκ.le)).trans_eq (by field_simp [hκ.ne'])

/-- **Proposition `pro:strrelchar`** (`Pall2.tex:947-1024`): a map continuous at `xBar` is
strongly regular around `xBar` iff it is both metrically regular and metrically injective around
`xBar`. -/
theorem isStronglyRegularAround_iff_metricallyRegular_and_metricallyInjective
    {f : E → F} {xBar : E} (hf : ContinuousAt f xBar) :
    isStronglyRegularAround f xBar ↔
      isMetricallyRegularAround f xBar ∧ isMetricallyInjectiveAround f xBar := by
  constructor
  · intro hstr
    obtain ⟨U, hU, V, hV, fs, _, hinv, hlip⟩ :=
      (stronglyRegular_iff_exists_lipschitz_localInverse hf).mp hstr
    obtain ⟨κ, _, hlip_κ, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlip
    exact ⟨(isStronglyRegularAround_iff.mp hstr).1, isMetricallyInjectiveAround_iff.mpr ⟨κ⁻¹,
      isMetricallyInjectiveWithAround_of_localInverse_lip hf hU hV hinv
        (pos_of_lt_ofReal hlip_κ) hlip_κ⟩⟩
  · rintro ⟨hreg, hinj⟩
    obtain ⟨α, hα⟩ := isLinearlyOpenAround_iff.mp
      ((isLinearlyOpenAround_iff_isMetricallyRegularAround f xBar).mpr hreg)
    obtain ⟨hα_pos, U₁, hU₁, V₁, hV₁, hinc⟩ := isLinearlyOpenAtRateAround_iff.mp hα
    obtain ⟨β, hβ⟩ := isMetricallyInjectiveAround_iff.mp hinj
    obtain ⟨_, δβ, hδβ, hinj_bd⟩ := isMetricallyInjectiveWithAround_iff.mp hβ
    obtain ⟨rV, hrV, hVball⟩ := Metric.mem_nhds_iff.mp hV₁
    let r₀ : ℝ := min δβ (rV / (2 * α))
    have hr₀ : 0 < r₀ := lt_min hδβ (div_pos hrV (by positivity))
    refine isStronglyRegularAround_iff.mpr ⟨hreg, Metric.closedBall xBar r₀,
      Metric.closedBall_mem_nhds xBar hr₀, Metric.ball (f xBar) (α * r₀),
      Metric.ball_mem_nhds (f xBar) (mul_pos hα_pos hr₀), fun y hy ↦ ?_⟩
    have hy_V₁ : y ∈ V₁ := hVball <| Metric.mem_ball.mpr <| by
      have h2 := mul_le_mul_of_nonneg_left (min_le_right δβ (rV / (2 * α))) hα_pos.le
      rw [show α * (rV / (2 * α)) = rV / 2 by field_simp [hα_pos.ne']] at h2
      linarith [Metric.mem_ball.mp hy]
    obtain ⟨x, hx_ball, hfx⟩ := hinc xBar (mem_of_mem_nhds hU₁) r₀ hr₀ ⟨hy, hy_V₁⟩
    refine ⟨x, ⟨Metric.ball_subset_closedBall hx_ball, hfx⟩, fun x' ⟨hx', hfx'⟩ ↦ ?_⟩
    have hle := hinj_bd x' (Metric.closedBall_subset_closedBall (min_le_left _ _) hx') x
      (Metric.closedBall_subset_closedBall (min_le_left _ _)
        (Metric.ball_subset_closedBall hx_ball))
    rw [hfx', hfx, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp
      (norm_le_zero_iff.mp (by nlinarith [isMetricallyInjectiveWithAround_pos hβ]))

/-- Quantitative inequality `\label{in:injloprel}` in `pro:strrelchar` (`Pall2.tex:950-953`):
`lopBound f xBar ≤ injBound f xBar`. -/
theorem lopBound_le_injBound_of_isStronglyRegularAround {f : E → F} {xBar : E}
    (hf : ContinuousAt f xBar) (hstr : isStronglyRegularAround f xBar) :
    lopBound f xBar ≤ injBound f xBar := by
  obtain ⟨U, hU, V, hV, fs, hmap, hinv, _⟩ :=
    (stronglyRegular_iff_exists_lipschitz_localInverse hf).mp hstr
  refine le_of_forall_lt_ofReal fun r hr_pos hc ↦ ?_
  have hlt : lipBound fs (f xBar) < ENNReal.ofReal r⁻¹ := by
    rw [lipBound_eq_regBound_of_localInverse hf hU hV hmap hinv, regBound_eq_inv_lopBound,
      ENNReal.ofReal_inv_of_pos hr_pos]
    exact ENNReal.inv_lt_inv.mpr hc
  simpa [inv_inv] using ofReal_le_injBound
    (isMetricallyInjectiveWithAround_of_localInverse_lip hf hU hV hinv (inv_pos.mpr hr_pos) hlt)

end StrongRegularity

/-! ### 7. Main Theorem (`thm:gloinvest`), Corollary, and Example `ex:gloinvnotlip` -/

section TheoremGloinvest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma estimators_minj_of_stronglyRegular {f : E → E} {h : E → E → E} {μ : ℝ}
    (hf : Continuous f) (hμ : 0 ≤ μ)
    (hest : ∀ x : E, isStrictMuEstimator μ f (h x) x ∧ isStronglyRegularAround (h x) x)
    (hlop : ENNReal.ofReal μ < ⨅ x : E, lopBound (h x) x) (x : E) :
    ∃ η ≥ (0 : ℝ), ∃ g : E → E,
      isStrictMuEstimator η f g x ∧ ENNReal.ofReal η < injBound g x := by
  have hcont_h : ContinuousAt (h x) x := by
    simpa [sub_sub_cancel] using hf.continuousAt.sub
      (continuousAt_of_isLocallyLipschitzWithAt (isLocallyLipschitzWithAt_of_lipBound_lt
        (by linarith) ((isStrictMuEstimator_iff.mp (hest x).1).2.2.trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_one μ)))))
  exact ⟨μ, hμ, h x, (hest x).1, lt_of_lt_of_le (lt_of_lt_of_le hlop (iInf_le _ x))
    (lopBound_le_injBound_of_isStronglyRegularAround hcont_h (hest x).2)⟩

/-- **Theorem `thm:gloinvest`** (`Pall2.tex:1029-1059`): global Lipschitz invertibility from a
family of strongly regular strict `μ`-estimators `h x` with `μ < ⨅ x, lopBound (h x) x`. -/
theorem globallyInvertible_of_stronglyRegular_estimators {f : E → E} {h : E → E → E} {μ : ℝ}
    (hf : Continuous f) (hμ : 0 ≤ μ)
    (hest : ∀ x : E, isStrictMuEstimator μ f (h x) x ∧ isStronglyRegularAround (h x) x)
    (hlop : ENNReal.ofReal μ < ⨅ x : E, lopBound (h x) x) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      ∀ y₁ y₂ : E, ‖finv y₁ - finv y₂‖ ≤
        ((⨅ x : E, lopBound (h x) x) - ENNReal.ofReal μ)⁻¹.toReal * ‖y₁ - y₂‖ :=
  globallyInvertible_of_estimators_minj_lop hf hμ
    (estimators_minj_of_stronglyRegular hf hμ hest hlop) (fun x ↦ (hest x).1) hlop

/-- Nontrivial-space `LipschitzWith` version of `thm:gloinvest`. -/
theorem globallyInvertible_of_stronglyRegular_estimators_of_nontrivial [Nontrivial E]
    {f : E → E} {h : E → E → E} {μ : ℝ} (hf : Continuous f) (hμ : 0 ≤ μ)
    (hest : ∀ x : E, isStrictMuEstimator μ f (h x) x ∧ isStronglyRegularAround (h x) x)
    (hlop : ENNReal.ofReal μ < ⨅ x : E, lopBound (h x) x) :
    (⨅ x : E, lopBound (h x) x) < ⊤ ∧
      ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal (((⨅ x : E, lopBound (h x) x).toReal - μ)⁻¹)) finv :=
  globallyInvertible_of_estimators_minj_lop_of_nontrivial hf hμ
    (estimators_minj_of_stronglyRegular hf hμ hest hlop) (fun x ↦ (hest x).1) hlop

/-- **Corollary** (`Pall2.tex:1080-1097`): global Lipschitz invertibility from strongly regular
strict first-order approximations `a x` with `0 < ⨅ x, lopBound (a x) x`. -/
theorem globallyInvertible_of_strictFirstOrderApprox {f : E → E} {a : E → E → E}
    (hf : Continuous f)
    (ha : ∀ x : E, isStrictFirstOrderApprox f (a x) x ∧ isStronglyRegularAround (a x) x)
    (hlop : 0 < ⨅ x : E, lopBound (a x) x) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      ∀ y₁ y₂ : E, ‖finv y₁ - finv y₂‖ ≤ (⨅ x : E, lopBound (a x) x)⁻¹.toReal * ‖y₁ - y₂‖ := by
  simpa using globallyInvertible_of_stronglyRegular_estimators (μ := 0) hf le_rfl
    (fun x ↦ ⟨(ha x).1.isStrictMuEstimator le_rfl, (ha x).2⟩) (by simpa using hlop)

end TheoremGloinvest

/-- Continuous, non-locally-Lipschitz globally invertible example function (`Pall2.tex:1103-1118`,
Example `\ref{ex:gloinvnotlip}`). -/
noncomputable def nonLipExampleFun (x : ℝ) : ℝ :=
  if |x| ≤ 1 then Real.sign x * Real.sqrt |x| else x

theorem nonLipExampleFun_def (x : ℝ) :
    nonLipExampleFun x = if |x| ≤ 1 then Real.sign x * Real.sqrt |x| else x := by rfl

@[simp] theorem nonLipExampleFun_apply (x : ℝ) :
    nonLipExampleFun x = if |x| ≤ 1 then Real.sign x * Real.sqrt |x| else x := by rfl

/-- Explicit global inverse of `nonLipExampleFun` (`Pall2.tex:1129-1135`). -/
noncomputable def nonLipExampleInv (y : ℝ) : ℝ := if |y| ≤ 1 then Real.sign y * y ^ 2 else y

theorem nonLipExampleInv_def (y : ℝ) :
    nonLipExampleInv y = if |y| ≤ 1 then Real.sign y * y ^ 2 else y := by rfl

@[simp] theorem nonLipExampleInv_apply (y : ℝ) :
    nonLipExampleInv y = if |y| ≤ 1 then Real.sign y * y ^ 2 else y := by rfl

/-- Explicit family of strongly regular strict `0`-estimators for `nonLipExampleFun`
(`Pall2.tex:1150-1199`). -/
noncomputable def nonLipEstimator (x t : ℝ) : ℝ :=
  if x = 0 then (if |t| ≤ 1 then Real.sign t * Real.sqrt |t| else t)
  else if x = 1 then 1 + max ((t - 1) / 2) (t - 1)
  else if x = -1 then -1 + min ((t + 1) / 2) (t + 1)
  else if |x| < 1 then Real.sign x * Real.sqrt |x| + (t - x) / (2 * Real.sqrt |x|)
  else t

theorem nonLipEstimator_def (x t : ℝ) : nonLipEstimator x t =
    if x = 0 then (if |t| ≤ 1 then Real.sign t * Real.sqrt |t| else t)
    else if x = 1 then 1 + max ((t - 1) / 2) (t - 1)
    else if x = -1 then -1 + min ((t + 1) / 2) (t + 1)
    else if |x| < 1 then Real.sign x * Real.sqrt |x| + (t - x) / (2 * Real.sqrt |x|)
    else t := by rfl

@[simp] theorem nonLipEstimator_apply (x t : ℝ) : nonLipEstimator x t =
    if x = 0 then (if |t| ≤ 1 then Real.sign t * Real.sqrt |t| else t)
    else if x = 1 then 1 + max ((t - 1) / 2) (t - 1)
    else if x = -1 then -1 + min ((t + 1) / 2) (t + 1)
    else if |x| < 1 then Real.sign x * Real.sqrt |x| + (t - x) / (2 * Real.sqrt |x|)
    else t := by rfl

private lemma nonLipEstimator_zero : nonLipEstimator 0 = nonLipExampleFun := by ext t; simp

private lemma sign_sqrt_eq_if (x : ℝ) :
    Real.sign x * Real.sqrt |x| = if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, ite_eq_right hx.not_ge]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, ite_eq_left hx.le, one_mul]

private lemma nonLipExampleFun_neg (x : ℝ) : nonLipExampleFun (-x) = -nonLipExampleFun x := by
  rw [nonLipExampleFun_apply, nonLipExampleFun_apply, abs_neg]
  split_ifs <;> [rw [Real.sign_neg]; skip] <;> ring

private lemma nonLipExampleInv_neg (y : ℝ) : nonLipExampleInv (-y) = -nonLipExampleInv y := by
  rw [nonLipExampleInv_apply, nonLipExampleInv_apply, abs_neg]
  split_ifs <;> [rw [Real.sign_neg]; skip] <;> ring

private lemma nonLipExampleFun_of_mem_Icc {x : ℝ} (hx : |x| ≤ 1) :
    nonLipExampleFun x = if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x) := by
  rw [nonLipExampleFun_apply, ite_eq_left hx, sign_sqrt_eq_if]

private lemma nonLipExampleFun_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    nonLipExampleFun x = if x ≤ 1 then Real.sqrt x else x := by
  rw [nonLipExampleFun_apply, sign_sqrt_eq_if, ite_eq_left hx, abs_of_nonneg hx]

private lemma nonLipExampleInv_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    nonLipExampleInv y = if y ≤ 1 then y ^ 2 else y := by
  rw [nonLipExampleInv_apply, abs_of_nonneg hy]; split_ifs
  · by_cases h0 : y = 0 <;> [simp [h0]; rw [Real.sign_of_pos (hy.lt_of_ne' h0), one_mul]]
  · rfl

/-- `nonLipExampleFun` is continuous on `ℝ` (`Pall2.tex:1120`). -/
theorem continuous_nonLipExampleFun : Continuous nonLipExampleFun := by
  let core : ℝ → ℝ := fun x ↦ if (0 : ℝ) ≤ x then Real.sqrt x else -Real.sqrt (-x)
  have hcore : Continuous core := Continuous.if_le continuous_id.sqrt
    continuous_id.neg.sqrt.neg continuous_const continuous_id fun x hx ↦ by simp [← hx]
  rw [show nonLipExampleFun = fun x : ℝ ↦ if |x| ≤ 1 then core x else x from
    funext fun x ↦ by rw [nonLipExampleFun_apply, sign_sqrt_eq_if]]
  refine Continuous.if (fun a ha ↦ ?_) hcore continuous_id
  rw [show {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 by ext x; simp [abs_le],
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at ha; rcases ha with rfl | rfl <;> simp [core]

private lemma not_calmAt_nonLipExampleFun_zero {K : ℝ} (hK : 0 ≤ K) :
    ¬ ∃ ε > (0 : ℝ), ∀ x ∈ Metric.ball (0 : ℝ) ε,
      ‖nonLipExampleFun x - nonLipExampleFun 0‖ ≤ K * ‖x - 0‖ := by
  rintro ⟨ε, hε, hbd⟩; let c : ℝ := min 1 (min (ε / 2) (1 / (4 * (K + 1) ^ 2)))
  have hc : 0 < c := lt_min zero_lt_one (lt_min (half_pos hε) (div_pos one_pos (by positivity)))
  have hineq := hbd c (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))))
  rw [nonLipExampleFun_of_nonneg hc.le, ite_eq_left (min_le_left _ _),
    show nonLipExampleFun 0 = 0 by simp, sub_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hc, abs_of_nonneg (Real.sqrt_nonneg c)] at hineq
  have hsqrt : Real.sqrt c ≤ 1 / (2 * (K + 1)) := (Real.sqrt_le_sqrt
    ((min_le_right _ _).trans (min_le_right _ _))).trans_eq <| by
      rw [show (1 / (4 * (K + 1) ^ 2) : ℝ) = (1 / (2 * (K + 1))) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
  have hmul : Real.sqrt c * (2 * (K + 1)) ≤ 1 := (mul_le_mul_of_nonneg_right hsqrt
    (by positivity)).trans_eq (one_div_mul_cancel (by positivity))
  nlinarith [Real.sqrt_pos.mpr hc, (Real.mul_self_sqrt hc.le).symm]

/-- `nonLipExampleFun` fails to be locally Lipschitz at `0` (`Pall2.tex:1120-1122`). -/
theorem not_locallyLipschitz_nonLipExampleFun_zero :
    ¬ ∃ ℓ : ℝ, isLocallyLipschitzWithAt ℓ nonLipExampleFun 0 := by
  rintro ⟨ℓ, hℓ⟩; obtain ⟨hℓ0, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.mp hℓ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact not_calmAt_nonLipExampleFun_zero hℓ0
    ⟨ε, hε, fun x hx ↦ hlip x (hball hx) 0 (mem_of_mem_nhds hU)⟩

/-- `lipBound nonLipExampleFun 0 = ⊤`. -/
theorem lipBound_nonLipExampleFun_zero : lipBound nonLipExampleFun 0 = ⊤ :=
  lipBound_eq_top_iff.mpr not_locallyLipschitz_nonLipExampleFun_zero

private lemma not_differentiableAt_nonLipExampleFun_one :
    ¬ DifferentiableAt ℝ nonLipExampleFun 1 := fun hdiff ↦ by
  have hd_r : HasDerivWithinAt nonLipExampleFun 1 (Set.Ici 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem
      self_mem_nhdsWithin fun t (ht : 1 ≤ t) ↦ by
        rw [nonLipExampleFun_of_nonneg (by linarith)]
        split_ifs with h1 <;> [rw [le_antisymm h1 ht, Real.sqrt_one]; skip] <;> rfl) (by simp)
  have hd_l : HasDerivWithinAt nonLipExampleFun (1 / 2) (Set.Iic 1) 1 := by
    have hs := Real.hasDerivAt_sqrt one_ne_zero; rw [Real.sqrt_one, mul_one] at hs
    refine hs.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
      (by norm_num : (1 : ℝ) ∈ Ioo 0 2)), self_mem_nhdsWithin] with t ht0 (ht1 : t ≤ 1)
    rw [nonLipExampleFun_of_nonneg ht0.1.le, ite_eq_left ht1]
  linarith [ContinuousLinearMap.toSpanSingleton_inj.mp ((uniqueDiffWithinAt_Ici (1 : ℝ)).eq
    hdiff.hasDerivAt.hasDerivWithinAt hd_r), ContinuousLinearMap.toSpanSingleton_inj.mp
    ((uniqueDiffWithinAt_Iic (1 : ℝ)).eq hdiff.hasDerivAt.hasDerivWithinAt hd_l)]

/-- `nonLipExampleFun` is not differentiable at `0`, `1`, or `-1` (`Pall2.tex:1122-1123`). -/
theorem not_differentiableAt_nonLipExampleFun : ¬ DifferentiableAt ℝ nonLipExampleFun 0 ∧
    ¬ DifferentiableAt ℝ nonLipExampleFun 1 ∧ ¬ DifferentiableAt ℝ nonLipExampleFun (-1) := by
  refine ⟨fun hdiff ↦ ?_, not_differentiableAt_nonLipExampleFun_one, fun hdiff ↦ ?_⟩
  · obtain ⟨_, ε, hε, hbd⟩ :=
      VariationalAnalysis.isMapCalmAtWith_iff.mp (HasFDerivAt.isMapCalmAtWith hdiff.hasFDerivAt)
    exact not_calmAt_nonLipExampleFun_zero (by positivity) ⟨ε, hε, hbd⟩
  · exact not_differentiableAt_nonLipExampleFun_one (((hdiff.comp 1
      differentiableAt_id.neg).neg).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        change nonLipExampleFun x = -nonLipExampleFun (-x)
        rw [nonLipExampleFun_neg, neg_neg]))

/-- `nonLipExampleInv` is a global two-sided inverse of `nonLipExampleFun`, and is `2`-Lipschitz
(`Pall2.tex:1126-1142`). -/
theorem nonLipExampleInv_properties :
    Function.LeftInverse nonLipExampleInv nonLipExampleFun ∧
      Function.RightInverse nonLipExampleInv nonLipExampleFun ∧
      LipschitzWith 2 nonLipExampleInv := by
  have hleft : Function.LeftInverse nonLipExampleInv nonLipExampleFun := fun x ↦ by
    wlog hx : 0 ≤ x generalizing x
    · have h := this (-x) (by linarith)
      rw [nonLipExampleFun_neg, nonLipExampleInv_neg] at h; linarith
    rw [nonLipExampleFun_of_nonneg hx]; split_ifs with hx1
    · rw [nonLipExampleInv_of_nonneg (Real.sqrt_nonneg x),
        ite_eq_left (Real.sqrt_le_one.mpr hx1), Real.sq_sqrt hx]
    · rw [nonLipExampleInv_of_nonneg (by linarith), ite_eq_right hx1]
  have hright : Function.RightInverse nonLipExampleInv nonLipExampleFun := fun y ↦ by
    wlog hy : 0 ≤ y generalizing y
    · have h := this (-y) (by linarith)
      rw [nonLipExampleInv_neg, nonLipExampleFun_neg] at h; linarith
    rw [nonLipExampleInv_of_nonneg hy]; split_ifs with hy1
    · rw [nonLipExampleFun_of_nonneg (sq_nonneg y),
        ite_eq_left ((sq_le_one_iff₀ hy).mpr hy1), Real.sqrt_sq hy]
    · rw [nonLipExampleFun_of_nonneg (by linarith), ite_eq_right hy1]
  have hlip_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ nonLipExampleInv b -
      nonLipExampleInv a ∧ nonLipExampleInv b - nonLipExampleInv a ≤ 2 * (b - a) := by
    rw [nonLipExampleInv_of_nonneg ha, nonLipExampleInv_of_nonneg (ha.trans hab)]
    split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨hleft, hright, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [dist_comm y₁ y₂, dist_comm (nonLipExampleInv y₁)]; exact this y₂ y₁ (le_of_not_ge hle)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, abs_sub_comm y₁ y₂,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  rcases le_or_gt 0 y₁ with hy₁ | hy₁
  · have h := hlip_nn hy₁ hle; rw [abs_sub_comm, abs_of_nonneg h.1]; exact h.2
  · rcases le_or_gt 0 y₂ with hy₂ | hy₂
    · have h1 := hlip_nn le_rfl (neg_nonneg.mpr hy₁.le); have h2 := hlip_nn le_rfl hy₂
      have h0 : nonLipExampleInv 0 = 0 := by simp
      have hneg := nonLipExampleInv_neg (-y₁); rw [neg_neg] at hneg
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h := hlip_nn (neg_nonneg.mpr hy₂.le) (neg_le_neg hle)
      have h1 := nonLipExampleInv_neg y₁; have h2 := nonLipExampleInv_neg y₂
      rw [abs_of_nonpos (by linarith)]; linarith [h.2]

private lemma isLocallyLipschitzWithAt_neg_conj {u v : ℝ → ℝ} {a ℓ : ℝ}
    (huv : ∀ t, u t = -v (-t)) (hv : isLocallyLipschitzWithAt ℓ v a) :
    isLocallyLipschitzWithAt ℓ u (-a) := by
  obtain ⟨hℓ, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.mp hv
  refine isLocallyLipschitzWithAt_iff.mpr ⟨hℓ, Neg.neg ⁻¹' U,
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa [neg_neg] using hU),
    fun x₁ h₁ x₂ h₂ ↦ by
      simpa only [huv, neg_sub_neg, norm_sub_rev] using hlip (-x₁) h₁ (-x₂) h₂⟩

private lemma lipBound_neg_conj {g g' : ℝ → ℝ} (hodd : ∀ t : ℝ, g' t = -g (-t)) (x : ℝ) :
    lipBound g' (-x) = lipBound g x := by
  have hiff (ℓ : ℝ) : isLocallyLipschitzWithAt ℓ g' (-x) ↔ isLocallyLipschitzWithAt ℓ g x :=
    ⟨fun h ↦ neg_neg x ▸ isLocallyLipschitzWithAt_neg_conj
        (fun t ↦ show g t = -g' (-t) by rw [hodd (-t), neg_neg, neg_neg]) h,
      isLocallyLipschitzWithAt_neg_conj hodd⟩
  simp only [lipBound_def, hiff]

private lemma lipBound_sub_nonLipEstimator_one :
    lipBound (nonLipExampleFun - nonLipEstimator 1) 1 = 0 := by
  rw [lipBound_eq_zero_iff]; intro ε hε
  let δ : ℝ := 1 - 1 / (1 + ε) ^ 2
  have h1md : 1 - δ = 1 / (1 + ε) ^ 2 := by dsimp [δ]; ring
  have h1md_pos : 0 < 1 - δ := by rw [h1md]; positivity
  have hδ : 0 < δ := by dsimp [δ]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt t - (1 + (t - 1) / 2)
  have hclamp {t : ℝ} (ht : 1 - δ < t) :
      (nonLipExampleFun - nonLipEstimator 1) t = φ (min t 1) := by
    simp only [Pi.sub_apply]; rcases le_or_gt 1 t with h1t | ht1
    · rw [min_eq_right h1t, nonLipExampleFun_of_nonneg (by linarith), nonLipEstimator_apply,
        ite_eq_right one_ne_zero, ite_eq_left rfl,
        max_eq_right (by linarith : (t - 1) / 2 ≤ t - 1)]
      dsimp [φ]; rw [Real.sqrt_one]
      split_ifs with h <;> [rw [le_antisymm h h1t, Real.sqrt_one]; skip] <;> ring
    · rw [min_eq_left ht1.le, nonLipExampleFun_of_nonneg (by linarith), ite_eq_left ht1.le,
        nonLipEstimator_apply, ite_eq_right one_ne_zero, ite_eq_left rfl,
        max_eq_left (by linarith : t - 1 ≤ (t - 1) / 2)]
  have hsqrt_1md : Real.sqrt (1 - δ) = 1 / (1 + ε) := by
    rw [h1md, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
  have hφ_lip {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (1 - δ) 1) (ht₂ : t₂ ∈ Set.Icc (1 - δ) 1) :
      ‖φ t₁ - φ t₂‖ ≤ ε * ‖t₁ - t₂‖ := by
    let s : ℝ := Real.sqrt t₂ + Real.sqrt t₁
    have hs_lo : 2 / (1 + ε) ≤ s := by
      have h1 := hsqrt_1md ▸ Real.sqrt_le_sqrt ht₁.1
      have h2 := hsqrt_1md ▸ Real.sqrt_le_sqrt ht₂.1
      linarith [show (2 / (1 + ε) : ℝ) = 1 / (1 + ε) + 1 / (1 + ε) by ring]
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
    have hsd : Real.sqrt t₁ - Real.sqrt t₂ = (t₁ - t₂) / s := (eq_div_iff hs_pos.ne').mpr <| by
      have := Real.sq_sqrt (by linarith [ht₁.1, h1md_pos] : 0 ≤ t₁)
      have := Real.sq_sqrt (by linarith [ht₂.1, h1md_pos] : 0 ≤ t₂); dsimp [s]; nlinarith
    have hφ_eq : φ t₁ - φ t₂ = (t₁ - t₂) * (1 / s - 1 / 2) := by
      rw [show φ t₁ - φ t₂ = (Real.sqrt t₁ - Real.sqrt t₂) - (t₁ - t₂) / 2 by dsimp [φ]; ring,
        hsd]; ring
    have hfac_lo : 0 ≤ 1 / s - 1 / 2 := sub_nonneg.mpr <| one_div_le_one_div_of_le hs_pos
      (by linarith [Real.sqrt_le_one.mpr ht₁.2, Real.sqrt_le_one.mpr ht₂.2])
    have hfac_hi : 1 / s - 1 / 2 ≤ ε := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < 2 / (1 + ε)) hs_lo
      rw [one_div_div] at h1; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hφ_eq, abs_mul, abs_of_nonneg hfac_lo]
    exact (mul_le_mul_of_nonneg_left hfac_hi (abs_nonneg _)).trans_eq (mul_comm _ _)
  refine isLocallyLipschitzWithAt_iff.mpr
    ⟨hε.le, Metric.ball 1 δ, Metric.ball_mem_nhds 1 hδ, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hlo {z : ℝ} (hz : z ∈ Metric.ball 1 δ) : 1 - δ < z := by
    linarith [(abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hz)).1]
  rw [hclamp (hlo hx₁), hclamp (hlo hx₂)]
  exact (hφ_lip ⟨le_min (hlo hx₁).le (by linarith), min_le_right _ _⟩
    ⟨le_min (hlo hx₂).le (by linarith), min_le_right _ _⟩).trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using abs_min_sub_min_le_max x₁ 1 x₂ 1) hε.le)

private lemma nonLipEstimator_neg_one (t : ℝ) :
    nonLipEstimator (-1) t = -nonLipEstimator 1 (-t) := by
  rw [nonLipEstimator_apply, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 0),
    ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), ite_eq_left rfl,
    nonLipEstimator_apply, ite_eq_right one_ne_zero, ite_eq_left rfl]
  rcases le_total ((-t - 1) / 2) (-t - 1) with h | h <;>
    [rw [max_eq_right h, min_eq_right (by linarith)];
     rw [max_eq_left h, min_eq_left (by linarith)]] <;> ring

/-- Every `nonLipEstimator x` is a strict `0`-estimator of `nonLipExampleFun` at `x`
(`Pall2.tex:1146-1199`). -/
theorem isStrictMuEstimator_zero_nonLipEstimator (x : ℝ) :
    isStrictMuEstimator 0 nonLipExampleFun (nonLipEstimator x) x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [nonLipEstimator_zero]; exact rem_strmuestpro_ii_self nonLipExampleFun 0 le_rfl
  by_cases hx1 : x = 1
  · subst hx1; exact isStrictMuEstimator_iff.mpr
      ⟨le_rfl, by simp, by rw [lipBound_sub_nonLipEstimator_one]; exact zero_le⟩
  by_cases hxm1 : x = -1
  · subst hxm1
    have hodd (t : ℝ) : (nonLipExampleFun - nonLipEstimator (-1)) t =
        -((nonLipExampleFun - nonLipEstimator 1) (-t)) := by
      simp only [Pi.sub_apply, nonLipExampleFun_neg, nonLipEstimator_neg_one]; ring
    exact isStrictMuEstimator_iff.mpr ⟨le_rfl,
      by rw [nonLipEstimator_neg_one, nonLipExampleFun_neg, neg_inj]; simp,
      by rw [show (-1 : ℝ) = -(1 : ℝ) by rfl, lipBound_neg_conj hodd 1,
        lipBound_sub_nonLipEstimator_one]; exact zero_le⟩
  by_cases hxlt : |x| < 1
  · rw [show nonLipEstimator x = fun t ↦ nonLipExampleFun x +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (2 * Real.sqrt |x|))) (t - x) from
      funext fun t ↦ by rw [nonLipEstimator_apply, ite_eq_right hx0, ite_eq_right hx1,
        ite_eq_right hxm1, ite_eq_left hxlt, nonLipExampleFun_apply, ite_eq_left hxlt.le,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]; ring]
    refine isStrictMuEstimator_of_hasStrictFDerivAt le_rfl ?_
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · refine (((hasStrictDerivAt_id x).neg.sqrt (neg_ne_zero.mpr hneg.ne)).neg.congr_deriv
        (by dsimp; rw [abs_of_neg hneg]; ring)).hasStrictFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (⟨(abs_lt.mp hxlt).1, hneg⟩ :
          x ∈ Ioo (-1) 0)) fun t ht ↦ by dsimp only [Pi.neg_apply, id_eq]; rw [
            nonLipExampleFun_of_mem_Icc (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩),
            ite_eq_right ht.2.not_ge])
    · refine (by simpa [abs_of_pos hpos] using Real.hasStrictDerivAt_sqrt hpos.ne' :
          HasStrictDerivAt Real.sqrt (1 / (2 * Real.sqrt |x|)) x).hasStrictFDerivAt
          |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
        (⟨hpos, (abs_lt.mp hxlt).2⟩ : x ∈ Ioo 0 1)) fun t ht ↦ by
          rw [nonLipExampleFun_of_mem_Icc (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩),
            ite_eq_left ht.1.le])
  · have hgt1 : 1 < |x| := lt_of_le_of_ne (not_lt.mp hxlt) fun heq ↦ by
      rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl <;> contradiction
    rw [show nonLipEstimator x = fun t ↦ nonLipExampleFun x +
        (ContinuousLinearMap.id ℝ ℝ) (t - x) from funext fun t ↦ by
      rw [nonLipEstimator_apply, ite_eq_right hx0, ite_eq_right hx1, ite_eq_right hxm1,
        ite_eq_right hxlt, nonLipExampleFun_apply, ite_eq_right hgt1.not_ge]; simp]
    exact isStrictMuEstimator_of_hasStrictFDerivAt le_rfl
      ((hasStrictFDerivAt_id x).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt1) fun t (ht : 1 < |t|) ↦ by
          simp [nonLipExampleFun_apply, ht.not_ge]))

private lemma stronglyRegular_and_lopBound_of_globalInv {g ginv : ℝ → ℝ} {x K : ℝ}
    (hg_cont : ContinuousAt g x) (hleft : Function.LeftInverse ginv g)
    (hright : Function.RightInverse ginv g) (hlip : isLocallyLipschitzWithAt K ginv (g x)) :
    isStronglyRegularAround g x ∧ (ENNReal.ofReal K)⁻¹ ≤ lopBound g x ∧
      lipBound ginv (g x) = (lopBound g x)⁻¹ := by
  have hmem : ∀ y ∈ (Set.univ : Set ℝ), ginv y ∈ (Set.univ : Set ℝ) ∧ g (ginv y) = y :=
    fun y _ ↦ ⟨trivial, hright y⟩
  have hinv : ∀ z ∈ (Set.univ : Set ℝ), g z ∈ (Set.univ : Set ℝ) → ginv (g z) = z :=
    fun z _ _ ↦ hleft z
  have hlip_eq : lipBound ginv (g x) = (lopBound g x)⁻¹ := by
    rw [lipBound_eq_regBound_of_localInverse hg_cont Filter.univ_mem Filter.univ_mem hmem hinv,
      regBound_eq_inv_lopBound]
  exact ⟨(stronglyRegular_iff_exists_lipschitz_localInverse hg_cont).mpr ⟨Set.univ,
    Filter.univ_mem, Set.univ, Filter.univ_mem, ginv, hmem, hinv,
    (lipBound_le_ofReal hlip).trans_lt ENNReal.ofReal_lt_top⟩, by
      rw [← inv_inv (lopBound g x), ← hlip_eq]; exact ENNReal.inv_le_inv.mpr
        (lipBound_le_ofReal hlip), hlip_eq⟩

private lemma stronglyRegular_and_lopBound_eq_of_globalInv {g ginv : ℝ → ℝ} {x K : ℝ}
    (hg_cont : ContinuousAt g x) (hleft : Function.LeftInverse ginv g)
    (hright : Function.RightInverse ginv g) (hlip : isLocallyLipschitzWithAt K ginv (g x))
    (hslope : ∀ r > (0 : ℝ), ∃ y ∈ Metric.ball (g x) r,
      y ≠ g x ∧ K * ‖y - g x‖ ≤ ‖ginv y - ginv (g x)‖) :
    isStronglyRegularAround g x ∧ lopBound g x = (ENNReal.ofReal K)⁻¹ ∧
      lipBound ginv (g x) = ENNReal.ofReal K := by
  obtain ⟨hstr, _, heq⟩ := stronglyRegular_and_lopBound_of_globalInv hg_cont hleft hright hlip
  have hK : lipBound ginv (g x) = ENNReal.ofReal K :=
    le_antisymm (lipBound_le_ofReal hlip) (ofReal_le_lipBound_of_slope hslope)
  exact ⟨hstr, by rw [← inv_inv (lopBound g x), ← heq, hK], hK⟩

private lemma stronglyRegular_and_lopBound_neg_conj {g ginv g' : ℝ → ℝ} {x K : ℝ}
    (hodd : ∀ t : ℝ, g' t = -g (-t)) (hg_cont : ContinuousAt g x)
    (hleft : Function.LeftInverse ginv g) (hright : Function.RightInverse ginv g)
    (hlip : isLocallyLipschitzWithAt K ginv (g x))
    (hlip_eq_val : lipBound ginv (g x) = ENNReal.ofReal K) :
    isStronglyRegularAround g' (-x) ∧ lopBound g' (-x) = (ENNReal.ofReal K)⁻¹ := by
  let ginv' : ℝ → ℝ := fun y ↦ -ginv (-y)
  have hcont' : ContinuousAt g' (-x) := (show g' = fun t ↦ -g (-t) from funext hodd) ▸
    (hg_cont.comp_of_eq continuous_neg.continuousAt (neg_neg x)).neg
  have hlip' : isLocallyLipschitzWithAt K ginv' (g' (-x)) :=
    (show g' (-x) = -(g x) by rw [hodd, neg_neg]).symm ▸
      isLocallyLipschitzWithAt_neg_conj (fun _ ↦ rfl) hlip
  obtain ⟨hstr', _, hlip_eq'⟩ := stronglyRegular_and_lopBound_of_globalInv hcont'
    (fun t ↦ by dsimp [ginv']; rw [hodd, neg_neg, hleft, neg_neg])
    (fun y ↦ by dsimp [ginv']; rw [hodd, neg_neg, hright, neg_neg]) hlip'
  exact ⟨hstr', by rw [← inv_inv (lopBound g' (-x)), ← hlip_eq',
    show g' (-x) = -(g x) by rw [hodd, neg_neg], lipBound_neg_conj (fun _ ↦ rfl) (g x),
    hlip_eq_val]⟩

private lemma affine_stronglyRegular_and_lopBound {g : ℝ → ℝ} {x₀ y₀ s : ℝ} (hs : 0 < s)
    (hg : ∀ t : ℝ, g t = y₀ + s * (t - x₀)) :
    isStronglyRegularAround g x₀ ∧ lopBound g x₀ = ENNReal.ofReal s := by
  let K : ℝ := s⁻¹; have hK : 0 < K := inv_pos.mpr hs
  let ginv : ℝ → ℝ := fun y ↦ x₀ + K * (y - y₀)
  obtain ⟨hstr, hlop, _⟩ :=
    stronglyRegular_and_lopBound_eq_of_globalInv (g := g) (ginv := ginv) (x := x₀) (K := K)
    (by rw [show g = fun t ↦ y₀ + s * (t - x₀) from funext hg]
        exact Continuous.continuousAt (by continuity))
    (fun t ↦ by dsimp [ginv, K]; rw [hg]; field_simp [hs.ne']; ring)
    (fun y ↦ by dsimp [ginv, K]; rw [hg]; field_simp [hs.ne']; ring)
    (isLocallyLipschitzWithAt_iff.mpr ⟨hK.le, Set.univ, Filter.univ_mem, fun y₁ _ y₂ _ ↦ by
      dsimp [ginv]; rw [show (x₀ + K * (y₁ - y₀)) - (x₀ + K * (y₂ - y₀)) = K * (y₁ - y₂) by
        ring, abs_mul, abs_of_pos hK]⟩)
    (fun r hr ↦ ⟨g x₀ + r / 2,
      by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
         exact half_lt_self hr,
      by linarith,
      by dsimp [ginv]; rw [add_sub_cancel_left, show (x₀ + K * (g x₀ + r / 2 - y₀)) -
           (x₀ + K * (g x₀ - y₀)) = K * (r / 2) by ring, abs_mul,
           abs_of_pos hK, abs_of_pos (half_pos hr)]⟩)
  exact ⟨hstr, by rw [hlop, ← ENNReal.ofReal_inv_of_pos hK, inv_inv]⟩

private lemma nonLipEstimator_pm_one_props :
    (isStronglyRegularAround (nonLipEstimator 1) 1 ∧ lopBound (nonLipEstimator 1) 1 = 1 / 2) ∧
    (isStronglyRegularAround (nonLipEstimator (-1)) (-1) ∧
      lopBound (nonLipEstimator (-1)) (-1) = 1 / 2) := by
  let ginv : ℝ → ℝ := fun y ↦ 1 + min (2 * (y - 1)) (y - 1)
  have hleft : Function.LeftInverse ginv (nonLipEstimator 1) := fun t ↦ by
    dsimp [ginv]; rw [nonLipEstimator_apply, ite_eq_right one_ne_zero, ite_eq_left rfl]
    rcases le_or_gt 1 t with ht | ht <;>
      [rw [max_eq_right (by linarith), add_sub_cancel_left, min_eq_right (by linarith)];
       rw [max_eq_left (by linarith), add_sub_cancel_left, min_eq_left (by linarith)]] <;> ring
  have hright : Function.RightInverse ginv (nonLipEstimator 1) := fun y ↦ by
    dsimp [ginv]; rw [nonLipEstimator_apply, ite_eq_right one_ne_zero, ite_eq_left rfl]
    rcases le_or_gt 1 y with hy | hy <;>
      [rw [min_eq_right (by linarith), add_sub_cancel_left, max_eq_right (by linarith)];
       rw [min_eq_left (by linarith), add_sub_cancel_left, max_eq_left (by linarith)]] <;> ring
  have hlip : isLocallyLipschitzWithAt 2 ginv (nonLipEstimator 1 1) :=
    isLocallyLipschitzWithAt_iff.mpr ⟨by norm_num, Set.univ, Filter.univ_mem, fun y₁ _ y₂ _ ↦ by
      dsimp [ginv]; rw [add_sub_add_left_eq_sub]
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [show 2 * (y₁ - 1) - 2 * (y₂ - 1) = 2 * (y₁ - y₂) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · rw [show (y₁ - 1) - (y₂ - 1) = y₁ - y₂ by ring]; linarith [abs_nonneg (y₁ - y₂)]⟩
  have hcont : ContinuousAt (nonLipEstimator 1) 1 := by
    rw [show nonLipEstimator 1 = fun t ↦ 1 + max ((t - 1) / 2) (t - 1) from
      funext fun _ ↦ by simp]; exact Continuous.continuousAt (by continuity)
  have h11 : nonLipEstimator 1 1 = 1 := by simp
  obtain ⟨hstr1, hlop1, hlip2⟩ := stronglyRegular_and_lopBound_eq_of_globalInv hcont hleft hright
    hlip fun r hr ↦ ⟨1 - r / 2, by
      rw [h11, Metric.mem_ball, Real.dist_eq, show (1 - r / 2 : ℝ) - 1 = -(r / 2) by ring,
        abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr,
      by rw [h11]; linarith, by
      dsimp [ginv]; rw [h11, sub_self, mul_zero, min_self, add_zero,
        show (1 - r / 2 : ℝ) - 1 = -(r / 2) by ring,
        min_eq_left (by linarith : 2 * -(r / 2) ≤ -(r / 2)), add_sub_cancel_left,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (half_pos hr)]⟩
  have hm1 := stronglyRegular_and_lopBound_neg_conj nonLipEstimator_neg_one hcont hleft hright
    hlip hlip2
  have hinv2 : (ENNReal.ofReal 2)⁻¹ = (1 / 2 : ℝ≥0∞) := by simp [ENNReal.ofReal_ofNat, one_div]
  exact ⟨⟨hstr1, hlop1.trans hinv2⟩, hm1.1, hm1.2.trans hinv2⟩

/-- Strong regularity and quantitative linear openness bounds `\label{in:HLcond1}` to
`\label{in:HLcond4}` for `nonLipEstimator x` (`Pall2.tex:1200-1244`). -/
theorem isStronglyRegularAround_and_lopBound_nonLipEstimator (x : ℝ) :
    isStronglyRegularAround (nonLipEstimator x) x ∧
      (1 / 2 : ℝ≥0∞) ≤ lopBound (nonLipEstimator x) x ∧
      (0 < |x| → |x| < 1 →
        lopBound (nonLipEstimator x) x = ENNReal.ofReal (1 / (2 * Real.sqrt |x|))) ∧
      (1 < |x| → lopBound (nonLipEstimator x) x = 1) ∧
      lopBound (nonLipEstimator 1) 1 = 1 / 2 ∧
      lopBound (nonLipEstimator (-1)) (-1) = 1 / 2 := by
  have h0 : isStronglyRegularAround (nonLipEstimator 0) 0 ∧
      (1 / 2 : ℝ≥0∞) ≤ lopBound (nonLipEstimator 0) 0 := by
    rw [nonLipEstimator_zero]; have hp := nonLipExampleInv_properties
    obtain ⟨hstr, hbd, _⟩ := stronglyRegular_and_lopBound_of_globalInv (K := 2)
      continuous_nonLipExampleFun.continuousAt hp.1 hp.2.1 (isLocallyLipschitzWithAt_iff.mpr
        ⟨by norm_num, Set.univ, Filter.univ_mem, fun y₁ _ y₂ _ ↦ by
          simpa [dist_eq_norm] using hp.2.2.dist_le_mul y₁ y₂⟩)
    exact ⟨hstr, by simpa [ENNReal.ofReal_ofNat, one_div] using hbd⟩
  have hmid {z : ℝ} (hz_pos : 0 < |z|) (hz_lt : |z| < 1) :
      isStronglyRegularAround (nonLipEstimator z) z ∧
        lopBound (nonLipEstimator z) z = ENNReal.ofReal (1 / (2 * Real.sqrt |z|)) ∧
        (1 / 2 : ℝ≥0∞) ≤ lopBound (nonLipEstimator z) z := by
    let s : ℝ := 1 / (2 * Real.sqrt |z|); have hs_pos : 0 < s := by positivity
    obtain ⟨hstr, hlop⟩ := affine_stronglyRegular_and_lopBound (g := nonLipEstimator z)
      (x₀ := z) (y₀ := Real.sign z * Real.sqrt |z|) hs_pos fun t ↦ by
        rw [nonLipEstimator_apply, ite_eq_right (abs_pos.mp hz_pos),
          ite_eq_right (fun e ↦ by simp [e] at hz_lt),
          ite_eq_right (fun e ↦ by simp [e] at hz_lt), ite_eq_left hz_lt]; dsimp [s]; ring
    exact ⟨hstr, hlop, by
      rw [hlop, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        simp [ENNReal.ofReal_ofNat, one_div]]
      exact ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity) (by linarith [Real.sqrt_le_one.mpr hz_lt.le]))⟩
  have hout {z : ℝ} (hz : 1 < |z|) :
      isStronglyRegularAround (nonLipEstimator z) z ∧ lopBound (nonLipEstimator z) z = 1 := by
    obtain ⟨hstr, hlop⟩ := affine_stronglyRegular_and_lopBound (g := nonLipEstimator z)
      (x₀ := z) (y₀ := z) one_pos fun t ↦ by
        rw [nonLipEstimator_apply, ite_eq_right (by rintro rfl; norm_num at hz),
          ite_eq_right (by rintro rfl; norm_num at hz),
          ite_eq_right (by rintro rfl; norm_num at hz), ite_eq_right hz.not_gt]; ring
    exact ⟨hstr, by simpa using hlop⟩
  let pm := nonLipEstimator_pm_one_props
  have hx_core : isStronglyRegularAround (nonLipEstimator x) x ∧
      (1 / 2 : ℝ≥0∞) ≤ lopBound (nonLipEstimator x) x := by
    by_cases hx0 : x = 0; · exact hx0 ▸ h0
    by_cases hx1 : x = 1; · exact hx1 ▸ ⟨pm.1.1, pm.1.2.symm ▸ le_rfl⟩
    by_cases hxm1 : x = -1; · exact hxm1 ▸ ⟨pm.2.1, pm.2.2.symm ▸ le_rfl⟩
    by_cases hxlt : |x| < 1
    · exact ⟨(hmid (abs_pos.mpr hx0) hxlt).1, (hmid (abs_pos.mpr hx0) hxlt).2.2⟩
    have hx_gt : 1 < |x| := lt_of_le_of_ne (not_lt.mp hxlt) fun e ↦ by
      rcases eq_or_eq_neg_of_abs_eq e.symm with rfl | rfl <;> contradiction
    exact ⟨(hout hx_gt).1, by rw [(hout hx_gt).2]; norm_num⟩
  exact ⟨hx_core.1, hx_core.2, fun h0 h1 ↦ (hmid h0 h1).2.1, fun h1 ↦ (hout h1).2,
    pm.1.2, pm.2.2⟩

/-- Exact infimum `⨅ x, lopBound (nonLipEstimator x) x = 1 / 2` and deduction of global
`2`-Lipschitz invertibility of `nonLipExampleFun` via Theorem `thm:gloinvest`
(`Pall2.tex:1243-1248`). -/
theorem nonLipExampleFun_globallyInvertible_via_thm :
    (⨅ x : ℝ, lopBound (nonLipEstimator x) x) = 1 / 2 ∧
      ∃ finv : ℝ → ℝ, Function.LeftInverse finv nonLipExampleFun ∧
        Function.RightInverse finv nonLipExampleFun ∧ LipschitzWith 2 finv := by
  have hiInf : (⨅ x : ℝ, lopBound (nonLipEstimator x) x) = 1 / 2 := le_antisymm
    ((iInf_le _ 1).trans_eq (isStronglyRegularAround_and_lopBound_nonLipEstimator 1).2.2.2.2.1)
    (le_iInf fun x ↦ (isStronglyRegularAround_and_lopBound_nonLipEstimator x).2.1)
  obtain ⟨_, finv, hleft, hright, hlip⟩ :=
    globallyInvertible_of_stronglyRegular_estimators_of_nontrivial continuous_nonLipExampleFun
      le_rfl (fun x ↦ ⟨isStrictMuEstimator_zero_nonLipEstimator x,
        (isStronglyRegularAround_and_lopBound_nonLipEstimator x).1⟩) (by rw [hiInf]; norm_num)
  rw [hiInf, show Real.toNNReal (((1 / 2 : ℝ≥0∞).toReal - 0)⁻¹) = 2 by
    norm_num [ENNReal.toReal_div]] at hlip
  exact ⟨hiInf, finv, hleft, hright, hlip⟩

end Papers.arxiv_2309_12277
