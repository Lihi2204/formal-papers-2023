module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Allen, Edward Bryden, "Exploring a
   modification of dp convergence", arXiv:2311.13450 (v4), https://arxiv.org/abs/2311.13450, DOI:
   https://doi.org/10.1016/j.na.2024.113598. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13450.Defs
public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.MyersSteenrod
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Geometry.Riemannian.ManifoldMorreyCompactness
import PaperLib.Geometry.Riemannian.UpperGradientEquiv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Counterexample to Proposition 2.6 at Small Hölder Threshold `D`

This module constructs a genuine-carrier counterexample to Proposition 2.6 (Section 2.1) in Brian
Allen and Edward Bryden, *Exploring a modification of `d_p` convergence* (`arXiv:2311.13450v4`,
`d_pFinal_v4.tex`, Section 2.1), which asserts that for arbitrary
`D > 0` and `p > n`, an isometry between `(M, d^D_{p,g,g_0})` and `(M, d^D_{p,h,g_0})` implies
`(M, g)` and `(M, h)` are isometric Riemannian manifolds.

On the compact, connected, oriented smooth `3`-manifold `M = UnitAddTorus (Fin 3)` with
`g₀ = g = UnitAddTorus.flatMetric 3`, `h = 4 • g₀`, `p = 4 > 3`, and `D = 1 / 8 > 0`:
* `modifiedDpDist g₀ g₀ 4 (1 / 8) x y = (1 / 8) * (g₀.edist x y).toReal ^ (1 / 4)` for all `x, y`
  (`modifiedDpDist_flatTorus3_eq_holder`),
* `modifiedDpDist h g₀ 4 (1 / 8) x y = (1 / 8) * (g₀.edist x y).toReal ^ (1 / 4)` for all `x, y`
  (`modifiedDpDist_flatTorus3_rescale4_eq_holder`), so `Equiv.refl _` is an isometry of modified
  `d_p` spaces,
* yet `(M, g₀)` and `(M, h)` are not isometric Riemannian manifolds
  (`not_nonempty_riemannianIsometry_flatTorus3_rescale4`, since `h.edist = 2 • g₀.edist`).

These are combined in `counterexample_prop_isometry_rigidity_small_D`.
-/

public section

namespace Papers.arxiv_2311_13450

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Pointwise Topology

noncomputable section

private lemma finrank_fin3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
  simp

private lemma flatMetric3_edist_ne_top (x y : UnitAddTorus (Fin 3)) :
    (UnitAddTorus.flatMetric 3).edist x y ≠ ⊤ :=
  ne_of_lt <| (UnitAddTorus.flatMetric 3).edist_lt_top_iff_mem_connectedComponent.mpr
    (by rw [PreconnectedSpace.connectedComponent_eq_univ x]; exact Set.mem_univ y)

private lemma flatMetric3_volume_eq_haar :
    (UnitAddTorus.flatMetric 3).volume = (volume : Measure (UnitAddTorus (Fin 3))) := by
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatRiemannianBundle 3
  let _ : IsContMDiffRiemannianBundle I3 ∞ (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatIsContMDiffRiemannianBundle 3
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatIsContinuousRiemannianBundle 3
  have hrb : ({ g := (UnitAddTorus.flatMetric 3).toRiemannianMetric } :
      RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x)) =
      UnitAddTorus.flatRiemannianBundle 3 := by
    cases hB : UnitAddTorus.flatRiemannianBundle 3 with
    | mk gB =>
      congr 1
      have hinner : (UnitAddTorus.flatMetric 3).toRiemannianMetric.inner = gB.inner := by
        funext x; ext v w
        have h1 : (UnitAddTorus.flatMetric 3).inner x v w =
            (UnitAddTorus.flatRiemannianBundle 3).g.inner x v w := by
          change (UnitAddTorus.flatMetric 3).inner x (v : Fin 3 → ℝ) (w : Fin 3 → ℝ) =
            inner ℝ (v : TangentSpace I3 x) w
          exact (UnitAddTorus.flatMetric_inner x v w).trans
            (UnitAddTorus.inner_flatTorus x v w).symm
        rw [hB] at h1; exact h1
      cases h₁ : (UnitAddTorus.flatMetric 3).toRiemannianMetric
      cases gB
      rw [h₁] at hinner
      dsimp only at hinner
      subst hinner
      rfl
  have hcongr : ∀ (rb₁ rb₂ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x)),
      rb₁ = rb₂ →
      ∀ (h₁ : let _ := rb₁; IsContinuousRiemannianBundle (Fin 3 → ℝ)
          (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x))
        (h₂ : let _ := rb₂; IsContinuousRiemannianBundle (Fin 3 → ℝ)
          (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x)),
        (let _ := rb₁; let _ := h₁; TauCeti.riemannianVolume I3 (UnitAddTorus (Fin 3))) =
        (let _ := rb₂; let _ := h₂; TauCeti.riemannianVolume I3 (UnitAddTorus (Fin 3))) := by
    rintro rb _ rfl h₁ h₂; congr 1
  rw [(UnitAddTorus.flatMetric 3).volume_eq_riemannianVolume]
  exact (hcongr _ _ hrb _ _).trans (UnitAddTorus.riemannianVolume_flatMetric_eq_volume (n := 3))

private lemma flatMetric3_volume_univ :
    (UnitAddTorus.flatMetric 3).volume Set.univ = 1 := by
  rw [flatMetric3_volume_eq_haar]
  let _ : RiemannianBundle
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x) :=
    UnitAddTorus.flatRiemannianBundle 3
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x) :=
    UnitAddTorus.flatIsContinuousRiemannianBundle 3
  rw [← UnitAddTorus.riemannianVolume_flatMetric_eq_volume (n := 3)]
  exact UnitAddTorus.riemannianVolume_flatMetric_univ (n := 3)

/-- `C^1` radial quadratic profile `s ↦ (R - s)_+^2 / (2 R)` with `|q'(s)| ≤ 1` for `s ≥ 0`. -/
private def quadProfile (R s : ℝ) : ℝ :=
  if s ≤ R then (R - s) ^ 2 / (2 * R) else 0

private lemma hasDerivAt_quadProfile {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (quadProfile R) (if s ≤ R then -(R - s) / R else 0) s := by
  rcases lt_trichotomy s R with hlt | heq | hgt
  · have hev : quadProfile R =ᶠ[𝓝 s] fun t ↦ (R - t) ^ 2 / (2 * R) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp [quadProfile, ht.le]
    have h1 : HasDerivAt (fun t ↦ (R - t) ^ 2 / (2 * R))
        (((2 : ℕ) * (R - s) ^ (2 - 1) * (0 - 1)) / (2 * R)) s :=
      (((hasDerivAt_const s R).sub (hasDerivAt_id s)).pow 2).div_const (2 * R)
    have hEq : (((2 : ℕ) * (R - s) ^ (2 - 1) * (0 - 1)) / (2 * R)) = -(R - s) / R := by
      push_cast; field_simp [hR.ne']; ring
    simp only [hlt.le, ↓reduceIte]
    rw [← hEq]
    exact h1.congr_of_eventuallyEq hev
  · subst heq
    simp only [le_rfl, ↓reduceIte, sub_self, neg_zero, zero_div]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (quadProfile s (s + t) - quadProfile s s)‖ ≤
        |t| / (2 * s) := fun t ht0 ↦ by
      simp only [quadProfile, le_rfl, ↓reduceIte, sub_self, zero_pow two_ne_zero, zero_div,
        sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : s + t ≤ s
      · simp only [ht, ↓reduceIte, abs_div, abs_of_pos (mul_pos two_pos hR)]
        have hsub : s - (s + t) = -t := by ring
        rw [hsub, neg_sq, abs_of_nonneg (sq_nonneg t), sq, ← mul_div_assoc, ← mul_assoc]
        have h1 : |t|⁻¹ * t * t = |t| := by
          have hsq : |t| * |t| = t * t := by rw [← sq, sq_abs, sq]
          rw [mul_assoc, ← hsq, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht0).ne', one_mul]
        rw [h1]
      · simp only [ht, ↓reduceIte, abs_zero, mul_zero]; positivity
    have h0 : Tendsto (fun t : ℝ ↦ |t| / (2 * s)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| / (2 * s)) := continuous_abs.div_const (2 * s)
      simpa only [abs_zero, zero_div] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hbd t ht) h0
  · have hev : quadProfile R =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by
        simp [quadProfile, not_le_of_gt ht]
    simp only [not_le_of_gt hgt, ↓reduceIte]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_one_quadProfile {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (quadProfile R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_quadProfile hR s).differentiableAt, ?_⟩
  have hderiv : deriv (quadProfile R) = fun s ↦ if s ≤ R then -(R - s) / R else 0 :=
    funext fun s ↦ (hasDerivAt_quadProfile hR s).deriv
  rw [hderiv]
  refine Continuous.if_le ((continuous_const.sub continuous_id).neg.div_const R) continuous_const
    continuous_id continuous_const fun s hs ↦ ?_
  simp [hs]

/-- On `UnitAddTorus (Fin 3)`, if `0 < r < 1 / 16`, then the closed geodesic ball of radius `r`
around `x` is contained in `UnitAddTorus.torusBall x (3 * r)`. -/
private lemma closedBall_flatMetric3_subset_torusBall (x : UnitAddTorus (Fin 3))
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 16) :
    {z : UnitAddTorus (Fin 3) | ((UnitAddTorus.flatMetric 3).edist x z).toReal ≤ r} ⊆
      UnitAddTorus.torusBall x (3 * r) := by
  classical
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  set R : ℝ := 3 * r
  set ε : ℝ := r / 2
  have hR_pos : 0 < R := by positivity
  have hR_half : R < 1 / 2 := by dsimp only [R]; linarith
  have hε_pos : 0 < ε := by positivity
  let sFun : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ Real.sqrt (‖v‖ ^ 2 + ε ^ 2)
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ quadProfile R (sFun v)
  have hs_pos : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ‖v‖ ^ 2 + ε ^ 2 := fun v ↦ by positivity
  have hs_c1 : ContDiff ℝ 1 sFun := by
    have hsq : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 + ε ^ 2) :=
      ((contDiff_norm_sq ℝ).of_le le_top).add contDiff_const
    exact hsq.sqrt fun v ↦ (hs_pos v).ne'
  have hψ_c1 : ContDiff ℝ 1 ψ := (contDiff_one_quadProfile hR_pos).comp hs_c1
  have hs_fderiv : ∀ v : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ sFun v‖ ≤ 1 := fun v ↦ by
    have hnorm_sq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 + ε ^ 2) =
        fun w ↦ inner ℝ w w + ε ^ 2 := funext fun w ↦ by rw [real_inner_self_eq_norm_sq]
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 + ε ^ 2)
        ((2 : ℝ) • innerSL ℝ v) v := by
      rw [hnorm_sq]
      have hin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ w w + ε ^ 2)
          ((fderivInnerCLM ℝ (v, v)).comp
            ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) + 0) v :=
        ((hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)).add (hasFDerivAt_const (ε ^ 2) v)
      have heq : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ w w + ε ^ 2) v =
          (2 : ℝ) • innerSL ℝ v := by
        rw [hin.fderiv]; ext w; simp [real_inner_comm]; ring
      exact heq ▸ hin.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt sFun
        ((1 / (2 * Real.sqrt (‖v‖ ^ 2 + ε ^ 2))) • ((2 : ℝ) • innerSL ℝ v)) v :=
      (Real.hasDerivAt_sqrt (hs_pos v).ne').comp_hasFDerivAt v h1
    rw [h2.fderiv, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), innerSL_apply_norm]
    have hle : ‖v‖ ≤ Real.sqrt (‖v‖ ^ 2 + ε ^ 2) := by
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ Real.sqrt (‖v‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hsq_pos : 0 < Real.sqrt (‖v‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (hs_pos v)
    rw [show 1 / (2 * Real.sqrt (‖v‖ ^ 2 + ε ^ 2)) * 2 = (Real.sqrt (‖v‖ ^ 2 + ε ^ 2))⁻¹ by
      field_simp [hsq_pos.ne']]
    exact (inv_mul_le_iff₀ hsq_pos).mpr (by linarith)
  have hψ_fderiv : ∀ v : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ v‖ ≤ 1 := fun v ↦ by
    have hcomp : HasFDerivAt ψ
        ((if sFun v ≤ R then -(R - sFun v) / R else 0) • fderiv ℝ sFun v) v :=
      (hasDerivAt_quadProfile hR_pos (sFun v)).comp_hasFDerivAt v
        (hs_c1.differentiable one_ne_zero v).hasFDerivAt
    rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
    have hq_le : |if sFun v ≤ R then -(R - sFun v) / R else 0| ≤ 1 := by
      split_ifs with hle
      · have hs_nn : 0 ≤ sFun v := Real.sqrt_nonneg _
        rw [abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos hR_pos]
        exact (div_le_one hR_pos).mpr (by linarith)
      · simp
    calc |if sFun v ≤ R then -(R - sFun v) / R else 0| * ‖fderiv ℝ sFun v‖
        ≤ 1 * 1 := mul_le_mul hq_le (hs_fderiv v) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hRε : 0 < R ^ 2 - ε ^ 2 := by dsimp only [R, ε]; nlinarith
  have hψ_supp : tsupport ψ ⊆ Metric.ball 0 R := by
    have hsub : Function.support ψ ⊆ Metric.closedBall 0 (Real.sqrt (R ^ 2 - ε ^ 2)) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hv_pos : 0 < ‖v‖ := (Real.sqrt_pos.mpr hRε).trans hgt
      have hsq_gt : R ^ 2 - ε ^ 2 < ‖v‖ ^ 2 := (Real.sqrt_lt' hv_pos).mp hgt
      have hs_gt : R < sFun v := by
        calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR_pos.le).symm
          _ < Real.sqrt (‖v‖ ^ 2 + ε ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith)
      exact hv (by simp [ψ, quadProfile, not_le_of_gt hs_gt])
    refine (closure_minimal hsub Metric.isClosed_closedBall).trans ?_
    refine Metric.closedBall_subset_ball ?_
    calc Real.sqrt (R ^ 2 - ε ^ 2) < Real.sqrt (R ^ 2) :=
          Real.sqrt_lt_sqrt hRε.le (by nlinarith)
      _ = R := Real.sqrt_sq hR_pos.le
  obtain ⟨y₀, hy₀⟩ := UnitAddTorus.surjective_ofEuclidean 3 x
  let φ : EuclideanSpace ℝ (Fin 3) → UnitAddTorus (Fin 3) :=
    fun v ↦ x + UnitAddTorus.ofEuclidean 3 v
  have hφ_loc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I3 1 φ := fun v ↦ by
    let hdiff : UnitAddTorus (Fin 3) ≃ₘ^1⟮I3, I3⟯ UnitAddTorus (Fin 3) :=
      { toEquiv := Equiv.addLeft x
        contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ contMDiff_const.add (contMDiff_apply (i := i))
        contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦
          contMDiff_const.add (contMDiff_apply (i := i)) }
    exact (UnitAddTorus.isLocalDiffeomorph_ofEuclidean 1 v).comp _ _
      (hdiff.isLocalDiffeomorph (UnitAddTorus.ofEuclidean 3 v))
  let Φ := (hφ_loc.isLocalDiffeomorphOn (Metric.ball 0 R)).partialDiffeomorphOfInjOn
    Metric.isOpen_ball (UnitAddTorus.injOn_add_ofEuclidean_ball x hR_half)
  let G : UnitAddTorus (Fin 3) → ℝ :=
    fun z ↦ if z ∈ UnitAddTorus.torusBall x R then ψ (Φ.symm z) else 0
  have hG_ball : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, G (φ v) = ψ v := fun v hv ↦ by
    have hmem : φ v ∈ UnitAddTorus.torusBall x R :=
      UnitAddTorus.mem_torusBall_iff.mpr ⟨v, by simpa using hv, rfl⟩
    simp only [G, hmem, ↓reduceIte]
    have hleft : Φ.symm (φ v) = v := by
      rw [show φ v = Φ v by simp [Φ]]
      exact Φ.toPartialEquiv.left_inv (by simpa [Φ] using hv)
    rw [hleft]
  have hG_out : ∀ z ∉ UnitAddTorus.torusBall x R, G z = 0 := fun z hz ↦ by
    dsimp only [G]; exact ite_eq_right_iff.2 fun h ↦ (hz h).elim
  have hG_c1 : ContMDiff I3 𝓘(ℝ) 1 G := fun z ↦ by
    by_cases hz : z ∈ UnitAddTorus.torusBall x R
    · have hnhds : G =ᶠ[𝓝 z] ψ ∘ Φ.symm :=
        Filter.eventually_of_mem ((UnitAddTorus.isOpen_torusBall x R).mem_nhds hz) fun y hy ↦ by
          simp only [G, hy, ↓reduceIte, Function.comp_apply]
      have hinv := Φ.contMDiffOn_invFun.contMDiffAt
        (Φ.open_target.mem_nhds (by simpa [Φ, UnitAddTorus.torusBall_def, φ] using hz))
      exact (hψ_c1.contMDiff.contMDiffAt.comp z hinv).congr_of_eventuallyEq hnhds
    · have hK_closed : IsClosed (φ '' tsupport ψ) :=
        (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).of_isClosed_subset
          (isClosed_tsupport ψ) (hψ_supp.trans Metric.ball_subset_closedBall)).image
          (continuous_const.add (UnitAddTorus.continuous_ofEuclidean 3))).isClosed
      have hz_not_mem : z ∉ φ '' tsupport ψ := fun ⟨v, hv, hzv⟩ ↦
        hz (UnitAddTorus.mem_torusBall_iff.mpr ⟨v, by simpa using hψ_supp hv, hzv⟩)
      have hnhds : G =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hz_not_mem] with y hy
        by_cases hyB : y ∈ UnitAddTorus.torusBall x R
        · obtain ⟨v, hvB, rfl⟩ := UnitAddTorus.mem_torusBall_iff.mp hyB
          rw [hG_ball v (by simpa using hvB)]
          exact image_eq_zero_of_notMem_tsupport fun hvK ↦ hy ⟨v, hvK, rfl⟩
        · exact hG_out y hyB
      exact contMDiffAt_const.congr_of_eventuallyEq hnhds
  let g₀ := UnitAddTorus.flatMetric 3
  have hG_grad : ∀ z : WithMetric g₀,
      ‖TauCeti.Manifold.mgradient I3 (G ∘ WithMetric.ofWithMetric) z‖ ≤ 1 := fun z ↦ by
    rw [← WithMetric.toWithMetric_ofWithMetric g₀ z,
      ← g₀.cotangentNorm_mvfderiv_eq_norm_mgradient G]
    let _ : RiemannianBundle (fun u : UnitAddTorus (Fin 3) ↦ TangentSpace I3 u) :=
      UnitAddTorus.flatRiemannianBundle 3
    let _ : IsContMDiffRiemannianBundle I3 ∞ (Fin 3 → ℝ)
        (fun u : UnitAddTorus (Fin 3) ↦ TangentSpace I3 u) :=
      UnitAddTorus.flatIsContMDiffRiemannianBundle 3
    have hcn : g₀.cotangentNorm z.ofWithMetric (mvfderiv I3 G z.ofWithMetric) =
        ‖TauCeti.Manifold.mgradient I3 G z.ofWithMetric‖ := by
      have hrb : ({ g := g₀.toRiemannianMetric } :
          RiemannianBundle (fun u : UnitAddTorus (Fin 3) ↦ TangentSpace I3 u)) =
          UnitAddTorus.flatRiemannianBundle 3 := by
        cases hB : UnitAddTorus.flatRiemannianBundle 3 with
        | mk gB =>
          congr 1
          have hinner : g₀.toRiemannianMetric.inner = gB.inner := by
            funext u; ext v w
            have h1 : g₀.inner u v w = (UnitAddTorus.flatRiemannianBundle 3).g.inner u v w := by
              change (UnitAddTorus.flatMetric 3).inner u (v : Fin 3 → ℝ) (w : Fin 3 → ℝ) =
                inner ℝ (v : TangentSpace I3 u) w
              exact (UnitAddTorus.flatMetric_inner u v w).trans
                (UnitAddTorus.inner_flatTorus u v w).symm
            rw [hB] at h1; exact h1
          cases h₁ : g₀.toRiemannianMetric
          cases gB
          rw [h₁] at hinner
          dsimp only at hinner
          subst hinner
          rfl
      rw [g₀.cotangentNorm_eq_norm_rieszDual]
      have hcongr : ∀ (rb₁ rb₂ :
            RiemannianBundle (fun u : UnitAddTorus (Fin 3) ↦ TangentSpace I3 u)),
          rb₁ = rb₂ →
            (let _ := rb₁; ‖Riemannian.Tensor.rieszDual z.ofWithMetric
              (mvfderiv I3 G z.ofWithMetric)‖) =
            (let _ := rb₂; ‖Riemannian.Tensor.rieszDual z.ofWithMetric
              (mvfderiv I3 G z.ofWithMetric)‖) := by
        rintro rb _ rfl; rfl
      refine (hcongr _ _ hrb).trans (congrArg norm ?_)
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [Riemannian.Tensor.inner_rieszDual, TauCeti.Manifold.inner_mgradient]
    rw [hcn]
    by_cases hz : z.ofWithMetric ∈ UnitAddTorus.torusBall x R
    · obtain ⟨v, hv, hzv⟩ := UnitAddTorus.mem_torusBall_iff.mp hz
      have hzo : z.ofWithMetric = UnitAddTorus.ofEuclidean 3 (y₀ + v) := by
        rw [← hzv, ← hy₀, UnitAddTorus.ofEuclidean_add]
      rw [hzo, UnitAddTorus.norm_mgradient_ofEuclidean
        (hG_c1.mdifferentiable one_ne_zero _), _root_.gradient, LinearIsometryEquiv.norm_map]
      have hev : (G ∘ UnitAddTorus.ofEuclidean 3) =ᶠ[𝓝 (y₀ + v)] ψ ∘ fun w ↦ w - y₀ := by
        have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 3) | w - y₀ ∈ Metric.ball 0 R} :=
          Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)
        have hmem : y₀ + v ∈ {w : EuclideanSpace ℝ (Fin 3) | w - y₀ ∈ Metric.ball 0 R} := by
          simpa using hv
        filter_upwards [hopen.mem_nhds hmem] with w hw
        have h1 : UnitAddTorus.ofEuclidean 3 w = φ (w - y₀) := by
          dsimp only [φ]
          rw [← hy₀, ← UnitAddTorus.ofEuclidean_add, add_sub_cancel]
        simp only [Function.comp_apply, h1, hG_ball (w - y₀) hw]
      have hfderiv : fderiv ℝ (G ∘ UnitAddTorus.ofEuclidean 3) (y₀ + v) = fderiv ℝ ψ v := by
        rw [hev.fderiv_eq]
        have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w - y₀)
            (ContinuousLinearMap.id ℝ _) (y₀ + v) := (hasFDerivAt_id (y₀ + v)).sub_const y₀
        have hψd : HasFDerivAt ψ (fderiv ℝ ψ ((y₀ + v) - y₀)) ((y₀ + v) - y₀) :=
          (hψ_c1.differentiable one_ne_zero _).hasFDerivAt
        have htr := hψd.comp (y₀ + v) hsub
        simpa only [add_sub_cancel_left, ContinuousLinearMap.comp_id] using htr.fderiv
      rw [hfderiv]
      exact hψ_fderiv v
    · have hK_closed : IsClosed (φ '' tsupport ψ) :=
        (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).of_isClosed_subset
          (isClosed_tsupport ψ) (hψ_supp.trans Metric.ball_subset_closedBall)).image
          (continuous_const.add (UnitAddTorus.continuous_ofEuclidean 3))).isClosed
      have hz_not_mem : z.ofWithMetric ∉ φ '' tsupport ψ := fun ⟨v, hv, hzv⟩ ↦
        hz (UnitAddTorus.mem_torusBall_iff.mpr ⟨v, by simpa using hψ_supp hv, hzv⟩)
      have hnhds : G =ᶠ[𝓝 z.ofWithMetric] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hz_not_mem] with y hy
        by_cases hyB : y ∈ UnitAddTorus.torusBall x R
        · obtain ⟨v, hvB, rfl⟩ := UnitAddTorus.mem_torusBall_iff.mp hyB
          rw [hG_ball v (by simpa using hvB)]
          exact image_eq_zero_of_notMem_tsupport fun hvK ↦ hy ⟨v, hvK, rfl⟩
        · exact hG_out y hyB
      have hm0 : TauCeti.Manifold.mgradient I3 G z.ofWithMetric = 0 := by
        have hmv : mvfderiv I3 G z.ofWithMetric = 0 := by
          ext u
          rw [mvfderiv_apply_eq_mfderiv_apply, hnhds.mfderiv_eq, mfderiv_const]; rfl
        refine ext_inner_right ℝ fun u ↦ ?_
        rw [TauCeti.Manifold.inner_mgradient, hmv, zero_apply, inner_zero_left]
      rw [hm0, norm_zero]; exact zero_le_one
  have : CompactSpace (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.compactSpace
  have : ConnectedSpace (WithMetric g₀) :=
    (WithMetric.homeomorph g₀).symm.surjective.connectedSpace
      (WithMetric.homeomorph g₀).symm.continuous
  have : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space
  have hW_G := TauCeti.Manifold.hasWeakMGradientLp_of_contMDiff (I := I3) (M := WithMetric g₀)
    (p := 2) (by norm_num) (hG_c1.comp (WithMetric.contMDiff_ofWithMetric (k := 1)))
  have hG_lip := RiemannianManifold.lipschitz_of_hasWeakMGradientLp_bound (I := I3)
    (M := WithMetric g₀) (p := 2) (by norm_num)
    (hG_c1.continuous.comp WithMetric.continuous_ofWithMetric) hW_G zero_le_one
    (Filter.Eventually.of_forall hG_grad)
  intro z hz
  by_contra hz_not
  have h1 := hG_lip (WithMetric.toWithMetric g₀ x) (WithMetric.toWithMetric g₀ z)
  simp only [Function.comp_apply, one_mul] at h1
  rw [← g₀.edist_eq_riemannianEDist_withMetric x z] at h1
  have hGx : G x = (25 / 24 : ℝ) * r := by
    have hx0 : φ 0 = x := by simp [φ]
    rw [← hx0, hG_ball 0 (Metric.mem_ball_self hR_pos)]
    simp only [ψ, sFun, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε_pos.le,
      quadProfile]
    have hεR : ε ≤ R := by dsimp only [R, ε]; linarith
    simp only [hεR, ↓reduceIte]
    dsimp only [R, ε]
    field_simp [hr0.ne']; ring
  rw [hGx, hG_out z hz_not, sub_zero, abs_of_pos (by positivity)] at h1
  have hzr : (g₀.edist x z).toReal ≤ r := hz
  linarith

/-- Volume bound for closed geodesic balls in the flat `3`-torus when `0 < r < 1 / 16`. -/
private lemma flatMetric3_volume_closedBall_le_of_lt (x : UnitAddTorus (Fin 3))
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 16) :
    (UnitAddTorus.flatMetric 3).volume
        {z : UnitAddTorus (Fin 3) | ((UnitAddTorus.flatMetric 3).edist x z).toReal ≤ r} ≤
      ENNReal.ofReal (216 * r ^ 3) := by
  have hR_half : 3 * r < 1 / 2 := by linarith
  calc (UnitAddTorus.flatMetric 3).volume
        {z | ((UnitAddTorus.flatMetric 3).edist x z).toReal ≤ r}
      ≤ (UnitAddTorus.flatMetric 3).volume (UnitAddTorus.torusBall x (3 * r)) :=
        measure_mono (closedBall_flatMetric3_subset_torusBall x hr0 hr)
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (3 * r)) := by
        rw [flatMetric3_volume_eq_haar, UnitAddTorus.volume_torusBall x hR_half]
    _ ≤ ENNReal.ofReal (216 * r ^ 3) := by
        let e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
        have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (3 * r) ⊆
            (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
              Set.pi Set.univ (fun _ ↦ Set.Icc (-(3 * r)) (3 * r)) := by
          intro v hv i _
          have h1 : |v.ofLp i| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have h2 : ‖v‖ < 3 * r := by simpa [Metric.mem_ball, dist_zero_right] using hv
          exact abs_le.mp (h1.trans h2.le)
        calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (3 * r))
            ≤ volume ((EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
                Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-(3 * r)) (3 * r))) :=
              measure_mono hsub
          _ = volume (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-(3 * r)) (3 * r))) := by
              have hm : MeasurableSet
                  (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-(3 * r)) (3 * r))) :=
                MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
              exact e.measure_preimage hm.nullMeasurableSet
          _ = ∏ _ : Fin 3, ENNReal.ofReal (3 * r - -(3 * r)) := by
              rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Icc]
          _ = ENNReal.ofReal (216 * r ^ 3) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.ofReal_pow (by linarith)]
              congr 1; ring

/-- **Exact formula for `d^{1/8}_{4, g₀, g₀}` on the flat `3`-torus**:
for `g₀ = UnitAddTorus.flatMetric 3`, `p = 4`, and `D = 1 / 8`, the modified `d_p` distance
saturates its Hölder upper bound `(1 / 8) * d_{g₀}(x, y)^{1/4}` identically on `T³ × T³`. -/
theorem modifiedDpDist_flatTorus3_eq_holder (x y : UnitAddTorus (Fin 3)) :
    modifiedDpDist (UnitAddTorus.flatMetric 3) (UnitAddTorus.flatMetric 3) 4 (1 / 8) x y =
      (1 / 8 : ℝ) * ((UnitAddTorus.flatMetric 3).edist x y).toReal ^ ((1 : ℝ) / 4) := by
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  set g₀ := UnitAddTorus.flatMetric 3
  have hn : 0 < Module.finrank ℝ (Fin 3 → ℝ) := by rw [finrank_fin3]; norm_num
  have hp : (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < (4 : ℝ) := by rw [finrank_fin3]; norm_num
  have hα : ((4 : ℝ) - (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)) / 4 = 1 / 4 := by
    rw [finrank_fin3]; norm_num
  refine le_antisymm ?_ ?_
  · simpa only [hα] using modifiedDpDist_le_holder g₀ g₀ hn hp (by norm_num : (0 : ℝ) ≤ 1 / 8) x y
  · by_cases hxy : x = y
    · subst hxy; simp
    set r : ℝ := (g₀.edist x y).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos
      (by rwa [ne_eq, g₀.edist_eq_zero_iff]) (flatMetric3_edist_ne_top x y)
    set L : ℝ := (1 / 8 : ℝ) * r ^ (-(3 : ℝ) / 4)
    have hL_pos : 0 < L := by positivity
    let w : UnitAddTorus (Fin 3) → ℝ := fun z ↦ L * min (g₀.edist x z).toReal r
    have hLr : L * r = (1 / 8 : ℝ) * r ^ ((1 : ℝ) / 4) := by
      dsimp only [L]
      rw [mul_assoc, ← Real.rpow_add_one hr_pos.ne']
      norm_num
    have hw_val : |w x - w y| = (1 / 8 : ℝ) * r ^ ((1 : ℝ) / 4) := by
      have hwx : w x = 0 := by simp [w, min_eq_left hr_pos.le]
      have hwy : w y = (1 / 8 : ℝ) * r ^ ((1 : ℝ) / 4) := by simp [w, r, hLr]
      rw [hwx, hwy, zero_sub, abs_neg, abs_of_pos (by positivity)]
    have hw_lip : ∀ a b : UnitAddTorus (Fin 3), |w a - w b| ≤ L * (g₀.edist a b).toReal := by
      intro a b
      dsimp only [w]
      rw [← mul_sub, abs_mul, abs_of_pos hL_pos]
      refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
      have hmin : |min (g₀.edist x a).toReal r - min (g₀.edist x b).toReal r| ≤
          |(g₀.edist x a).toReal - (g₀.edist x b).toReal| := by
        rcases le_total (g₀.edist x a).toReal r with ha | ha <;>
          rcases le_total (g₀.edist x b).toReal r with hb | hb <;>
          simp only [min_eq_left, min_eq_right, ha, hb]
        · exact le_rfl
        · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
          linarith
        · simp
      refine hmin.trans ?_
      rw [abs_sub_le_iff]
      constructor
      · have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨flatMetric3_edist_ne_top x b, flatMetric3_edist_ne_top b a⟩) (g₀.edist_triangle x b a)
        rw [ENNReal.toReal_add (flatMetric3_edist_ne_top x b) (flatMetric3_edist_ne_top b a),
          g₀.edist_comm b a] at ht
        linarith
      · have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨flatMetric3_edist_ne_top x a, flatMetric3_edist_ne_top a b⟩) (g₀.edist_triangle x a b)
        rw [ENNReal.toReal_add (flatMetric3_edist_ne_top x a) (flatMetric3_edist_ne_top a b)] at ht
        linarith
    have hw_holder : holderSeminorm g₀ 4 w ≤ ENNReal.ofReal (1 / 8) := by
      rw [holderSeminorm_le_ofReal_iff g₀ hn hp (by norm_num)]
      intro a b
      rw [hα]
      by_cases hle : r ≤ (g₀.edist a b).toReal
      · have hwa0 : 0 ≤ w a := mul_nonneg hL_pos.le (le_min ENNReal.toReal_nonneg hr_pos.le)
        have hwb0 : 0 ≤ w b := mul_nonneg hL_pos.le (le_min ENNReal.toReal_nonneg hr_pos.le)
        have hwa1 : w a ≤ (1 / 8 : ℝ) * r ^ ((1 : ℝ) / 4) := by
          rw [← hLr]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
        have hwb1 : w b ≤ (1 / 8 : ℝ) * r ^ ((1 : ℝ) / 4) := by
          rw [← hLr]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
        have habs : |w a - w b| ≤ (1 / 8 : ℝ) * r ^ ((1 : ℝ) / 4) := by
          rw [abs_sub_le_iff]; constructor <;> linarith
        exact habs.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr_pos.le hle (by norm_num)) (by norm_num))
      · push Not at hle
        have hd_nn : 0 ≤ (g₀.edist a b).toReal := ENNReal.toReal_nonneg
        by_cases hd0 : (g₀.edist a b).toReal = 0
        · exact (hw_lip a b).trans (by rw [hd0, mul_zero]; positivity)
        · have hd_pos : 0 < (g₀.edist a b).toReal := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          refine (hw_lip a b).trans ?_
          dsimp only [L]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hdecomp : r ^ (-(3 : ℝ) / 4) * (g₀.edist a b).toReal =
              ((g₀.edist a b).toReal / r) ^ ((3 : ℝ) / 4) *
                (g₀.edist a b).toReal ^ ((1 : ℝ) / 4) := by
            rw [Real.div_rpow hd_pos.le hr_pos.le, div_eq_mul_inv]
            calc r ^ (-(3 : ℝ) / 4) * (g₀.edist a b).toReal
                = (r ^ ((3 : ℝ) / 4))⁻¹ *
                    ((g₀.edist a b).toReal ^ ((3 : ℝ) / 4) *
                      (g₀.edist a b).toReal ^ ((1 : ℝ) / 4)) := by
                  rw [← Real.rpow_add hd_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num,
                    Real.rpow_one, ← Real.rpow_neg hr_pos.le,
                    show -((3 : ℝ) / 4) = -(3 : ℝ) / 4 by ring]
              _ = (g₀.edist a b).toReal ^ ((3 : ℝ) / 4) * (r ^ ((3 : ℝ) / 4))⁻¹ *
                    (g₀.edist a b).toReal ^ ((1 : ℝ) / 4) := by ring
          rw [hdecomp]
          have hfrac : ((g₀.edist a b).toReal / r) ^ ((3 : ℝ) / 4) ≤ 1 := by
            simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity)
              ((div_le_one hr_pos).mpr hle.le) (by norm_num : (0 : ℝ) ≤ 3 / 4)
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hd_pos.le _)
    have hw_energy : HasWeakGradEnergyLe g₀ 4 w := by
      have _ : CompactSpace (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.compactSpace
      have _ : ConnectedSpace (WithMetric g₀) :=
        (WithMetric.homeomorph g₀).symm.surjective.connectedSpace
          (WithMetric.homeomorph g₀).symm.continuous
      have _ : RegularSpace (WithMetric g₀) := (WithMetric.homeomorph g₀).isInducing.regularSpace
      have _ : T0Space (WithMetric g₀) := (WithMetric.homeomorph g₀).isEmbedding.t0Space
      have _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space
      let _ : MetricSpace (WithMetric g₀) :=
        TauCeti.MetricSpace.ofRiemannianMetric I3 (WithMetric g₀)
      have hw_lip_wm : ∀ a b : WithMetric g₀,
          |(w ∘ WithMetric.ofWithMetric) a - (w ∘ WithMetric.ofWithMetric) b| ≤
            L * (Manifold.riemannianEDist I3 a b).toReal := fun a b ↦ by
        simp only [Function.comp_apply]
        have h := hw_lip a.ofWithMetric b.ofWithMetric
        rwa [g₀.edist_eq_riemannianEDist_withMetric,
          WithMetric.toWithMetric_ofWithMetric, WithMetric.toWithMetric_ofWithMetric] at h
      have hu_lip : LipschitzWith ⟨L, hL_pos.le⟩ (w ∘ WithMetric.ofWithMetric) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          rw [Real.dist_eq,
            TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := WithMetric g₀) I3 a b]
          exact hw_lip_wm a b
      have hw_cont : Continuous w :=
        (hu_lip.continuous.comp (WithMetric.homeomorph g₀).symm.continuous).congr fun z ↦ by
          simp [WithMetric.coe_homeomorph_symm]
      obtain ⟨grad, hW, _⟩ := RiemannianManifold.hasWeakMGradientLp_of_lipschitz (I := I3)
        (M := WithMetric g₀) (p := 4) (by norm_num) hL_pos.le hw_lip_wm
      let B : Set (UnitAddTorus (Fin 3)) := {z | (g₀.edist x z).toReal ≤ r}
      have hcont_d : Continuous fun z : UnitAddTorus (Fin 3) ↦ (g₀.edist x z).toReal :=
        (continuousOn_univ.mp <| g₀.continuousOn_toReal_edist.mono fun q _ ↦
          g₀.edist_lt_top_iff_mem_connectedComponent.mpr
            (by rw [PreconnectedSpace.connectedComponent_eq_univ q.1]; trivial)).comp
          (continuous_const.prodMk continuous_id)
      have hB_closed : IsClosed B := isClosed_le hcont_d continuous_const
      let Bw : Set (WithMetric g₀) := WithMetric.ofWithMetric ⁻¹' B
      have hBw_closed : IsClosed Bw := hB_closed.preimage WithMetric.continuous_ofWithMetric
      let h_ug : WithMetric g₀ → ℝ≥0∞ := Bw.indicator (fun _ ↦ ENNReal.ofReal L)
      have hh_meas : AEMeasurable h_ug (TauCeti.riemannianVolume I3 (WithMetric g₀)) :=
        (measurable_const.indicator hBw_closed.measurableSet).aemeasurable
      have hh_lp : eLpNorm h_ug (ENNReal.ofReal 4)
          (TauCeti.riemannianVolume I3 (WithMetric g₀)) < ⊤ := by
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofReal_ne_top
          hh_meas.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
        calc ∫⁻ z, ‖h_ug z‖ₑ ^ (4 : ℝ) ∂TauCeti.riemannianVolume I3 (WithMetric g₀)
            ≤ ∫⁻ _z, (ENNReal.ofReal L) ^ (4 : ℝ) ∂TauCeti.riemannianVolume I3 (WithMetric g₀) := by
              refine lintegral_mono fun z ↦ ?_
              by_cases hz : z ∈ Bw
              · simp [h_ug, hz]
              · simp [h_ug, hz]
          _ = (ENNReal.ofReal L) ^ (4 : ℝ) *
                (TauCeti.riemannianVolume I3 (WithMetric g₀)) Set.univ := by
              rw [lintegral_const]
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
              ENNReal.ofReal_ne_top) (measure_lt_top _ _)
      have hh_wug : IsWeakUpperGradient 4 (TauCeti.riemannianVolume I3 (WithMetric g₀))
          (w ∘ WithMetric.ofWithMetric) h_ug := by
        refine (hu_lip.locallyLipschitz.isWeakUpperGradient_descendingSlope (by norm_num) _).mono
          fun z ↦ ?_
        by_cases hz : z ∈ Bw
        · simp only [h_ug, Set.indicator_of_mem hz]
          have h1 := hu_lip.descendingSlope_le z
          exact h1.trans_eq (ENNReal.ofReal_eq_coe_nnreal hL_pos.le).symm
        · simp only [h_ug, Set.indicator_of_notMem hz]
          have hopen : IsOpen Bwᶜ := hBw_closed.isOpen_compl
          have hmin : IsLocalMin
              (fun y : WithMetric g₀ ↦ ((w ∘ WithMetric.ofWithMetric) y : EReal)) z := by
            filter_upwards [hopen.mem_nhds hz] with y hy
            have hzy : r < (g₀.edist x z.ofWithMetric).toReal := not_le.mp hz
            have hyy : r < (g₀.edist x y.ofWithMetric).toReal := not_le.mp hy
            simp only [Function.comp_apply, w, min_eq_right hzy.le, min_eq_right hyy.le, le_rfl]
          rw [hmin.descendingSlope_eq_zero]
      have hmin_grad :=
        RiemannianManifold.isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous
          (by norm_num) hu_lip.continuous hW
      have hgrad_le_ae : ∀ᵐ z ∂(TauCeti.riemannianVolume I3 (WithMetric g₀)),
          ‖grad z‖ ^ (4 : ℝ) ≤ Bw.indicator (fun _ ↦ L ^ (4 : ℝ)) z := by
        filter_upwards [hmin_grad.le_ae hh_meas hh_lp hh_wug] with z hz
        by_cases hzb : z ∈ Bw
        · simp only [h_ug, Set.indicator_of_mem hzb] at hz ⊢
          have hnle : ‖grad z‖ ≤ L := by
            rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hL_pos.le] at hz; exact hz
          exact Real.rpow_le_rpow (norm_nonneg _) hnle (by norm_num)
        · simp only [h_ug, Set.indicator_of_notMem hzb] at hz ⊢
          have hn0 : ‖grad z‖ = 0 := by
            rw [le_zero_iff, eNorm_eq_zero] at hz; exact norm_eq_zero.mpr hz
          rw [hn0, Real.zero_rpow (by norm_num)]
      have hint_bound : (∫ z : WithMetric g₀, ‖grad z‖ ^ (4 : ℝ)
            ∂(TauCeti.riemannianVolume I3 (WithMetric g₀))) ≤
          L ^ (4 : ℝ) * (g₀.volume B).toReal := by
        have hmeas_ind : Integrable (Bw.indicator fun _ : WithMetric g₀ ↦ L ^ (4 : ℝ))
            (TauCeti.riemannianVolume I3 (WithMetric g₀)) :=
          (integrable_const _).indicator hBw_closed.measurableSet
        have hle := integral_mono_ae (hW.integrable_norm_rpow (by norm_num)) hmeas_ind hgrad_le_ae
        rw [integral_indicator hBw_closed.measurableSet, setIntegral_const, smul_eq_mul,
          mul_comm] at hle
        have hvol_eq : (TauCeti.riemannianVolume I3 (WithMetric g₀)) Bw = g₀.volume B := by
          rw [g₀.volume_def, Measure.map_apply WithMetric.continuous_ofWithMetric.measurable
            hB_closed.measurableSet]
        rwa [Measure.real, hvol_eq] at hle
      rw [hasWeakGradEnergyLe_iff]
      refine ⟨hw_cont, grad, hW, hint_bound.trans ?_⟩
      have hL4 : L ^ (4 : ℝ) = (1 / 4096 : ℝ) * r ^ (-(3 : ℝ)) := by
        dsimp only [L]
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr_pos.le _),
          ← Real.rpow_mul hr_pos.le]
        norm_num
      by_cases hr16 : r < 1 / 16
      · have hv_le : (g₀.volume B).toReal ≤ 216 * r ^ 3 := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (flatMetric3_volume_closedBall_le_of_lt x hr_pos hr16)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
        calc L ^ (4 : ℝ) * (g₀.volume B).toReal
            ≤ ((1 / 4096 : ℝ) * r ^ (-(3 : ℝ))) * (216 * r ^ 3) := by
              rw [hL4]; exact mul_le_mul_of_nonneg_left hv_le (by positivity)
          _ = (216 / 4096 : ℝ) * (r ^ (-(3 : ℝ)) * r ^ (3 : ℝ)) := by
              rw [← Real.rpow_natCast r 3]; norm_num; ring
          _ = 216 / 4096 := by
              rw [← Real.rpow_add hr_pos]; norm_num
          _ ≤ 1 := by norm_num
      · push Not at hr16
        have hv_le : (g₀.volume B).toReal ≤ 1 := by
          have h1 : g₀.volume B ≤ 1 :=
            (measure_mono (Set.subset_univ B)).trans_eq flatMetric3_volume_univ
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
        have hr_inv : r ^ (-(3 : ℝ)) ≤ 4096 := by
          rw [Real.rpow_neg hr_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hpow : (1 / 4096 : ℝ) ≤ r ^ 3 := by
            calc (1 / 4096 : ℝ) = (1 / 16 : ℝ) ^ 3 := by norm_num
              _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr16 3
          exact (inv_le_comm₀ (pow_pos hr_pos 3) (by norm_num)).mpr (by linarith)
        calc L ^ (4 : ℝ) * (g₀.volume B).toReal
            ≤ ((1 / 4096 : ℝ) * r ^ (-(3 : ℝ))) * 1 := by
              rw [hL4]; exact mul_le_mul_of_nonneg_left hv_le (by positivity)
          _ ≤ (1 / 4096 : ℝ) * 4096 := by linarith
          _ = 1 := by norm_num
    rw [← hw_val]
    exact abs_sub_le_modifiedDpDist g₀ g₀ hn hp (by norm_num)
      ((isAdmissibleModifiedDp_iff ..).mpr ⟨hw_energy, hw_holder⟩) x y

/-- **Exact formula for `d^{1/8}_{4, 4 g₀, g₀}` on the flat `3`-torus**:
rescaling `g` to `h = 4 • g₀` (`λ = 2`) shrinks the `4`-Dirichlet energy by `2^{3 - 4} = 1 / 2`, so
every `g₀`-admissible test function remains `h`-admissible and `d^{1/8}_{4, 4 g₀, g₀}` coincides
identically with `(1 / 8) * d_{g₀}^{1/4}`. -/
theorem modifiedDpDist_flatTorus3_rescale4_eq_holder (x y : UnitAddTorus (Fin 3)) :
    modifiedDpDist
        ((UnitAddTorus.flatMetric 3).rescale (fun _ ↦ (4 : ℝ)) contMDiff_const
          (fun _ ↦ by norm_num))
        (UnitAddTorus.flatMetric 3) 4 (1 / 8) x y =
      (1 / 8 : ℝ) * ((UnitAddTorus.flatMetric 3).edist x y).toReal ^ ((1 : ℝ) / 4) := by
  set g₀ := UnitAddTorus.flatMetric 3
  set h := g₀.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
  have hn : 0 < Module.finrank ℝ (Fin 3 → ℝ) := by rw [finrank_fin3]; norm_num
  have hp : (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < (4 : ℝ) := by rw [finrank_fin3]; norm_num
  have hα : ((4 : ℝ) - (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)) / 4 = 1 / 4 := by
    rw [finrank_fin3]; norm_num
  refine le_antisymm ?_ ?_
  · simpa only [hα] using modifiedDpDist_le_holder h g₀ hn hp (by norm_num : (0 : ℝ) ≤ 1 / 8) x y
  · rw [← modifiedDpDist_flatTorus3_eq_holder x y, modifiedDpDist_def]
    refine Real.sSup_le ?_ (modifiedDpDist_nonneg h g₀ 4 (1 / 8) x y)
    rintro r ⟨f, hf_adm, rfl⟩
    obtain ⟨hfE, hfH⟩ := (isAdmissibleModifiedDp_iff ..).mp hf_adm
    have hh_eq : h = g₀.rescale (fun _ ↦ (2 : ℝ) ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_pos (by norm_num : (0 : ℝ) < 2)) := by
      ext z u v; simp [h]; norm_num
    have hsc := (hasWeakGradEnergyLe_rescale_const_sq g₀ (p := 4) (lam := 2)
      (by norm_num) (by norm_num) f).mpr hfE
    rw [← hh_eq] at hsc
    obtain ⟨hf_cont, grad, hW, hE⟩ := (hasWeakGradEnergyLe_iff ..).mp hsc
    set c : ℝ := ((2 : ℝ) ^ (((4 : ℝ) - (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)) / 4))⁻¹
    have hc_pos : 0 < c := by positivity
    have hc_le : c ≤ 1 := by
      dsimp only [c]; rw [hα]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
    have hcf_eq : (c • fun z ↦ (2 : ℝ) ^ (((4 : ℝ) - (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)) / 4) *
        f z) = f := funext fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, c]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', one_mul]
    have hfE_h : HasWeakGradEnergyLe h 4 f := by
      rw [hasWeakGradEnergyLe_iff h]
      refine ⟨hcf_eq ▸ continuous_const.mul hf_cont, c • grad, ?_, ?_⟩
      · have hWc := hW.smul c
        have hfun : (c • ((fun z ↦ (2 : ℝ) ^
              (((4 : ℝ) - (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)) / 4) *
            f z) ∘ (WithMetric.ofWithMetric : WithMetric h → UnitAddTorus (Fin 3)))) =
            f ∘ (WithMetric.ofWithMetric : WithMetric h → UnitAddTorus (Fin 3)) :=
          funext fun z ↦ by simpa using congrFun hcf_eq z.ofWithMetric
        rwa [hfun] at hWc
      · have hfn : (fun z : WithMetric h ↦ ‖(c • grad) z‖ ^ (4 : ℝ)) =
            fun z ↦ c ^ (4 : ℝ) * ‖grad z‖ ^ (4 : ℝ) := funext fun z ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
            Real.mul_rpow hc_pos.le (norm_nonneg _)]
        rw [hfn, integral_const_mul]
        have hc4 : c ^ (4 : ℝ) ≤ 1 := by
          simpa only [Real.one_rpow] using
            Real.rpow_le_rpow hc_pos.le hc_le (by norm_num : (0 : ℝ) ≤ 4)
        exact (mul_le_mul hc4 hE (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) 4)
          zero_le_one).trans_eq (one_mul 1)
    exact abs_sub_le_modifiedDpDist h g₀ hn hp (by norm_num)
      ((isAdmissibleModifiedDp_iff ..).mpr ⟨hfE_h, hfH⟩) x y

/-- The flat `3`-torus `(T³, g₀)` and its rescaling `(T³, 4 g₀)` are not isometric Riemannian
manifolds. -/
theorem not_nonempty_riemannianIsometry_flatTorus3_rescale4 :
    ¬ Nonempty (TauCeti.RiemannianIsometry
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (WithMetric (UnitAddTorus.flatMetric 3))
      (WithMetric ((UnitAddTorus.flatMetric 3).rescale (fun _ ↦ (4 : ℝ))
        contMDiff_const (fun _ ↦ by norm_num)))) := by
  rintro ⟨Φ⟩
  set g₀ := UnitAddTorus.flatMetric 3
  set h := g₀.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
  have hh_eq : h = g₀.rescale (fun _ ↦ (2 : ℝ) ^ 2) contMDiff_const
      (fun _ ↦ sq_pos_of_pos (by norm_num : (0 : ℝ) < 2)) := by
    ext z u v; simp [h]; norm_num
  let e : UnitAddTorus (Fin 3) ≃ UnitAddTorus (Fin 3) :=
    { toFun := fun x ↦ (Φ (WithMetric.toWithMetric g₀ x)).ofWithMetric
      invFun := fun y ↦ (Φ.symm (WithMetric.toWithMetric h y)).ofWithMetric
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  have he_edist : ∀ x y : UnitAddTorus (Fin 3),
      ENNReal.ofReal 2 * g₀.edist (e x) (e y) = g₀.edist x y := fun x y ↦ by
    have h1 := Φ.riemannianEDist_eq (WithMetric.toWithMetric g₀ x) (WithMetric.toWithMetric g₀ y)
    have h2 : h.edist (e x) (e y) = g₀.edist x y := by
      rw [h.edist_eq_riemannianEDist_withMetric, g₀.edist_eq_riemannianEDist_withMetric]
      exact h1
    rw [hh_eq, g₀.edist_rescale_const_sq (by norm_num : (0 : ℝ) < 2)] at h2
    exact h2
  set Dmax : ℝ≥0∞ := ⨆ x : UnitAddTorus (Fin 3), ⨆ y : UnitAddTorus (Fin 3), g₀.edist x y
  have hDmax_eq : ENNReal.ofReal 2 * Dmax = Dmax := by
    calc ENNReal.ofReal 2 * Dmax
        = ⨆ x : UnitAddTorus (Fin 3), ⨆ y : UnitAddTorus (Fin 3),
            ENNReal.ofReal 2 * g₀.edist x y := by
          dsimp only [Dmax]
          simp_rw [ENNReal.mul_iSup]
      _ = ⨆ x : UnitAddTorus (Fin 3), ⨆ y : UnitAddTorus (Fin 3),
            ENNReal.ofReal 2 * g₀.edist (e x) (e y) := by
          rw [← e.iSup_comp (g := fun x ↦ ⨆ y, ENNReal.ofReal 2 * g₀.edist x y)]
          refine iSup_congr fun x ↦ ?_
          exact (e.iSup_comp (g := fun y ↦ ENNReal.ofReal 2 * g₀.edist (e x) y)).symm
      _ = Dmax := by simp_rw [he_edist]; rfl
  obtain ⟨C, _, hC⟩ := g₀.exists_toReal_edist_le_of_compactSpace
  have hDmax_ne_top : Dmax ≠ ⊤ := by
    refine ne_of_lt ((iSup₂_le fun x y ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C)))
    have hlt := g₀.edist_lt_top_iff_mem_connectedComponent.mpr
      (by rw [PreconnectedSpace.connectedComponent_eq_univ x]; exact Set.mem_univ y)
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal (hC x y hlt)
  let x₁ : UnitAddTorus (Fin 3) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hc : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := congrFun h0 0
    rw [AddCircle.coe_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hk' : (k : ℝ) = 1 / 2 := by simpa using hk
    have h2 : (2 * k : ℤ) = 1 := by
      exact_mod_cast (show ((2 * k : ℤ) : ℝ) = 1 by push_cast; linarith)
    omega
  have hDmax_pos : 0 < Dmax :=
    (pos_iff_ne_zero.mpr (by rwa [ne_eq, g₀.edist_eq_zero_iff])).trans_le
      (le_iSup₂_of_le x₁ 0 le_rfl)
  have hreal : 2 * Dmax.toReal = Dmax.toReal := by
    have h := congrArg ENNReal.toReal hDmax_eq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  have hpos_real : 0 < Dmax.toReal := ENNReal.toReal_pos hDmax_pos.ne' hDmax_ne_top
  linarith

/-- **Counterexample to un-thresholded isometry rigidity at small `D > 0`**:
on the compact, connected, oriented smooth `3`-manifold `UnitAddTorus (Fin 3)` with
`g₀ = UnitAddTorus.flatMetric 3`, `h = 4 • g₀`, `p = 4 > 3`, and `D = 1 / 8 > 0`, the identity
map `Equiv.refl _` is an isometry between the modified `d_p` metric spaces
`(T³, d^{1/8}_{4, g₀, g₀})` and `(T³, d^{1/8}_{4, h, g₀})`, yet `(T³, g₀)` and `(T³, h)` are not
isometric Riemannian manifolds. -/
theorem counterexample_prop_isometry_rigidity_small_D :
    let g₀ := UnitAddTorus.flatMetric 3
    let h := g₀.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
    (∃ e : UnitAddTorus (Fin 3) ≃ UnitAddTorus (Fin 3),
      ∀ x y : UnitAddTorus (Fin 3),
        modifiedDpDist h g₀ 4 (1 / 8) (e x) (e y) = modifiedDpDist g₀ g₀ 4 (1 / 8) x y) ∧
    ¬ Nonempty (TauCeti.RiemannianIsometry
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (WithMetric g₀) (WithMetric h)) := by
  refine ⟨⟨Equiv.refl _, fun x y ↦ ?_⟩, not_nonempty_riemannianIsometry_flatTorus3_rescale4⟩
  simp only [Equiv.refl_apply, modifiedDpDist_flatTorus3_rescale4_eq_holder,
    modifiedDpDist_flatTorus3_eq_holder]

private lemma orientable_flatTorus3 :
    TauCeti.Orientable (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3)) := by
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let N := (UnitAddCircle × UnitAddCircle) × UnitAddCircle
  let IN := (𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)
  have _ : TauCeti.Orientable IN N := inferInstance
  obtain ⟨oN⟩ := (inferInstance : TauCeti.Orientable IN N).nonempty_orientation
  let Φ : UnitAddTorus (Fin 3) → N := fun x ↦ ((x 0, x 1), x 2)
  let Ψ : N → UnitAddTorus (Fin 3) := fun p ↦ ![p.1.1, p.1.2, p.2]
  have hΦ : ContMDiff I3 IN 1 Φ :=
    ((contMDiff_apply (i := (0 : Fin 3))).prodMk (contMDiff_apply (i := (1 : Fin 3)))).prodMk
      (contMDiff_apply (i := (2 : Fin 3)))
  have hΨ : ContMDiff IN I3 1 Ψ := by
    rw [contMDiff_pi_iff]
    intro i; fin_cases i
    · exact contMDiff_fst.comp contMDiff_fst
    · exact contMDiff_snd.comp contMDiff_fst
    · exact contMDiff_snd
  have hΦ_inv : ∀ x : UnitAddTorus (Fin 3), (mfderiv I3 IN Φ x).IsInvertible := fun x ↦ by
    have hcomp : (mfderiv IN I3 Ψ (Φ x)).comp (mfderiv I3 IN Φ x) =
        ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      have hid : Ψ ∘ Φ = id := funext fun z ↦ by ext i; fin_cases i <;> rfl
      have h1 := ((hΨ.mdifferentiable one_ne_zero (Φ x)).hasMFDerivAt.comp x
        (hΦ.mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
      change mfderiv I3 I3 (Ψ ∘ Φ) x = _ at h1
      rw [hid, mfderiv_id] at h1
      exact h1.symm
    have hcomp' : (mfderiv I3 IN Φ x).comp (mfderiv IN I3 Ψ (Φ x)) =
        ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ) := by
      have hid : Φ ∘ Ψ = id := funext fun p ↦ by rcases p with ⟨⟨a, b⟩, c⟩; rfl
      have h1 := ((hΦ.mdifferentiable one_ne_zero (Ψ (Φ x))).hasMFDerivAt.comp (Φ x)
        (hΨ.mdifferentiable one_ne_zero (Φ x)).hasMFDerivAt).mfderiv
      change mfderiv IN IN (Φ ∘ Ψ) (Φ x) = _ at h1
      rw [hid, mfderiv_id] at h1
      have hΨΦ : Ψ (Φ x) = x := by ext i; fin_cases i <;> rfl
      rw [hΨΦ] at h1
      exact h1.symm
    let e : TangentSpace I3 x ≃L[ℝ] TangentSpace IN (Φ x) :=
      { toLinearMap := (mfderiv I3 IN Φ x).toLinearMap
        invFun := mfderiv IN I3 Ψ (Φ x)
        left_inv := fun v ↦ DFunLike.congr_fun hcomp v
        right_inv := fun w ↦ DFunLike.congr_fun hcomp' w
        continuous_toFun := (mfderiv I3 IN Φ x).continuous
        continuous_invFun := (mfderiv IN I3 Ψ (Φ x)).continuous }
    exact ⟨e, rfl⟩
  exact ⟨⟨(oN.pullback hΦ hΦ_inv (by simp)).reindex (finCongr (by simp))⟩⟩

/-- **Literal refutation of un-thresholded isometry rigidity**:
the un-thresholded claim that for every compact, connected, boundaryless, oriented Riemannian
manifold `(M, g₀)` (`p > dim M`, `D > 0`), any metric-space isometry between `(M, d^D_{p, g, g₀})`
and `(M, d^D_{p, h, g₀})` implies `(M, g)` and `(M, h)` are isometric Riemannian manifolds is
false. -/
theorem not_prop_isometry_rigidity_forall_pos :
    ¬ (∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [CompactSpace M] [T3Space M] [ConnectedSpace M]
        [ChartedSpace H M] [IsManifold I ∞ M] [TauCeti.Orientable I M]
        (g h g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
        {p D : ℝ}, (Module.finrank ℝ E : ℝ) < p → 0 < D →
        (∃ e : M ≃ M, ∀ x y : M,
          modifiedDpDist h g₀ p D (e x) (e y) = modifiedDpDist g g₀ p D x y) →
        Nonempty (TauCeti.RiemannianIsometry I I (WithMetric g) (WithMetric h))) := by
  intro hall
  have _ : TauCeti.Orientable (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (UnitAddTorus (Fin 3)) := orientable_flatTorus3
  obtain ⟨he, hnot⟩ := counterexample_prop_isometry_rigidity_small_D
  exact hnot (hall (UnitAddTorus.flatMetric 3)
    ((UnitAddTorus.flatMetric 3).rescale (fun _ ↦ (4 : ℝ)) contMDiff_const
      (fun _ ↦ by norm_num))
    (UnitAddTorus.flatMetric 3) (by rw [finrank_fin3]; norm_num) (by norm_num) he)

end

end Papers.arxiv_2311_13450
