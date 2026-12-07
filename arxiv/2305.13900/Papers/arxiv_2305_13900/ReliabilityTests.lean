module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v2), https://arxiv.org/abs/2305.13900v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Geometry.Manifold.Morse.Torus
public import Papers.arxiv_2305_13900.EccentricOrdinary

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic

/-!
# Numerical Reliability Checks and Analytic MOID Bounds

Formalizes Section 6 (, `kepdist_new.tex:1370-1637`) of Gronchi, Baù, and
Grassi (`arXiv:2305.13900v2`):

1. **Keplerian distance on the compact anomaly 2-torus**: `AnomalyTorus` modelled on `torusModel`,
   `torusEccPos`, `torusEccDist`, smooth `torusEccDistSq`, and equivalence between
   `TauCeti.criticalPoints` and `IsEccCriticalPoint`.
2. **Weierstrass check (W) and MOID**: `keplerDmin`, `keplerDmax`, `keplerDminSq`, `keplerDmaxSq`,
   and existence of global minimum and maximum critical points on `AnomalyTorus` and `ℝ × ℝ`.
3. **Morse check (M)**: `N = m + s + M`, `s = m + M`, `N = 2 * (M + m)`, `1 ≤ m`, `1 ≤ M`, `4 ≤ N`.
4. **Uniform sampling grid bound**: `uniformSampleGridMin` and `keplerDmin_le_uniformSampleGridMin`.
5. **Gronchi–Valsecchi circular-parabolic bound and counterexample**: `gvSetC`, `gvSetD`,
   `gvParabolicDistSq`, 3D `trueDistSq` realization, derivative formula, `gvCubicCorrected` vs.
   `gvCubicPaperTypo`, `gvRootXi`, `gvDelta`, `gvOptimalBound`, and the `(1/2, 5, arcsin(4/5))`
   counterexample.
6. **Gronchi–Niederman nodal distances and 3D MOID bound**: `nodalRadiusPlus`, `nodalRadiusMinus`,
   `dnodPlus`, `dnodMinus`, `deltaNod`, `gnMaxDeltaNodBound`, eccentric-to-true anomaly surjection,
   existence of mutual node angles in 3D, and `keplerDmin_le_deltaNod`.

## Main declarations

* `Papers.arxiv_2305_13900.AnomalyTorus`, `Papers.arxiv_2305_13900.torusEccPos`,
  `Papers.arxiv_2305_13900.torusEccDist`, `Papers.arxiv_2305_13900.torusEccDistSq`
* `Papers.arxiv_2305_13900.keplerDmin`, `Papers.arxiv_2305_13900.keplerDmax`,
  `Papers.arxiv_2305_13900.weierstrass_check_eccCriticalPoint`
* `Papers.arxiv_2305_13900.morse_check_anomalyTorus`,
  `Papers.arxiv_2305_13900.morse_check_torusEccDistSq`
* `Papers.arxiv_2305_13900.uniformSampleGridMin`,
  `Papers.arxiv_2305_13900.keplerDmin_le_uniformSampleGridMin`
* `Papers.arxiv_2305_13900.gvParabolicDistSq`, `Papers.arxiv_2305_13900.gvCubicCorrected`,
  `Papers.arxiv_2305_13900.gvCubicPaperTypo`, `Papers.arxiv_2305_13900.gvRootXi`,
  `Papers.arxiv_2305_13900.gvDelta`, `Papers.arxiv_2305_13900.gvOptimalBound`
* `Papers.arxiv_2305_13900.nodalRadiusPlus`, `Papers.arxiv_2305_13900.nodalRadiusMinus`,
  `Papers.arxiv_2305_13900.deltaNod`, `Papers.arxiv_2305_13900.gnMaxDeltaNodBound`,
  `Papers.arxiv_2305_13900.keplerDmin_le_deltaNod`

## Source correspondence

* `kepdist_new.tex`, Section 6 (,
  `kepdist_new.tex:1370-1637`), Equations `\eqref{CDsets}`, `\eqref{bounds_q_om}`,
  `\eqref{deltaomega}`, `\eqref{deltanod}`, and `\eqref{maxdeltanodbound}`.

## Formalization Notes

* In `arXiv:2305.13900v2`, `kepdist_new.tex:1499` (Section 6.1), the cubic display for the critical
  coordinate `ξ` of `\eqref{deltaomega}` reads `x^3 + 4q(q + cos ω)x - 8 r₂ q^2 sin ω = 0`,
  omitting `r₂` before `cos ω` (the two cubics coincide when `r₂ = 1`). Differentiating
  `gvParabolicDistSq` yields `(x^3 + 4q(q + r₂ cos ω)x - 8 r₂ q^2 sin ω) / (4q^2)`
  (`hasDerivAt_gvParabolicDistSq`); `(q, r₂, ω) = (1/2, 5, arcsin(4/5))` provides an explicit
  counterexample (`gvRootXi_counterexample`, `gvCubicPaperTypo_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real Polynomial Set Filter Topology
open scoped ContDiff Manifold

/-! ### Smooth Keplerian Distance on the Compact Anomaly 2-Torus -/

/-- Positivity fact `0 < 2 * π` equipping `AddCircle (2 * π)` with its smooth compact manifold
structure. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Compact 2-torus `T² = (ℝ / 2πℤ)²` of eccentric-anomaly pairs `(u₁, u₂)`. -/
abbrev AnomalyTorus : Type := ∀ _ : Fin 2, AddCircle (2 * Real.pi)

/-- Boundaryless model with corners on `Fin 2 → ℝ` for the smooth manifold `AnomalyTorus`. -/
abbrev torusModel : ModelWithCorners ℝ (Fin 2 → ℝ) (ModelPi fun _ : Fin 2 ↦ ℝ) :=
  ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)

private lemma toCircle_coe_re (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ).re = Real.cos t := by
  rw [AddCircle.re_toCircle_coe, div_self Real.two_pi_pos.ne', one_mul]

private lemma toCircle_coe_im (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ).im = Real.sin t := by
  rw [AddCircle.im_toCircle_coe, div_self Real.two_pi_pos.ne', one_mul]

/-- Three-dimensional position vector `X(u)` on a Keplerian orbit lifted to `AddCircle (2 * π)`. -/
def torusEccPos (o : KeplerOrbit) (u : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 3) :=
  (o.a * ((AddCircle.toCircle u : ℂ).re - o.e)) • mathcalP o +
    (o.a * Real.sqrt (1 - o.e ^ 2) * (AddCircle.toCircle u : ℂ).im) • mathcalQ o

theorem torusEccPos_def (o : KeplerOrbit) (u : AddCircle (2 * Real.pi)) :
    torusEccPos o u = (o.a * ((AddCircle.toCircle u : ℂ).re - o.e)) • mathcalP o +
      (o.a * Real.sqrt (1 - o.e ^ 2) * (AddCircle.toCircle u : ℂ).im) • mathcalQ o := by rfl

@[simp]
theorem torusEccPos_coe (o : KeplerOrbit) (u : ℝ) :
    torusEccPos o (u : AddCircle (2 * Real.pi)) = eccPos o u := by
  rw [torusEccPos_def, eccPos_def, eccX_def, eccY_def, toCircle_coe_re, toCircle_coe_im]

/-- Keplerian Euclidean distance `d(x₀, x₁)` on the compact 2-torus `AnomalyTorus`. -/
def torusEccDist (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) : ℝ :=
  ‖torusEccPos o₁ (x 0) - torusEccPos o₂ (x 1)‖

theorem torusEccDist_def (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) :
    torusEccDist o₁ o₂ x = ‖torusEccPos o₁ (x 0) - torusEccPos o₂ (x 1)‖ := by rfl

/-- Squared Keplerian Euclidean distance `d²(x₀, x₁)` on the compact 2-torus `AnomalyTorus`. -/
def torusEccDistSq (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) : ℝ :=
  ‖torusEccPos o₁ (x 0) - torusEccPos o₂ (x 1)‖ ^ 2

theorem torusEccDistSq_def (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) :
    torusEccDistSq o₁ o₂ x = ‖torusEccPos o₁ (x 0) - torusEccPos o₂ (x 1)‖ ^ 2 := by rfl

theorem torusEccDist_nonneg (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) :
    0 ≤ torusEccDist o₁ o₂ x := by
  rw [torusEccDist_def]; exact norm_nonneg _

theorem torusEccDistSq_eq_sq_torusEccDist (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) :
    torusEccDistSq o₁ o₂ x = torusEccDist o₁ o₂ x ^ 2 := by
  rw [torusEccDistSq_def, torusEccDist_def]

@[simp]
theorem torusEccDist_coe (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    torusEccDist o₁ o₂ ![(u₁ : AddCircle (2 * Real.pi)), (u₂ : AddCircle (2 * Real.pi))] =
      eccDist o₁ o₂ u₁ u₂ := by
  simp [torusEccDist_def, eccDist_def]

@[simp]
theorem torusEccDistSq_coe (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    torusEccDistSq o₁ o₂ ![(u₁ : AddCircle (2 * Real.pi)), (u₂ : AddCircle (2 * Real.pi))] =
      eccDistSq o₁ o₂ u₁ u₂ := by
  simp [torusEccDistSq_def, eccDistSq_def]

/-- Continuity of `torusEccPos` on `AddCircle (2 * π)`. -/
theorem continuous_torusEccPos (o : KeplerOrbit) : Continuous (torusEccPos o) :=
  Continuous.congr (by fun_prop) fun u ↦ (torusEccPos_def o u).symm

/-- Continuity of the Keplerian distance `torusEccDist` on `AnomalyTorus`. -/
theorem continuous_torusEccDist (o₁ o₂ : KeplerOrbit) : Continuous (torusEccDist o₁ o₂) := by
  refine Continuous.congr ?_ fun x ↦ (torusEccDist_def o₁ o₂ x).symm
  exact (((continuous_torusEccPos o₁).comp (continuous_apply 0)).sub
    ((continuous_torusEccPos o₂).comp (continuous_apply 1))).norm

/-- Continuity of the squared Keplerian distance `torusEccDistSq` on `AnomalyTorus`. -/
theorem continuous_torusEccDistSq (o₁ o₂ : KeplerOrbit) : Continuous (torusEccDistSq o₁ o₂) :=
  Continuous.congr ((continuous_torusEccDist o₁ o₂).pow 2) fun x ↦
    (torusEccDistSq_eq_sq_torusEccDist o₁ o₂ x).symm

private lemma contDiff_eccDistSq_pi (o₁ o₂ : KeplerOrbit) :
    ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ eccDistSq o₁ o₂ (y 0) (y 1)) := by
  have hx (o : KeplerOrbit) (i : Fin 2) :
      ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ eccX o (y i)) := by
    have hfn : (fun y : Fin 2 → ℝ ↦ eccX o (y i)) =
        fun y ↦ o.a * (Real.cos (y i) - o.e) := funext fun y ↦ eccX_def o (y i)
    rw [hfn]; fun_prop
  have hy (o : KeplerOrbit) (i : Fin 2) :
      ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ eccY o (y i)) := by
    have hfn : (fun y : Fin 2 → ℝ ↦ eccY o (y i)) =
        fun y ↦ o.a * Real.sqrt (1 - o.e ^ 2) * Real.sin (y i) :=
      funext fun y ↦ eccY_def o (y i)
    rw [hfn]; fun_prop
  have h1 := hx o₁ 0; have h2 := hy o₁ 0; have h3 := hx o₂ 1; have h4 := hy o₂ 1
  have hexp : (fun y : Fin 2 → ℝ ↦ eccDistSq o₁ o₂ (y 0) (y 1)) = fun y ↦
      eccX o₁ (y 0) ^ 2 + eccY o₁ (y 0) ^ 2 + eccX o₂ (y 1) ^ 2 + eccY o₂ (y 1) ^ 2 -
        2 * (coeffK o₁ o₂ * eccX o₁ (y 0) * eccX o₂ (y 1) +
             coeffM o₁ o₂ * eccX o₁ (y 0) * eccY o₂ (y 1) +
             coeffL o₁ o₂ * eccY o₁ (y 0) * eccX o₂ (y 1) +
             coeffN o₁ o₂ * eccY o₁ (y 0) * eccY o₂ (y 1)) :=
    funext fun y ↦ eccDistSq_expand o₁ o₂ (y 0) (y 1)
  rw [hexp]; fun_prop

/-- Local coordinate expression of `torusEccDistSq` in the preferred extended chart at `x`. -/
theorem torusEccDistSq_comp_extChartAt_symm_eventuallyEq (o₁ o₂ : KeplerOrbit)
    (x : AnomalyTorus) :
    torusEccDistSq o₁ o₂ ∘ (extChartAt torusModel x).symm
      =ᶠ[𝓝 (extChartAt torusModel x x)]
      fun y : Fin 2 → ℝ ↦ eccDistSq o₁ o₂ (y 0) (y 1) := by
  filter_upwards [extChartAt_target_mem_nhds (I := torusModel) x] with y hy
  rw [TauCeti.extChartAt_pi] at hy ⊢
  have hsymm : (PartialEquiv.pi fun i : Fin 2 ↦ extChartAt 𝓘(ℝ) (x i)).symm y =
      fun i ↦ (y i : AddCircle (2 * Real.pi)) := by
    rw [PartialEquiv.pi_symm_apply]
    exact funext fun i ↦ AddCircle.extChartAt_symm_apply (x i) (hy i (mem_univ i))
  rw [Function.comp_apply, hsymm, torusEccDistSq_def, torusEccPos_coe, torusEccPos_coe,
    eccDistSq_def]

/-- Smoothness (`C^∞`) of the squared Keplerian distance `torusEccDistSq` on `AnomalyTorus`. -/
theorem contMDiff_torusEccDistSq (o₁ o₂ : KeplerOrbit) :
    ContMDiff torusModel 𝓘(ℝ) ∞ (torusEccDistSq o₁ o₂) := fun x ↦
  TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.2 <|
    (contDiff_eccDistSq_pi o₁ o₂).contDiffAt.congr_of_eventuallyEq
      (torusEccDistSq_comp_extChartAt_symm_eventuallyEq o₁ o₂ x)

private lemma fderiv_eccDistSq_pi_eq_zero_iff (o₁ o₂ : KeplerOrbit) (y : Fin 2 → ℝ) :
    fderiv ℝ (fun z : Fin 2 → ℝ ↦ eccDistSq o₁ o₂ (z 0) (z 1)) y = 0 ↔
      IsEccCriticalPoint o₁ o₂ (y 0) (y 1) := by
  set F : (Fin 2 → ℝ) → ℝ := fun z ↦ eccDistSq o₁ o₂ (z 0) (z 1)
  have hF : DifferentiableAt ℝ F y :=
    (contDiff_eccDistSq_pi o₁ o₂).contDiffAt.differentiableAt (by simp)
  have hγ₀ : HasDerivAt (fun t : ℝ ↦ (![t, y 1] : Fin 2 → ℝ)) ![1, 0] (y 0) :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i; exacts [hasDerivAt_id _, hasDerivAt_const _ _]
  have hγ₁ : HasDerivAt (fun t : ℝ ↦ (![y 0, t] : Fin 2 → ℝ)) ![0, 1] (y 1) :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i; exacts [hasDerivAt_const _ _, hasDerivAt_id _]
  have hy₀ : (![y 0, y 1] : Fin 2 → ℝ) = y := by ext i; fin_cases i <;> rfl
  have hFy : HasFDerivAt F (fderiv ℝ F y) ![y 0, y 1] := hy₀.symm ▸ hF.hasFDerivAt
  have hd₀ : deriv (fun t ↦ eccDistSq o₁ o₂ t (y 1)) (y 0) = (fderiv ℝ F y) ![1, 0] := by
    simpa [F, Function.comp_def] using (hFy.comp_hasDerivAt (y 0) hγ₀).deriv
  have hd₁ : deriv (fun t ↦ eccDistSq o₁ o₂ (y 0) t) (y 1) = (fderiv ℝ F y) ![0, 1] := by
    simpa [F, Function.comp_def] using (hFy.comp_hasDerivAt (y 1) hγ₁).deriv
  rw [isEccCriticalPoint_iff, hd₀, hd₁]
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, h0, h1]; simp

private lemma eccPos_shift_of_coe_eq (o : KeplerOrbit) {u v : ℝ}
    (h : (u : AddCircle (2 * Real.pi)) = (v : AddCircle (2 * Real.pi))) (s : ℝ) :
    eccPos o (s + (v - u)) = eccPos o s := by
  have hcoe : ((s + (v - u) : ℝ) : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, h, sub_self, add_zero]
  rw [← torusEccPos_coe, hcoe, torusEccPos_coe]

private lemma isEccCriticalPoint_of_coe_eq {o₁ o₂ : KeplerOrbit} {u₁ u₂ v₁ v₂ : ℝ}
    (h₁ : (u₁ : AddCircle (2 * Real.pi)) = (v₁ : AddCircle (2 * Real.pi)))
    (h₂ : (u₂ : AddCircle (2 * Real.pi)) = (v₂ : AddCircle (2 * Real.pi))) :
    IsEccCriticalPoint o₁ o₂ u₁ u₂ ↔ IsEccCriticalPoint o₁ o₂ v₁ v₂ := by
  have hv₁ : eccPos o₁ v₁ = eccPos o₁ u₁ := by simpa using eccPos_shift_of_coe_eq o₁ h₁ u₁
  have hv₂ : eccPos o₂ v₂ = eccPos o₂ u₂ := by simpa using eccPos_shift_of_coe_eq o₂ h₂ u₂
  have hfun₁ : (fun s ↦ eccDistSq o₁ o₂ (s + (v₁ - u₁)) v₂) = fun s ↦ eccDistSq o₁ o₂ s u₂ := by
    funext s; rw [eccDistSq_def, eccDistSq_def, eccPos_shift_of_coe_eq o₁ h₁ s, hv₂]
  have hfun₂ : (fun s ↦ eccDistSq o₁ o₂ v₁ (s + (v₂ - u₂))) = fun s ↦ eccDistSq o₁ o₂ u₁ s := by
    funext s; rw [eccDistSq_def, eccDistSq_def, eccPos_shift_of_coe_eq o₂ h₂ s, hv₁]
  have hder₁ : deriv (fun s ↦ eccDistSq o₁ o₂ s u₂) u₁ =
      deriv (fun s ↦ eccDistSq o₁ o₂ s v₂) v₁ := by
    rw [← hfun₁, deriv_comp_add_const (fun x ↦ eccDistSq o₁ o₂ x v₂), add_sub_cancel]
  have hder₂ : deriv (fun s ↦ eccDistSq o₁ o₂ u₁ s) u₂ =
      deriv (fun s ↦ eccDistSq o₁ o₂ v₁ s) v₂ := by
    rw [← hfun₂, deriv_comp_add_const (fun x ↦ eccDistSq o₁ o₂ v₁ x), add_sub_cancel]
  rw [isEccCriticalPoint_iff, isEccCriticalPoint_iff, hder₁, hder₂]

/-- A lifted pair `![↑u₁, ↑u₂]` on `AnomalyTorus` is a manifold critical point of `torusEccDistSq`
if and only if `(u₁, u₂)` satisfies `IsEccCriticalPoint o₁ o₂ u₁ u₂`. -/
theorem mem_criticalPoints_torusEccDistSq_coe_iff (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    ![(u₁ : AddCircle (2 * Real.pi)), (u₂ : AddCircle (2 * Real.pi))] ∈
        TauCeti.criticalPoints torusModel (torusEccDistSq o₁ o₂) ↔
      IsEccCriticalPoint o₁ o₂ u₁ u₂ := by
  set x : AnomalyTorus := ![(u₁ : AddCircle (2 * Real.pi)), (u₂ : AddCircle (2 * Real.pi))]
  rw [TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    (torusEccDistSq_comp_extChartAt_symm_eventuallyEq o₁ o₂ x).fderiv_eq,
    fderiv_eccDistSq_pi_eq_zero_iff]
  have hc₀ : ((extChartAt torusModel x x 0 : ℝ) : AddCircle (2 * Real.pi)) =
      (u₁ : AddCircle (2 * Real.pi)) := by
    simpa [x, TauCeti.extChartAt_pi_apply] using AddCircle.coe_extChartAt_self (x 0)
  have hc₁ : ((extChartAt torusModel x x 1 : ℝ) : AddCircle (2 * Real.pi)) =
      (u₂ : AddCircle (2 * Real.pi)) := by
    simpa [x, TauCeti.extChartAt_pi_apply] using AddCircle.coe_extChartAt_self (x 1)
  exact isEccCriticalPoint_of_coe_eq hc₀ hc₁

/-! ### Check 1: Weierstrass Check (W) and MOID (`keplerDmin`, `keplerDmax`) -/

/-- Minimum orbital intersection distance (MOID) `d_min` between two elliptic orbits on
`AnomalyTorus`. -/
def keplerDmin (o₁ o₂ : KeplerOrbit) : ℝ := ⨅ x : AnomalyTorus, torusEccDist o₁ o₂ x

theorem keplerDmin_def (o₁ o₂ : KeplerOrbit) :
    keplerDmin o₁ o₂ = ⨅ x : AnomalyTorus, torusEccDist o₁ o₂ x := by rfl

/-- Maximum Keplerian distance `d_max` between two elliptic orbits on `AnomalyTorus`. -/
def keplerDmax (o₁ o₂ : KeplerOrbit) : ℝ := ⨆ x : AnomalyTorus, torusEccDist o₁ o₂ x

theorem keplerDmax_def (o₁ o₂ : KeplerOrbit) :
    keplerDmax o₁ o₂ = ⨆ x : AnomalyTorus, torusEccDist o₁ o₂ x := by rfl

/-- Global minimum squared Keplerian distance `d_min²` on `AnomalyTorus`. -/
def keplerDminSq (o₁ o₂ : KeplerOrbit) : ℝ := ⨅ x : AnomalyTorus, torusEccDistSq o₁ o₂ x

theorem keplerDminSq_def (o₁ o₂ : KeplerOrbit) :
    keplerDminSq o₁ o₂ = ⨅ x : AnomalyTorus, torusEccDistSq o₁ o₂ x := by rfl

/-- Global maximum squared Keplerian distance `d_max²` on `AnomalyTorus`. -/
def keplerDmaxSq (o₁ o₂ : KeplerOrbit) : ℝ := ⨆ x : AnomalyTorus, torusEccDistSq o₁ o₂ x

theorem keplerDmaxSq_def (o₁ o₂ : KeplerOrbit) :
    keplerDmaxSq o₁ o₂ = ⨆ x : AnomalyTorus, torusEccDistSq o₁ o₂ x := by rfl

/-- Nonnegativity `0 ≤ keplerDmin o₁ o₂` of the MOID. -/
theorem keplerDmin_nonneg (o₁ o₂ : KeplerOrbit) : 0 ≤ keplerDmin o₁ o₂ := by
  rw [keplerDmin_def]; exact le_ciInf fun x ↦ torusEccDist_nonneg o₁ o₂ x

/-- Lower-bound property `keplerDmin o₁ o₂ ≤ torusEccDist o₁ o₂ x` on `AnomalyTorus`. -/
theorem keplerDmin_le_torusEccDist (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) :
    keplerDmin o₁ o₂ ≤ torusEccDist o₁ o₂ x :=
  ciInf_le (isCompact_range (continuous_torusEccDist o₁ o₂)).bddBelow x

/-- Lower-bound property `keplerDmin o₁ o₂ ≤ eccDist o₁ o₂ u₁ u₂` for all real anomalies. -/
theorem keplerDmin_le_eccDist (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    keplerDmin o₁ o₂ ≤ eccDist o₁ o₂ u₁ u₂ := by
  rw [← torusEccDist_coe]; exact keplerDmin_le_torusEccDist o₁ o₂ _

/-- Upper-bound property `torusEccDist o₁ o₂ x ≤ keplerDmax o₁ o₂` on `AnomalyTorus`. -/
theorem torusEccDist_le_keplerDmax (o₁ o₂ : KeplerOrbit) (x : AnomalyTorus) :
    torusEccDist o₁ o₂ x ≤ keplerDmax o₁ o₂ :=
  le_ciSup (isCompact_range (continuous_torusEccDist o₁ o₂)).bddAbove x

/-- Upper-bound property `eccDist o₁ o₂ u₁ u₂ ≤ keplerDmax o₁ o₂` for all real anomalies. -/
theorem eccDist_le_keplerDmax (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccDist o₁ o₂ u₁ u₂ ≤ keplerDmax o₁ o₂ := by
  rw [← torusEccDist_coe]; exact torusEccDist_le_keplerDmax o₁ o₂ _

/-- Weierstrass theorem on `AnomalyTorus`: `torusEccDistSq` attains its global minimum and maximum
at critical points on `AnomalyTorus`, realizing `keplerDmin` and `keplerDmax`. -/
theorem exists_isMinOn_isMaxOn_torusEccDistSq (o₁ o₂ : KeplerOrbit) :
    ∃ xMin xMax : AnomalyTorus,
      IsMinOn (torusEccDistSq o₁ o₂) univ xMin ∧
      IsMaxOn (torusEccDistSq o₁ o₂) univ xMax ∧
      torusEccDist o₁ o₂ xMin = keplerDmin o₁ o₂ ∧
      torusEccDist o₁ o₂ xMax = keplerDmax o₁ o₂ ∧
      xMin ∈ TauCeti.criticalPoints torusModel (torusEccDistSq o₁ o₂) ∧
      xMax ∈ TauCeti.criticalPoints torusModel (torusEccDistSq o₁ o₂) := by
  obtain ⟨xMin, -, hMin⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty (continuous_torusEccDist o₁ o₂).continuousOn
  obtain ⟨xMax, -, hMax⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (continuous_torusEccDist o₁ o₂).continuousOn
  have hMinSq : IsMinOn (torusEccDistSq o₁ o₂) univ xMin := fun x hx ↦ by
    change torusEccDistSq o₁ o₂ xMin ≤ torusEccDistSq o₁ o₂ x
    rw [torusEccDistSq_eq_sq_torusEccDist, torusEccDistSq_eq_sq_torusEccDist]
    exact pow_le_pow_left₀ (torusEccDist_nonneg o₁ o₂ xMin) (hMin hx) 2
  have hMaxSq : IsMaxOn (torusEccDistSq o₁ o₂) univ xMax := fun x hx ↦ by
    change torusEccDistSq o₁ o₂ x ≤ torusEccDistSq o₁ o₂ xMax
    rw [torusEccDistSq_eq_sq_torusEccDist, torusEccDistSq_eq_sq_torusEccDist]
    exact pow_le_pow_left₀ (torusEccDist_nonneg o₁ o₂ x) (hMax hx) 2
  have hDmin : torusEccDist o₁ o₂ xMin = keplerDmin o₁ o₂ :=
    le_antisymm (le_ciInf fun x ↦ hMin (mem_univ x)) (keplerDmin_le_torusEccDist o₁ o₂ xMin)
  have hDmax : torusEccDist o₁ o₂ xMax = keplerDmax o₁ o₂ :=
    le_antisymm (torusEccDist_le_keplerDmax o₁ o₂ xMax) (ciSup_le fun x ↦ hMax (mem_univ x))
  exact ⟨xMin, xMax, hMinSq, hMaxSq, hDmin, hDmax,
    (hMinSq.isLocalMin univ_mem).mem_criticalPoints,
    (hMaxSq.isLocalMax univ_mem).mem_criticalPoints⟩

/-- Compatibility `keplerDminSq o₁ o₂ = keplerDmin o₁ o₂ ^ 2`. -/
theorem keplerDminSq_eq_sq_keplerDmin (o₁ o₂ : KeplerOrbit) :
    keplerDminSq o₁ o₂ = keplerDmin o₁ o₂ ^ 2 := by
  obtain ⟨xMin, -, hMinSq, -, hDmin, -, -, -⟩ := exists_isMinOn_isMaxOn_torusEccDistSq o₁ o₂
  rw [← hDmin, ← torusEccDistSq_eq_sq_torusEccDist, keplerDminSq_def]
  exact le_antisymm
    (ciInf_le (isCompact_range (continuous_torusEccDistSq o₁ o₂)).bddBelow xMin)
    (le_ciInf fun x ↦ hMinSq (mem_univ x))

/-- Compatibility `keplerDmaxSq o₁ o₂ = keplerDmax o₁ o₂ ^ 2`. -/
theorem keplerDmaxSq_eq_sq_keplerDmax (o₁ o₂ : KeplerOrbit) :
    keplerDmaxSq o₁ o₂ = keplerDmax o₁ o₂ ^ 2 := by
  obtain ⟨-, xMax, -, hMaxSq, -, hDmax, -, -⟩ := exists_isMinOn_isMaxOn_torusEccDistSq o₁ o₂
  rw [← hDmax, ← torusEccDistSq_eq_sq_torusEccDist, keplerDmaxSq_def]
  exact le_antisymm
    (ciSup_le fun x ↦ hMaxSq (mem_univ x))
    (le_ciSup (isCompact_range (continuous_torusEccDistSq o₁ o₂)).bddAbove xMax)

/-- Weierstrass check (W) in real eccentric anomalies: there exist critical points `(u₁Min, u₂Min)`
and `(u₁Max, u₂Max)` of `eccDistSq` attaining `keplerDmin` and `keplerDmax`. -/
theorem weierstrass_check_eccCriticalPoint (o₁ o₂ : KeplerOrbit) :
    ∃ pMin pMax : ℝ × ℝ,
      IsEccCriticalPoint o₁ o₂ pMin.1 pMin.2 ∧
      IsEccCriticalPoint o₁ o₂ pMax.1 pMax.2 ∧
      eccDist o₁ o₂ pMin.1 pMin.2 = keplerDmin o₁ o₂ ∧
      eccDist o₁ o₂ pMax.1 pMax.2 = keplerDmax o₁ o₂ := by
  obtain ⟨xMin, xMax, -, -, hDmin, hDmax, hcMin, hcMax⟩ :=
    exists_isMinOn_isMaxOn_torusEccDistSq o₁ o₂
  obtain ⟨u₁, hu₁⟩ := QuotientAddGroup.mk_surjective (xMin 0)
  obtain ⟨u₂, hu₂⟩ := QuotientAddGroup.mk_surjective (xMin 1)
  obtain ⟨v₁, hv₁⟩ := QuotientAddGroup.mk_surjective (xMax 0)
  obtain ⟨v₂, hv₂⟩ := QuotientAddGroup.mk_surjective (xMax 1)
  have hxMin : ![(u₁ : AddCircle (2 * Real.pi)), (u₂ : AddCircle (2 * Real.pi))] = xMin := by
    ext i; fin_cases i <;> simp [hu₁, hu₂]
  have hxMax : ![(v₁ : AddCircle (2 * Real.pi)), (v₂ : AddCircle (2 * Real.pi))] = xMax := by
    ext i; fin_cases i <;> simp [hv₁, hv₂]
  rw [← hxMin, mem_criticalPoints_torusEccDistSq_coe_iff] at hcMin
  rw [← hxMax, mem_criticalPoints_torusEccDistSq_coe_iff] at hcMax
  rw [← hxMin, torusEccDist_coe] at hDmin
  rw [← hxMax, torusEccDist_coe] at hDmax
  exact ⟨(u₁, u₂), (v₁, v₂), hcMin, hcMax, hDmin, hDmax⟩

/-! ### Check 2: Morse Check (M) `N = 2(M + m)` on `AnomalyTorus` -/

/-- Total critical-point decomposition `N = m + s + M` for any Morse function on `AnomalyTorus`. -/
theorem totalCriticalCount_eq_sum_indices_torus {f : AnomalyTorus → ℝ}
    (hf : TauCeti.IsMorse torusModel f) :
    (TauCeti.totalCriticalCount torusModel f).toNat =
      (TauCeti.criticalCount torusModel f 0).toNat +
        (TauCeti.criticalCount torusModel f 1).toNat +
        (TauCeti.criticalCount torusModel f 2).toNat := by
  have hsum := TauCeti.sum_criticalCount_eq_totalCriticalCount (I := torusModel) (f := f)
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hdim] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have hc0 := hf.criticalCount_ne_top 0
  have hc1 := hf.criticalCount_ne_top 1
  have hc2 := hf.criticalCount_ne_top 2
  have hc01 : TauCeti.criticalCount torusModel f 0 + TauCeti.criticalCount torusModel f 1 ≠ ⊤ :=
    WithTop.add_ne_top.2 ⟨hc0, hc1⟩
  rw [← hsum, ENat.toNat_add hc01 hc2, ENat.toNat_add hc0 hc1]

/-- Saddle-point count identity `s = m + M` for any Morse function on `AnomalyTorus`, proved by
comparing the Euler alternating sum with `TauCeti.torusCos`. -/
theorem criticalCount_one_eq_add_torus {f : AnomalyTorus → ℝ}
    (hf : TauCeti.IsMorse torusModel f) :
    (TauCeti.criticalCount torusModel f 1).toNat =
      (TauCeti.criticalCount torusModel f 0).toNat +
        (TauCeti.criticalCount torusModel f 2).toNat := by
  let p : Fin 2 → ℝ := fun _ ↦ 2 * Real.pi
  have heq := hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq (TauCeti.isMorse_torusCos p)
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hdim] at heq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    TauCeti.criticalCount_torusCos, Fintype.card_fin] at heq
  norm_num at heq; omega

/-- Morse check (M) for any Morse function on `AnomalyTorus`: `N = 2 * (M + m)`, `1 ≤ m`, `1 ≤ M`,
and `4 ≤ N`. -/
theorem morse_check_anomalyTorus {f : AnomalyTorus → ℝ}
    (hf : TauCeti.IsMorse torusModel f) :
    (TauCeti.totalCriticalCount torusModel f).toNat =
      2 * ((TauCeti.criticalCount torusModel f 2).toNat +
        (TauCeti.criticalCount torusModel f 0).toNat) ∧
      1 ≤ (TauCeti.criticalCount torusModel f 0).toNat ∧
      1 ≤ (TauCeti.criticalCount torusModel f 2).toNat ∧
      4 ≤ (TauCeti.totalCriticalCount torusModel f).toNat := by
  have htot := totalCriticalCount_eq_sum_indices_torus hf
  have hsad := criticalCount_one_eq_add_torus hf
  have hm0_ne : TauCeti.criticalCount torusModel f 0 ≠ 0 :=
    TauCeti.criticalCount_zero_ne_zero (hf.contMDiff.of_le (by norm_cast))
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hM2_ne : TauCeti.criticalCount torusModel f 2 ≠ 0 := by
    simpa [hdim] using hf.criticalCount_finrank_ne_zero
  have hm_pos := ENat.toNat_pos hm0_ne (hf.criticalCount_ne_top 0)
  have hM_pos := ENat.toNat_pos hM2_ne (hf.criticalCount_ne_top 2)
  omega

/-- Morse check (M) specialized to `torusEccDistSq o₁ o₂`: whenever `d²` is a Morse function on
`AnomalyTorus`, `N = 2 * (M + m)` with `1 ≤ m`, `1 ≤ M`, and `4 ≤ N`. -/
theorem morse_check_torusEccDistSq (o₁ o₂ : KeplerOrbit)
    (hf : TauCeti.IsMorse torusModel (torusEccDistSq o₁ o₂)) :
    (TauCeti.totalCriticalCount torusModel (torusEccDistSq o₁ o₂)).toNat =
      2 * ((TauCeti.criticalCount torusModel (torusEccDistSq o₁ o₂) 2).toNat +
        (TauCeti.criticalCount torusModel (torusEccDistSq o₁ o₂) 0).toNat) ∧
      1 ≤ (TauCeti.criticalCount torusModel (torusEccDistSq o₁ o₂) 0).toNat ∧
      1 ≤ (TauCeti.criticalCount torusModel (torusEccDistSq o₁ o₂) 2).toNat ∧
      4 ≤ (TauCeti.totalCriticalCount torusModel (torusEccDistSq o₁ o₂)).toNat :=
  morse_check_anomalyTorus hf

/-! ### Check 3: Uniform Grid Sampling Bound for `d_min` -/

/-- Minimum of `eccDist o₁ o₂` over the `k × k` uniform anomaly grid `(2π i / k, 2π j / k)` for
`(i, j) : Fin k × Fin k` (`k ≥ 1`). -/
def uniformSampleGridMin (o₁ o₂ : KeplerOrbit) (k : ℕ) [NeZero k] : ℝ :=
  (Finset.univ : Finset (Fin k × Fin k)).inf' Finset.univ_nonempty
    fun p ↦ eccDist o₁ o₂ (2 * Real.pi * p.1.1 / k) (2 * Real.pi * p.2.1 / k)

theorem uniformSampleGridMin_def (o₁ o₂ : KeplerOrbit) (k : ℕ) [NeZero k] :
    uniformSampleGridMin o₁ o₂ k = (Finset.univ : Finset (Fin k × Fin k)).inf' Finset.univ_nonempty
      fun p ↦ eccDist o₁ o₂ (2 * Real.pi * p.1.1 / k) (2 * Real.pi * p.2.1 / k) := by rfl

theorem uniformSampleGridMin_le_eccDist (o₁ o₂ : KeplerOrbit) (k : ℕ) [NeZero k] (i j : Fin k) :
    uniformSampleGridMin o₁ o₂ k ≤
      eccDist o₁ o₂ (2 * Real.pi * i.1 / k) (2 * Real.pi * j.1 / k) := by
  rw [uniformSampleGridMin_def]; exact Finset.inf'_le _ (Finset.mem_univ (i, j))

/-- Minimum-distance sampling check: for every positive grid size `k` (in particular `k = 10`),
`keplerDmin o₁ o₂` never exceeds `uniformSampleGridMin o₁ o₂ k`. -/
theorem keplerDmin_le_uniformSampleGridMin (o₁ o₂ : KeplerOrbit) (k : ℕ) [NeZero k] :
    keplerDmin o₁ o₂ ≤ uniformSampleGridMin o₁ o₂ k := by
  rw [uniformSampleGridMin_def, Finset.le_inf'_iff]
  exact fun _ _ ↦ keplerDmin_le_eccDist o₁ o₂ _ _

/-- Specialization of `keplerDmin_le_uniformSampleGridMin` to the `10 × 10` grid (`k = 10`). -/
theorem keplerDmin_le_uniformSampleGridMin_ten (o₁ o₂ : KeplerOrbit) :
    keplerDmin o₁ o₂ ≤ uniformSampleGridMin o₁ o₂ 10 :=
  keplerDmin_le_uniformSampleGridMin o₁ o₂ 10

/-! ### Section 6.1 Test 1: Gronchi–Valsecchi Parabolic Bound and Counterexample -/

/-- Parameter rectangle `C = [0, 1] × [0, π / 2]` for `(e₁, i₁)`. -/
def gvSetC : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (Real.pi / 2)

theorem gvSetC_def : gvSetC = Icc 0 1 ×ˢ Icc 0 (Real.pi / 2) := by rfl

/-- Parameter rectangle `D(qmax) = [0, qmax] × [0, π / 2]` for `(q₁, ω₁)`. -/
def gvSetD (qmax : ℝ) : Set (ℝ × ℝ) := Icc 0 qmax ×ˢ Icc 0 (Real.pi / 2)

theorem gvSetD_def (qmax : ℝ) : gvSetD qmax = Icc 0 qmax ×ˢ Icc 0 (Real.pi / 2) := by rfl

/-- Squared distance between the perpendicular parabolic trajectory (`e₁ = 1`, `i₁ = π / 2`) of
pericenter `q` and argument of pericenter `om` at coordinate `x` and the reference-plane circular
orbit of radius `r₂` at its node. -/
def gvParabolicDistSq (q r₂ om x : ℝ) : ℝ :=
  (x - r₂ * Real.sin om) ^ 2 + ((x ^ 2 - 4 * q ^ 2) / (4 * q) + r₂ * Real.cos om) ^ 2

theorem gvParabolicDistSq_def (q r₂ om x : ℝ) :
    gvParabolicDistSq q r₂ om x =
      (x - r₂ * Real.sin om) ^ 2 + ((x ^ 2 - 4 * q ^ 2) / (4 * q) + r₂ * Real.cos om) ^ 2 := by rfl

theorem gvParabolicDistSq_nonneg (q r₂ om x : ℝ) : 0 ≤ gvParabolicDistSq q r₂ om x := by
  rw [gvParabolicDistSq_def]; positivity

/-- Geometric 3D realization of `gvParabolicDistSq`: for the perpendicular parabolic `ConicOrbit`
`⟨q, 1, π / 2, 0, om⟩` and circular `ConicOrbit` `⟨r₂, 0, 0, 0, 0⟩` at true anomaly `0`, the 3D
squared distance `trueDistSq` equals `gvParabolicDistSq q r₂ om (-2 * q * tan (f / 2))`. -/
theorem trueDistSq_parabolic_circular_eq_gvParabolicDistSq {q : ℝ} (hq : q ≠ 0) (r₂ om f : ℝ)
    (hf : Real.cos (f / 2) ≠ 0) :
    trueDistSq ⟨q, 1, Real.pi / 2, 0, om⟩ ⟨r₂, 0, 0, 0, 0⟩ f 0 =
      gvParabolicDistSq q r₂ om (-2 * q * Real.tan (f / 2)) := by
  set c := Real.cos (f / 2)
  set s := Real.sin (f / 2)
  have h1cos : 1 + Real.cos f = 2 * c ^ 2 := by
    have h := Real.cos_two_mul (f / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hcos : Real.cos f = c ^ 2 - s ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (f / 2); linarith [h1cos]
  have hsin : Real.sin f = 2 * s * c := by
    have h := Real.sin_two_mul (f / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hx1 : trueX ⟨q, 1, Real.pi / 2, 0, om⟩ f = q * (c ^ 2 - s ^ 2) / c ^ 2 := by
    rw [trueX_def, trueRadius_def, ConicOrbit.param_def]
    dsimp only; rw [one_mul, h1cos, hcos]; field_simp [hf]; ring
  have hy1 : trueY ⟨q, 1, Real.pi / 2, 0, om⟩ f = 2 * q * s / c := by
    rw [trueY_def, trueRadius_def, ConicOrbit.param_def]
    dsimp only; rw [one_mul, h1cos, hsin]; field_simp [hf]; ring
  have hx2 : trueX ⟨r₂, 0, 0, 0, 0⟩ 0 = r₂ := by
    simp [trueX_def, trueRadius_def, ConicOrbit.param_def]
  have hy2 : trueY ⟨r₂, 0, 0, 0, 0⟩ 0 = 0 := by
    simp [trueY_def]
  have hK : (⟨q, 1, Real.pi / 2, 0, om⟩ : ConicOrbit).coeffK ⟨r₂, 0, 0, 0, 0⟩ = Real.cos om := by
    simp [ConicOrbit.coeffK_def, PiLp.inner_apply, Fin.sum_univ_three]
  have hL : (⟨q, 1, Real.pi / 2, 0, om⟩ : ConicOrbit).coeffL ⟨r₂, 0, 0, 0, 0⟩ = -Real.sin om := by
    simp [ConicOrbit.coeffL_def, PiLp.inner_apply, Fin.sum_univ_three]
  have hpar : ((-2 * q * Real.tan (f / 2)) ^ 2 - 4 * q ^ 2) / (4 * q) =
      -(q * (c ^ 2 - s ^ 2) / c ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]; change ((-2 * q * (s / c)) ^ 2 - 4 * q ^ 2) / (4 * q) = _
    field_simp [hq, hf]; ring
  rw [trueDistSq_expand, hx1, hy1, hx2, hy2, hK, hL, gvParabolicDistSq_def, hpar,
    Real.tan_eq_sin_div_cos]
  change _ = (-2 * q * (s / c) - r₂ * Real.sin om) ^ 2 +
    (-(q * (c ^ 2 - s ^ 2) / c ^ 2) + r₂ * Real.cos om) ^ 2
  linear_combination -r₂ ^ 2 * Real.cos_sq_add_sin_sq om

/-- Exact derivative of `gvParabolicDistSq q r₂ om` with respect to `x` for `q ≠ 0`, retaining the
factor `r₂` multiplying `cos om`. -/
theorem hasDerivAt_gvParabolicDistSq {q : ℝ} (hq : q ≠ 0) (r₂ om x : ℝ) :
    HasDerivAt (gvParabolicDistSq q r₂ om)
      ((x ^ 3 + 4 * q * (q + r₂ * Real.cos om) * x - 8 * r₂ * q ^ 2 * Real.sin om) / (4 * q ^ 2))
      x := by
  have hfun : gvParabolicDistSq q r₂ om = fun t ↦
      (t - r₂ * Real.sin om) ^ 2 + ((t ^ 2 - 4 * q ^ 2) * (4 * q)⁻¹ + r₂ * Real.cos om) ^ 2 := by
    funext t; rw [gvParabolicDistSq_def, div_eq_mul_inv]
  rw [hfun]
  have h1 := ((hasDerivAt_id x).sub_const (r₂ * Real.sin om)).pow 2
  have h2 := (((((hasDerivAt_id x).pow 2).sub_const (4 * q ^ 2)).mul_const (4 * q)⁻¹).add_const
    (r₂ * Real.cos om)).pow 2
  refine (h1.add h2).congr_deriv ?_
  dsimp only [id, Pi.pow_apply]
  norm_num; field_simp [hq]; ring

/-- Corrected Gronchi–Valsecchi cubic polynomial `X^3 + 4q(q + r₂ cos om)X - 8 r₂ q^2 sin om`
whose root gives the critical point of `gvParabolicDistSq q r₂ om`. -/
def gvCubicCorrected (q r₂ om : ℝ) : Polynomial ℝ :=
  X ^ 3 + C (4 * q * (q + r₂ * Real.cos om)) * X - C (8 * r₂ * q ^ 2 * Real.sin om)

/-- Literal cubic polynomial `X^3 + 4q(q + cos om)X - 8 r₂ q^2 sin om` printed in Section 6.1,
omitting the factor `r₂` before `cos om`. -/
def gvCubicPaperTypo (q r₂ om : ℝ) : Polynomial ℝ :=
  X ^ 3 + C (4 * q * (q + Real.cos om)) * X - C (8 * r₂ * q ^ 2 * Real.sin om)

@[simp]
theorem eval_gvCubicCorrected (q r₂ om x : ℝ) :
    (gvCubicCorrected q r₂ om).eval x =
      x ^ 3 + 4 * q * (q + r₂ * Real.cos om) * x - 8 * r₂ * q ^ 2 * Real.sin om := by
  simp [gvCubicCorrected]

@[simp]
theorem eval_gvCubicPaperTypo (q r₂ om x : ℝ) :
    (gvCubicPaperTypo q r₂ om).eval x =
      x ^ 3 + 4 * q * (q + Real.cos om) * x - 8 * r₂ * q ^ 2 * Real.sin om := by
  simp [gvCubicPaperTypo]

/-- When `r₂ = 1` (e.g. Earth's 1 AU circular orbit), `gvCubicPaperTypo` and `gvCubicCorrected`
coincide identically. -/
theorem gvCubicPaperTypo_one (q om : ℝ) : gvCubicPaperTypo q 1 om = gvCubicCorrected q 1 om := by
  simp [gvCubicPaperTypo, gvCubicCorrected]

theorem deriv_gvParabolicDistSq {q : ℝ} (hq : q ≠ 0) (r₂ om x : ℝ) :
    deriv (gvParabolicDistSq q r₂ om) x = (gvCubicCorrected q r₂ om).eval x / (4 * q ^ 2) := by
  rw [(hasDerivAt_gvParabolicDistSq hq r₂ om x).deriv, eval_gvCubicCorrected]

private lemma strictMono_depressed_cubic {a : ℝ} (ha : 0 < a) (b : ℝ) :
    StrictMono fun x : ℝ ↦ x ^ 3 + a * x + b := fun x y hxy ↦ by
  have hdiff : (y ^ 3 + a * y + b) - (x ^ 3 + a * x + b) =
      (y - x) * (((x + y) ^ 2 + x ^ 2 + y ^ 2) / 2 + a) := by ring
  have hpos : 0 < ((x + y) ^ 2 + x ^ 2 + y ^ 2) / 2 + a := by positivity
  linarith [mul_pos (sub_pos.mpr hxy) hpos]

private lemma existsUnique_depressed_cubic {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃! x : ℝ, x ^ 3 + a * x + b = 0 := by
  let M : ℝ := |b| / a + 1
  have hM : 0 < M := by positivity
  have hab : a * M = |b| + a := by dsimp [M]; field_simp [ha.ne']
  have hM3 : 0 < M ^ 3 := pow_pos hM 3
  have hlow : (-M) ^ 3 + a * (-M) + b ≤ 0 := by
    linarith [le_abs_self b, show (-M) ^ 3 + a * (-M) + b = -M ^ 3 - a * M + b by ring]
  have hhigh : 0 ≤ M ^ 3 + a * M + b := by linarith [neg_abs_le b]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3 + a * x + b) (Icc (-M) M) := by fun_prop
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlow, hhigh⟩
  exact ⟨x, hx, fun y hy ↦ (strictMono_depressed_cubic ha b).injective (hy.trans hx.symm)⟩

private lemma lin_coeff_pos {q r₂ om : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) : 0 < 4 * q * (q + r₂ * Real.cos om) := by
  have hcos : 0 ≤ Real.cos om :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hom.1, Real.pi_pos], hom.2⟩
  positivity

/-- Existence and uniqueness of the real root of `gvCubicCorrected q r₂ om` for `0 < q`, `0 ≤ r₂`,
and `om ∈ [0, π / 2]`. -/
theorem existsUnique_isRoot_gvCubicCorrected {q r₂ om : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) : ∃! x : ℝ, (gvCubicCorrected q r₂ om).IsRoot x := by
  simpa only [Polynomial.IsRoot, eval_gvCubicCorrected, sub_eq_add_neg] using
    existsUnique_depressed_cubic (lin_coeff_pos hq hr₂ hom) (-(8 * r₂ * q ^ 2 * Real.sin om))

/-- Unique real root `ξ(q, r₂, om)` of `gvCubicCorrected q r₂ om` when `0 < 4q(q + r₂ cos om)`. -/
def gvRootXi (q r₂ om : ℝ) : ℝ :=
  if h : 0 < 4 * q * (q + r₂ * Real.cos om) then
    (existsUnique_depressed_cubic h (-(8 * r₂ * q ^ 2 * Real.sin om))).choose
  else 0

theorem isRoot_gvCubicCorrected_gvRootXi {q r₂ om : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) : (gvCubicCorrected q r₂ om).IsRoot (gvRootXi q r₂ om) := by
  have ha := lin_coeff_pos hq hr₂ hom
  simp only [Polynomial.IsRoot, eval_gvCubicCorrected, gvRootXi, ha, ↓reduceDIte, sub_eq_add_neg]
  exact (existsUnique_depressed_cubic ha (-(8 * r₂ * q ^ 2 * Real.sin om))).choose_spec.1

theorem eq_gvRootXi_of_isRoot_gvCubicCorrected {q r₂ om x : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) (hx : (gvCubicCorrected q r₂ om).IsRoot x) :
    x = gvRootXi q r₂ om := by
  have ha := lin_coeff_pos hq hr₂ hom
  simp only [gvRootXi, ha, ↓reduceDIte]
  rw [Polynomial.IsRoot, eval_gvCubicCorrected, sub_eq_add_neg] at hx
  exact (existsUnique_depressed_cubic ha (-(8 * r₂ * q ^ 2 * Real.sin om))).choose_spec.2 x hx

/-- Exact quartic sum-of-squares factorization of `gvParabolicDistSq q r₂ om x` around any root `ξ`
of `gvCubicCorrected q r₂ om`. -/
theorem gvParabolicDistSq_sub_eq_of_isRoot {q r₂ om ξ : ℝ} (hq : q ≠ 0)
    (hξ : (gvCubicCorrected q r₂ om).IsRoot ξ) (x : ℝ) :
    16 * q ^ 2 * (gvParabolicDistSq q r₂ om x - gvParabolicDistSq q r₂ om ξ) =
      (x - ξ) ^ 2 * ((x + ξ) ^ 2 + 2 * ξ ^ 2 + 8 * q * (q + r₂ * Real.cos om)) := by
  rw [Polynomial.IsRoot, eval_gvCubicCorrected] at hξ
  have hval (t : ℝ) : 16 * q ^ 2 * gvParabolicDistSq q r₂ om t =
      16 * q ^ 2 * (t - r₂ * Real.sin om) ^ 2 +
        (t ^ 2 - 4 * q ^ 2 + 4 * q * r₂ * Real.cos om) ^ 2 := by
    rw [gvParabolicDistSq_def]; field_simp [hq]; ring
  rw [mul_sub, hval x, hval ξ]
  linear_combination 4 * (x - ξ) * hξ

/-- Strict global minimality: `gvParabolicDistSq q r₂ om` is strictly larger at every
`x ≠ gvRootXi q r₂ om` than at `gvRootXi q r₂ om`. -/
theorem gvParabolicDistSq_gvRootXi_lt_of_ne {q r₂ om x : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) (hne : x ≠ gvRootXi q r₂ om) :
    gvParabolicDistSq q r₂ om (gvRootXi q r₂ om) < gvParabolicDistSq q r₂ om x := by
  have ha := lin_coeff_pos hq hr₂ hom
  have hfac := gvParabolicDistSq_sub_eq_of_isRoot hq.ne'
    (isRoot_gvCubicCorrected_gvRootXi hq hr₂ hom) x
  have hsq : 0 < (x - gvRootXi q r₂ om) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hquad : 0 < (x + gvRootXi q r₂ om) ^ 2 + 2 * gvRootXi q r₂ om ^ 2 +
      8 * q * (q + r₂ * Real.cos om) := by
    nlinarith [sq_nonneg (x + gvRootXi q r₂ om), sq_nonneg (gvRootXi q r₂ om), ha]
  have hpos : 0 < 16 * q ^ 2 *
      (gvParabolicDistSq q r₂ om x - gvParabolicDistSq q r₂ om (gvRootXi q r₂ om)) := by
    rw [hfac]; exact mul_pos hsq hquad
  nlinarith [show 0 < 16 * q ^ 2 by positivity]

/-- `gvRootXi q r₂ om` globally minimizes `gvParabolicDistSq q r₂ om` on `ℝ`. -/
theorem gvParabolicDistSq_gvRootXi_le {q r₂ om : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) (x : ℝ) :
    gvParabolicDistSq q r₂ om (gvRootXi q r₂ om) ≤ gvParabolicDistSq q r₂ om x := by
  rcases eq_or_ne x (gvRootXi q r₂ om) with rfl | hne
  · exact le_rfl
  · exact (gvParabolicDistSq_gvRootXi_lt_of_ne hq hr₂ hom hne).le

/-- Perpendicular parabolic-circular distance `δ(q, r₂, om) = √(gvParabolicDistSq q r₂ om ξ)`. -/
def gvDelta (q r₂ om : ℝ) : ℝ := Real.sqrt (gvParabolicDistSq q r₂ om (gvRootXi q r₂ om))

theorem gvDelta_def (q r₂ om : ℝ) :
    gvDelta q r₂ om = Real.sqrt (gvParabolicDistSq q r₂ om (gvRootXi q r₂ om)) := by rfl

/-- Gronchi–Valsecchi optimal MOID upper bound `max (r₂ - q) (δ(q, r₂, om))`. -/
def gvOptimalBound (q r₂ om : ℝ) : ℝ := max (r₂ - q) (gvDelta q r₂ om)

theorem gvOptimalBound_def (q r₂ om : ℝ) :
    gvOptimalBound q r₂ om = max (r₂ - q) (gvDelta q r₂ om) := by rfl

/-- Unique real root of `gvCubicPaperTypo q r₂ om` when `0 < 4q(q + cos om)`. -/
def gvTypoRootXi (q r₂ om : ℝ) : ℝ :=
  if h : 0 < 4 * q * (q + Real.cos om) then
    (existsUnique_depressed_cubic h (-(8 * r₂ * q ^ 2 * Real.sin om))).choose
  else 0

theorem isRoot_gvCubicPaperTypo_gvTypoRootXi {q r₂ om : ℝ} (hq : 0 < q)
    (hom : om ∈ Icc 0 (Real.pi / 2)) :
    (gvCubicPaperTypo q r₂ om).IsRoot (gvTypoRootXi q r₂ om) := by
  have ha : 0 < 4 * q * (q + Real.cos om) := by simpa using lin_coeff_pos hq zero_le_one hom
  simp only [Polynomial.IsRoot, eval_gvCubicPaperTypo, gvTypoRootXi, ha, ↓reduceDIte,
    sub_eq_add_neg]
  exact (existsUnique_depressed_cubic ha (-(8 * r₂ * q ^ 2 * Real.sin om))).choose_spec.1

private lemma sin_arcsin_four_fifths : Real.sin (Real.arcsin (4 / 5)) = 4 / 5 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

private lemma cos_arcsin_four_fifths : Real.cos (Real.arcsin (4 / 5)) = 3 / 5 := by
  rw [Real.cos_arcsin, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma arcsin_four_fifths_mem_Icc : Real.arcsin (4 / 5) ∈ Icc 0 (Real.pi / 2) :=
  ⟨Real.arcsin_nonneg.mpr (by norm_num), Real.arcsin_le_pi_div_two (4 / 5)⟩

/-- At `(q, r₂, om) = (1/2, 5, arcsin(4/5)) ∈ gvSetD (13/10)`, `ξ = 1` is the unique global
minimizer of `gvParabolicDistSq` on `ℝ` (`gvRootXi = 1`, minimum value `18`). -/
theorem gvRootXi_counterexample :
    ((1 / 2 : ℝ), Real.arcsin (4 / 5)) ∈ gvSetD (13 / 10) ∧
      (gvCubicCorrected (1 / 2) 5 (Real.arcsin (4 / 5))).eval 1 = 0 ∧
      gvRootXi (1 / 2) 5 (Real.arcsin (4 / 5)) = 1 ∧
      (∀ x : ℝ, 4 * (gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) x - 18) =
        (x - 1) ^ 2 * (x ^ 2 + 2 * x + 17)) ∧
      ∀ x : ℝ, 18 ≤ gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) x ∧
        (gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) x = 18 ↔ x = 1) := by
  have hmem : ((1 / 2 : ℝ), Real.arcsin (4 / 5)) ∈ gvSetD (13 / 10) :=
    ⟨⟨by norm_num, by norm_num⟩, arcsin_four_fifths_mem_Icc⟩
  have heval : (gvCubicCorrected (1 / 2) 5 (Real.arcsin (4 / 5))).eval 1 = 0 := by
    rw [eval_gvCubicCorrected, sin_arcsin_four_fifths, cos_arcsin_four_fifths]; norm_num
  have hroot : gvRootXi (1 / 2) 5 (Real.arcsin (4 / 5)) = 1 :=
    (eq_gvRootXi_of_isRoot_gvCubicCorrected (by norm_num) (by norm_num)
      arcsin_four_fifths_mem_Icc heval).symm
  have hquad : ∀ x : ℝ, 4 * (gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) x - 18) =
      (x - 1) ^ 2 * (x ^ 2 + 2 * x + 17) := fun x ↦ by
    rw [gvParabolicDistSq_def, sin_arcsin_four_fifths, cos_arcsin_four_fifths]; ring
  refine ⟨hmem, heval, hroot, hquad, fun x ↦ ?_⟩
  have hpos : 0 < x ^ 2 + 2 * x + 17 := by
    have : x ^ 2 + 2 * x + 17 = (x + 1) ^ 2 + 16 := by ring
    rw [this]; positivity
  refine ⟨by linarith [hquad x, show 0 ≤ (x - 1) ^ 2 * (x ^ 2 + 2 * x + 17) by positivity],
    ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; linarith [hquad 1]⟩⟩
  have hq := hquad x; rw [hx, sub_self, mul_zero] at hq
  rcases mul_eq_zero.mp hq.symm with h1 | h2
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · linarith

/-- Counterexample witnessing the missing `r₂` factor in `gvCubicPaperTypo`: at
`(q, r₂, om) = (1/2, 5, arcsin(4/5))`, `gvCubicPaperTypo` evaluates to `-24/5 ≠ 0` at `ξ = 1`,
and at its unique real root `ξ_typo` the derivative of `gvParabolicDistSq` is nonzero and
`gvParabolicDistSq` is strictly larger than at `1`. -/
theorem gvCubicPaperTypo_counterexample :
    (gvCubicPaperTypo (1 / 2) 5 (Real.arcsin (4 / 5))).eval 1 = -24 / 5 ∧
      (gvCubicPaperTypo (1 / 2) 5 (Real.arcsin (4 / 5))).eval 1 ≠ 0 ∧
      deriv (gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)))
        (gvTypoRootXi (1 / 2) 5 (Real.arcsin (4 / 5))) ≠ 0 ∧
      gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) 1 <
        gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5))
          (gvTypoRootXi (1 / 2) 5 (Real.arcsin (4 / 5))) := by
  have heval : (gvCubicPaperTypo (1 / 2) 5 (Real.arcsin (4 / 5))).eval 1 = -24 / 5 := by
    rw [eval_gvCubicPaperTypo, sin_arcsin_four_fifths, cos_arcsin_four_fifths]; norm_num
  set ξt := gvTypoRootXi (1 / 2) 5 (Real.arcsin (4 / 5))
  have hrt : (gvCubicPaperTypo (1 / 2) 5 (Real.arcsin (4 / 5))).eval ξt = 0 :=
    isRoot_gvCubicPaperTypo_gvTypoRootXi (by norm_num) arcsin_four_fifths_mem_Icc
  have hne1 : ξt ≠ 1 := fun h ↦ by rw [h, heval] at hrt; norm_num at hrt
  obtain ⟨-, -, hxi1, -, -⟩ := gvRootXi_counterexample
  have hne_root : ξt ≠ gvRootXi (1 / 2) 5 (Real.arcsin (4 / 5)) := by rwa [hxi1]
  have hder : deriv (gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5))) ξt ≠ 0 := by
    rw [deriv_gvParabolicDistSq (by norm_num)]
    refine div_ne_zero (fun hc ↦ hne_root ?_) (by norm_num)
    exact eq_gvRootXi_of_isRoot_gvCubicCorrected (by norm_num) (by norm_num)
      arcsin_four_fifths_mem_Icc hc
  have hlt : gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) 1 <
      gvParabolicDistSq (1 / 2) 5 (Real.arcsin (4 / 5)) ξt := by
    nth_rw 2 [← hxi1]
    exact gvParabolicDistSq_gvRootXi_lt_of_ne (by norm_num) (by norm_num)
      arcsin_four_fifths_mem_Icc hne_root
  exact ⟨heval, by rw [heval]; norm_num, hder, hlt⟩

/-! ### Section 6.1 Test 2: Gronchi–Niederman Nodal Distances and `d_min ≤ δ_nod` -/

/-- Ascending-node conic radius `r_+ = q * (1 + e) / (1 + e * cos ωMut)`. -/
def nodalRadiusPlus (q e ωMut : ℝ) : ℝ := q * (1 + e) / (1 + e * Real.cos ωMut)

theorem nodalRadiusPlus_def (q e ωMut : ℝ) :
    nodalRadiusPlus q e ωMut = q * (1 + e) / (1 + e * Real.cos ωMut) := by rfl

/-- Descending-node conic radius `r_- = q * (1 + e) / (1 - e * cos ωMut)`. -/
def nodalRadiusMinus (q e ωMut : ℝ) : ℝ := q * (1 + e) / (1 - e * Real.cos ωMut)

theorem nodalRadiusMinus_def (q e ωMut : ℝ) :
    nodalRadiusMinus q e ωMut = q * (1 + e) / (1 - e * Real.cos ωMut) := by rfl

/-- Signed ascending nodal distance `d_nod^+ = r_+' - r_+`. -/
def dnodPlus (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) : ℝ :=
  nodalRadiusPlus q₂ e₂ ωMut₂ - nodalRadiusPlus q₁ e₁ ωMut₁

theorem dnodPlus_def (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) :
    dnodPlus q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ =
      nodalRadiusPlus q₂ e₂ ωMut₂ - nodalRadiusPlus q₁ e₁ ωMut₁ := by rfl

/-- Signed descending nodal distance `d_nod^- = r_-' - r_-`. -/
def dnodMinus (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) : ℝ :=
  nodalRadiusMinus q₂ e₂ ωMut₂ - nodalRadiusMinus q₁ e₁ ωMut₁

theorem dnodMinus_def (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) :
    dnodMinus q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ =
      nodalRadiusMinus q₂ e₂ ωMut₂ - nodalRadiusMinus q₁ e₁ ωMut₁ := by rfl

/-- Minimal nodal distance `δ_nod = min |d_nod^+| |d_nod^-|`. -/
def deltaNod (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) : ℝ :=
  min |dnodPlus q₁ e₁ ωMut₁ q₂ e₂ ωMut₂| |dnodMinus q₁ e₁ ωMut₁ q₂ e₂ ωMut₂|

theorem deltaNod_def (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) :
    deltaNod q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ =
      min |dnodPlus q₁ e₁ ωMut₁ q₂ e₂ ωMut₂| |dnodMinus q₁ e₁ ωMut₁ q₂ e₂ ωMut₂| := by rfl

theorem deltaNod_nonneg (q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ : ℝ) :
    0 ≤ deltaNod q₁ e₁ ωMut₁ q₂ e₂ ωMut₂ :=
  le_min (abs_nonneg _) (abs_nonneg _)

/-- Parameter rectangle `C' = [0, 1] × [0, π]` for `(e₁, ω₂^M)`. -/
def gnSetCPrime : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 Real.pi

theorem gnSetCPrime_def : gnSetCPrime = Icc 0 1 ×ˢ Icc 0 Real.pi := by rfl

/-- Auxiliary quantity `ξ_*'(q, om)` in the Gronchi–Niederman upper bound. -/
def gnXiStarPrime (o₂ : KeplerOrbit) (q om : ℝ) : ℝ :=
  4 * q * Real.cos om /
    (o₂.param * Real.sin om ^ 2 +
      Real.sqrt (o₂.param ^ 2 * Real.sin om ^ 4 + 16 * q ^ 2 * Real.cos om ^ 2))

theorem gnXiStarPrime_def (o₂ : KeplerOrbit) (q om : ℝ) :
    gnXiStarPrime o₂ q om =
      4 * q * Real.cos om /
        (o₂.param * Real.sin om ^ 2 +
          Real.sqrt (o₂.param ^ 2 * Real.sin om ^ 4 + 16 * q ^ 2 * Real.cos om ^ 2)) := by rfl

/-- Clamped auxiliary quantity `ξ̂_*' = min(ξ_*', e₂)` in the Gronchi–Niederman upper bound. -/
def gnXiHatStarPrime (o₂ : KeplerOrbit) (q om : ℝ) : ℝ := min (gnXiStarPrime o₂ q om) o₂.e

theorem gnXiHatStarPrime_def (o₂ : KeplerOrbit) (q om : ℝ) :
    gnXiHatStarPrime o₂ q om = min (gnXiStarPrime o₂ q om) o₂.e := by rfl

/-- Auxiliary eccentricity `e_*(q, om)` in the Gronchi–Niederman linking bound. -/
def gnEStar (o₂ : KeplerOrbit) (q om : ℝ) : ℝ :=
  2 * (o₂.param - q * (1 - o₂.e ^ 2)) /
    (q * (1 - o₂.e ^ 2) +
      Real.sqrt (q ^ 2 * (1 - o₂.e ^ 2) ^ 2 +
        4 * o₂.param * Real.cos om ^ 2 * (o₂.param - q * (1 - o₂.e ^ 2))))

theorem gnEStar_def (o₂ : KeplerOrbit) (q om : ℝ) :
    gnEStar o₂ q om =
      2 * (o₂.param - q * (1 - o₂.e ^ 2)) /
        (q * (1 - o₂.e ^ 2) +
          Real.sqrt (q ^ 2 * (1 - o₂.e ^ 2) ^ 2 +
            4 * o₂.param * Real.cos om ^ 2 * (o₂.param - q * (1 - o₂.e ^ 2)))) := by rfl

/-- Clamped auxiliary eccentricity `ê_* = max(0, min(e_*, 1))` in `[0, 1]`. -/
def gnEHatStar (o₂ : KeplerOrbit) (q om : ℝ) : ℝ := max 0 (min (gnEStar o₂ q om) 1)

theorem gnEHatStar_def (o₂ : KeplerOrbit) (q om : ℝ) :
    gnEHatStar o₂ q om = max 0 (min (gnEStar o₂ q om) 1) := by rfl

theorem gnEHatStar_mem_Icc (o₂ : KeplerOrbit) (q om : ℝ) : gnEHatStar o₂ q om ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Internal configuration upper bound `u_int^ω(q) = p₂ - q`. -/
def uppIntOm (o₂ : KeplerOrbit) (q : ℝ) : ℝ := o₂.param - q

theorem uppIntOm_def (o₂ : KeplerOrbit) (q : ℝ) : uppIntOm o₂ q = o₂.param - q := by rfl

/-- External configuration upper bound `u_ext^ω(q, om)`. -/
def uppExtOm (o₂ : KeplerOrbit) (q om : ℝ) : ℝ :=
  min (2 * q / (1 - Real.cos om) - o₂.param / (1 - gnXiHatStarPrime o₂ q om))
    (2 * q / (1 + Real.cos om) - o₂.periapsis)

theorem uppExtOm_def (o₂ : KeplerOrbit) (q om : ℝ) :
    uppExtOm o₂ q om =
      min (2 * q / (1 - Real.cos om) - o₂.param / (1 - gnXiHatStarPrime o₂ q om))
        (2 * q / (1 + Real.cos om) - o₂.periapsis) := by rfl

/-- Linking configuration upper bound `u_link^ω(q, om)`. -/
def uppLinkOm (o₂ : KeplerOrbit) (q om : ℝ) : ℝ :=
  min (o₂.apoapsis - nodalRadiusPlus q (gnEHatStar o₂ q om) om)
    (2 * q / (1 - Real.cos om) - o₂.periapsis)

theorem uppLinkOm_def (o₂ : KeplerOrbit) (q om : ℝ) :
    uppLinkOm o₂ q om =
      min (o₂.apoapsis - nodalRadiusPlus q (gnEHatStar o₂ q om) om)
        (2 * q / (1 - Real.cos om) - o₂.periapsis) := by rfl

/-- Gronchi–Niederman closed-form upper bound `max {u_int^ω, u_ext^ω, u_link^ω}` on `δ_nod`. -/
def gnMaxDeltaNodBound (o₂ : KeplerOrbit) (q om : ℝ) : ℝ :=
  max (uppIntOm o₂ q) (max (uppExtOm o₂ q om) (uppLinkOm o₂ q om))

theorem gnMaxDeltaNodBound_def (o₂ : KeplerOrbit) (q om : ℝ) :
    gnMaxDeltaNodBound o₂ q om =
      max (uppIntOm o₂ q) (max (uppExtOm o₂ q om) (uppLinkOm o₂ q om)) := by rfl

private lemma exists_cos_sin_of_sq_add_sq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ u : ℝ, Real.cos u = c ∧ Real.sin u = s := by
  let w : ℂ := ⟨c, s⟩
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : c * c + s * s = 1 := by linear_combination hcs
    rw [this, Real.sqrt_one]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hnorm
  exact ⟨w.arg, by rw [Complex.cos_arg hw0, hnorm, div_one],
    by rw [Complex.sin_arg, hnorm, div_one]⟩

/-- Surjectivity of the eccentric-to-true anomaly parametrization on any elliptic orbit: every
3D point `truePos o.toConic f` is realized as `eccPos o u` for some eccentric anomaly `u : ℝ`. -/
theorem exists_eccPos_eq_truePos {o : KeplerOrbit} (ho : o.IsElliptic) (f : ℝ) :
    ∃ u : ℝ, eccPos o u = truePos o.toConic f := by
  rw [KeplerOrbit.isElliptic_iff] at ho
  rcases ho with ⟨_, he0, he1⟩
  have hden : 0 < 1 + o.e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hsq_sqrt : Real.sqrt (1 - o.e ^ 2) ^ 2 = 1 - o.e ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith))
  let c : ℝ := (o.e + Real.cos f) / (1 + o.e * Real.cos f)
  let s : ℝ := Real.sqrt (1 - o.e ^ 2) * Real.sin f / (1 + o.e * Real.cos f)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; field_simp [hden.ne']
    linear_combination Real.sin f ^ 2 * hsq_sqrt + (1 - o.e ^ 2) * Real.cos_sq_add_sin_sq f
  obtain ⟨u, hcu, hsu⟩ := exists_cos_sin_of_sq_add_sq hcs
  refine ⟨u, ?_⟩
  rw [eccPos_def, truePos_def, mathcalP_def, mathcalQ_def, eccX_def, eccY_def, hcu, hsu,
    trueX_def, trueY_def, trueRadius_def, KeplerOrbit.toConic_param, KeplerOrbit.toConic_e,
    KeplerOrbit.toConic_incl, KeplerOrbit.toConic_node, KeplerOrbit.toConic_argPeri,
    KeplerOrbit.param_def]
  congr 2
  · change o.a * ((o.e + Real.cos f) / (1 + o.e * Real.cos f) - o.e) = _
    field_simp [hden.ne']; ring
  · change o.a * Real.sqrt (1 - o.e ^ 2) *
      (Real.sqrt (1 - o.e ^ 2) * Real.sin f / (1 + o.e * Real.cos f)) = _
    field_simp [hden.ne']; linear_combination Real.sin f * hsq_sqrt

/-- For any two elliptic orbits and any true anomalies `f₁, f₂ : ℝ`, the MOID `keplerDmin` is
at most `trueDist o₁.toConic o₂.toConic f₁ f₂`. -/
theorem keplerDmin_le_trueDist {o₁ o₂ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (ho₂ : o₂.IsElliptic) (f₁ f₂ : ℝ) :
    keplerDmin o₁ o₂ ≤ trueDist o₁.toConic o₂.toConic f₁ f₂ := by
  obtain ⟨u₁, hu₁⟩ := exists_eccPos_eq_truePos ho₁ f₁
  obtain ⟨u₂, hu₂⟩ := exists_eccPos_eq_truePos ho₂ f₂
  rw [trueDist_def, ← hu₁, ← hu₂, ← eccDist_def]
  exact keplerDmin_le_eccDist o₁ o₂ u₁ u₂

private lemma norm_linComb_perifocal (o : KeplerOrbit) (θ : ℝ) :
    ‖Real.cos θ • mathcalP o + Real.sin θ • mathcalQ o‖ = 1 := by
  have hsq : ‖Real.cos θ • mathcalP o + Real.sin θ • mathcalQ o‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, mathcalP_def, mathcalQ_def]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_perifocalP_self, inner_perifocalQ_self, inner_perifocalP_perifocalQ,
      inner_perifocalQ_perifocalP, RCLike.conj_to_real]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hnn := norm_nonneg (Real.cos θ • mathcalP o + Real.sin θ • mathcalQ o)
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-- Every pair of 3D Keplerian orbits admits mutual node angles `(ωMut₁, ωMut₂)` whose unit
direction vectors in the two orbital planes coincide (`u_node ∈ P₁ ∩ P₂`). -/
theorem exists_mutualNode_angles (o₁ o₂ : KeplerOrbit) :
    ∃ ωMut₁ ωMut₂ : ℝ,
      Real.cos ωMut₁ • mathcalP o₁ + Real.sin ωMut₁ • mathcalQ o₁ =
        Real.cos ωMut₂ • mathfrakP o₂ + Real.sin ωMut₂ • mathfrakQ o₂ := by
  let N₂ : EuclideanSpace ℝ (Fin 3) :=
    !₂[Real.sin o₂.incl * Real.sin o₂.node,
       -Real.sin o₂.incl * Real.cos o₂.node,
       Real.cos o₂.incl]
  let α : ℝ := inner ℝ (mathcalP o₁) N₂
  let β : ℝ := inner ℝ (mathcalQ o₁) N₂
  have hex₁ : ∃ ω₁ : ℝ,
      inner ℝ (Real.cos ω₁ • mathcalP o₁ + Real.sin ω₁ • mathcalQ o₁) N₂ = 0 := by
    by_cases hαβ : α ^ 2 + β ^ 2 = 0
    · exact ⟨0, by simp [α, show α = 0 by nlinarith [sq_nonneg α, sq_nonneg β]]⟩
    · have hpos : 0 < α ^ 2 + β ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hαβ)
      let r : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
      have hr : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      obtain ⟨ω₁, hc₁, hs₁⟩ := exists_cos_sin_of_sq_add_sq (c := β / r) (s := -α / r)
        (by field_simp [hr0]; linarith [hr])
      refine ⟨ω₁, ?_⟩
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hc₁, hs₁]
      change β / r * α + -α / r * β = 0; ring
  obtain ⟨ω₁, hω₁⟩ := hex₁
  set u := Real.cos ω₁ • mathcalP o₁ + Real.sin ω₁ • mathcalQ o₁
  have hdecomp : u = inner ℝ u (mathfrakP o₂) • mathfrakP o₂ +
      inner ℝ u (mathfrakQ o₂) • mathfrakQ o₂ := by
    have h0 : Real.sin o₂.incl * Real.sin o₂.node * u 0 +
        -(Real.sin o₂.incl * Real.cos o₂.node * u 1) + Real.cos o₂.incl * u 2 = 0 := by
      simpa [N₂, PiLp.inner_apply, Fin.sum_univ_three] using hω₁
    have hc1 := Real.cos_sq_add_sin_sq o₂.argPeri
    have hc2 := Real.cos_sq_add_sin_sq o₂.node
    have hc3 := Real.cos_sq_add_sin_sq o₂.incl
    ext j
    simp only [mathfrakP_def, mathfrakQ_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
      perifocalP_zero, perifocalP_one, perifocalP_two, perifocalQ_zero, perifocalQ_one,
      perifocalQ_two]
    fin_cases j
    · simp only [Fin.zero_eta, perifocalP_zero, perifocalQ_zero]
      linear_combination
        (Real.sin o₂.incl * Real.sin o₂.node) * h0 -
          u 0 * (Real.cos o₂.node ^ 2 + Real.cos o₂.incl ^ 2 * Real.sin o₂.node ^ 2) * hc1 -
          u 0 * Real.sin o₂.node ^ 2 * hc3 - u 0 * hc2 -
          u 1 * (1 - Real.cos o₂.incl ^ 2) * Real.cos o₂.node * Real.sin o₂.node * hc1 +
          u 1 * Real.cos o₂.node * Real.sin o₂.node * hc3 +
          u 2 * Real.cos o₂.incl * Real.sin o₂.incl * Real.sin o₂.node * hc1
    · simp only [Fin.mk_one, perifocalP_one, perifocalQ_one]
      linear_combination
        -(Real.sin o₂.incl * Real.cos o₂.node) * h0 -
          u 0 * (1 - Real.cos o₂.incl ^ 2) * Real.cos o₂.node * Real.sin o₂.node * hc1 +
          u 0 * Real.cos o₂.node * Real.sin o₂.node * hc3 -
          u 1 * (Real.sin o₂.node ^ 2 + Real.cos o₂.incl ^ 2 * Real.cos o₂.node ^ 2) * hc1 -
          u 1 * Real.cos o₂.node ^ 2 * hc3 - u 1 * hc2 -
          u 2 * Real.cos o₂.incl * Real.sin o₂.incl * Real.cos o₂.node * hc1
    · simp only [Fin.reduceFinMk, perifocalP_two, perifocalQ_two]
      linear_combination
        Real.cos o₂.incl * h0 +
          u 0 * Real.cos o₂.incl * Real.sin o₂.incl * Real.sin o₂.node * hc1 -
          u 1 * Real.cos o₂.incl * Real.sin o₂.incl * Real.cos o₂.node * hc1 -
          u 2 * Real.sin o₂.incl ^ 2 * hc1 - u 2 * hc3
  have hcs₂ : inner ℝ u (mathfrakP o₂) ^ 2 + inner ℝ u (mathfrakQ o₂) ^ 2 = 1 := by
    have hu2 : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_linComb_perifocal o₁ ω₁, one_pow]
    conv_lhs at hu2 => rw [hdecomp]
    simp only [mathfrakP_def, mathfrakQ_def, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_perifocalP_self, inner_perifocalQ_self, inner_perifocalP_perifocalQ,
      inner_perifocalQ_perifocalP, RCLike.conj_to_real] at hu2 ⊢
    linarith
  obtain ⟨ω₂, hc₂, hs₂⟩ := exists_cos_sin_of_sq_add_sq hcs₂
  exact ⟨ω₁, ω₂, by dsimp [u] at hdecomp; rw [hdecomp, hc₂, hs₂]⟩

/-- True-anomaly nodal distance identities along the mutual line of nodes: evaluating `trueDist`
at `(ωMut₁, ωMut₂)` yields `|dnodPlus|`, and evaluating at `(ωMut₁ + π, ωMut₂ + π)` yields
`|dnodMinus|`. -/
theorem trueDist_eq_abs_dnod_of_mutualNodes (o₁ o₂ : KeplerOrbit) {ωMut₁ ωMut₂ : ℝ}
    (hnode : Real.cos ωMut₁ • mathcalP o₁ + Real.sin ωMut₁ • mathcalQ o₁ =
      Real.cos ωMut₂ • mathfrakP o₂ + Real.sin ωMut₂ • mathfrakQ o₂) :
    trueDist o₁.toConic o₂.toConic ωMut₁ ωMut₂ =
      |dnodPlus o₁.periapsis o₁.e ωMut₁ o₂.periapsis o₂.e ωMut₂| ∧
    trueDist o₁.toConic o₂.toConic (ωMut₁ + Real.pi) (ωMut₂ + Real.pi) =
      |dnodMinus o₁.periapsis o₁.e ωMut₁ o₂.periapsis o₂.e ωMut₂| := by
  set uNode := Real.cos ωMut₁ • mathcalP o₁ + Real.sin ωMut₁ • mathcalQ o₁
  have huNorm : ‖uNode‖ = 1 := norm_linComb_perifocal o₁ ωMut₁
  have hparam (o : KeplerOrbit) : o.toConic.param = o.periapsis * (1 + o.e) := by
    rw [KeplerOrbit.toConic_param, KeplerOrbit.param_def, KeplerOrbit.periapsis_def]; ring
  have hpos_plus (o : KeplerOrbit) (om : ℝ) :
      truePos o.toConic om =
        nodalRadiusPlus o.periapsis o.e om •
          (Real.cos om • mathcalP o + Real.sin om • mathcalQ o) := by
    rw [truePos_def, trueX_def, trueY_def, trueRadius_def, hparam o, KeplerOrbit.toConic_e,
      KeplerOrbit.toConic_incl, KeplerOrbit.toConic_node, KeplerOrbit.toConic_argPeri,
      ← mathcalP_def, ← mathcalQ_def, nodalRadiusPlus_def, smul_add, smul_smul, smul_smul]
  have hpos_minus (o : KeplerOrbit) (om : ℝ) :
      truePos o.toConic (om + Real.pi) =
        (-nodalRadiusMinus o.periapsis o.e om) •
          (Real.cos om • mathcalP o + Real.sin om • mathcalQ o) := by
    rw [truePos_def, trueX_def, trueY_def, trueRadius_def, hparam o, KeplerOrbit.toConic_e,
      KeplerOrbit.toConic_incl, KeplerOrbit.toConic_node, KeplerOrbit.toConic_argPeri,
      ← mathcalP_def, ← mathcalQ_def, Real.cos_add_pi, Real.sin_add_pi, nodalRadiusMinus_def,
      smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hnode' : Real.cos ωMut₂ • mathcalP o₂ + Real.sin ωMut₂ • mathcalQ o₂ = uNode := by
    rw [mathcalP_def, mathcalQ_def, ← mathfrakP_def, ← mathfrakQ_def]
    exact hnode.symm
  refine ⟨?_, ?_⟩
  · rw [trueDist_def, hpos_plus o₁ ωMut₁, hpos_plus o₂ ωMut₂, hnode', ← sub_smul, norm_smul,
      Real.norm_eq_abs, huNorm, mul_one, dnodPlus_def, abs_sub_comm]
  · rw [trueDist_def, hpos_minus o₁ ωMut₁, hpos_minus o₂ ωMut₂, hnode', ← sub_smul, norm_smul,
      Real.norm_eq_abs, huNorm, mul_one, dnodMinus_def]
    congr 1; ring

/-- Fundamental 3D nodal bound `d_min ≤ δ_nod`: for any two elliptic orbits `o₁, o₂` and mutual
node angles `(ωMut₁, ωMut₂)` along their shared line of nodes, the MOID `keplerDmin o₁ o₂` never
exceeds the minimal nodal distance `deltaNod`. -/
theorem keplerDmin_le_deltaNod {o₁ o₂ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (ho₂ : o₂.IsElliptic) {ωMut₁ ωMut₂ : ℝ}
    (hnode : Real.cos ωMut₁ • mathcalP o₁ + Real.sin ωMut₁ • mathcalQ o₁ =
      Real.cos ωMut₂ • mathfrakP o₂ + Real.sin ωMut₂ • mathfrakQ o₂) :
    keplerDmin o₁ o₂ ≤ deltaNod o₁.periapsis o₁.e ωMut₁ o₂.periapsis o₂.e ωMut₂ := by
  obtain ⟨hp, hm⟩ := trueDist_eq_abs_dnod_of_mutualNodes o₁ o₂ hnode
  rw [deltaNod_def, le_min_iff, ← hp, ← hm]
  exact ⟨keplerDmin_le_trueDist ho₁ ho₂ ωMut₁ ωMut₂,
    keplerDmin_le_trueDist ho₁ ho₂ (ωMut₁ + Real.pi) (ωMut₂ + Real.pi)⟩

/-- Mutual-argument-of-pericenter form of `keplerDmin_le_deltaNod`, where the ascending node lies
at true anomaly `-ωMut₁` on `o₁` and `-ωMut₂` on `o₂`. -/
theorem keplerDmin_le_deltaNod_of_mutualArgPeri {o₁ o₂ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (ho₂ : o₂.IsElliptic) {ωMut₁ ωMut₂ : ℝ}
    (hnode : Real.cos ωMut₁ • mathcalP o₁ - Real.sin ωMut₁ • mathcalQ o₁ =
      Real.cos ωMut₂ • mathfrakP o₂ - Real.sin ωMut₂ • mathfrakQ o₂) :
    keplerDmin o₁ o₂ ≤ deltaNod o₁.periapsis o₁.e ωMut₁ o₂.periapsis o₂.e ωMut₂ := by
  have hnode_neg : Real.cos (-ωMut₁) • mathcalP o₁ + Real.sin (-ωMut₁) • mathcalQ o₁ =
      Real.cos (-ωMut₂) • mathfrakP o₂ + Real.sin (-ωMut₂) • mathfrakQ o₂ := by
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using hnode
  simpa [deltaNod_def, dnodPlus_def, dnodMinus_def, nodalRadiusPlus_def, nodalRadiusMinus_def,
    Real.cos_neg] using keplerDmin_le_deltaNod ho₁ ho₂ hnode_neg

end Papers.arxiv_2305_13900

end

end
