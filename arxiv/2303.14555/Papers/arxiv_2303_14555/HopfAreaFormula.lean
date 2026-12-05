module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14555.GirardExcess
public import Papers.arxiv_2303_14555.SphericalPolygon

import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Hopf Fibration Area Formula, Horizontal Lift, Gauge Invariance, and Pole Triangulation

This file formalizes the general prequantum spanning-lift area formula on `(S², σ)`, the
branch-cut-free continuous group homomorphism `Circle → AddCircle (4π)` sending `u ↦ 2 arg(u)`,
the vertex-based spherical polygon area formula via the Hopf fibration, explicit vertex-gauge
invariance modulo `4π`, the global `choiceOfLift` specialization, the horizontal-lift holonomy
corollary, the recovery of the pole-triangulation Girard spherical excess sum, and concrete area
benchmarks on the positive octant and collapsed digons, following Albert Chern and Sadashige
Ishida, *Area formula for spherical polygons via prequantization* (`arXiv:2303.14555`). All
proofs rely exclusively on standard Lean axioms.

## Main declarations

- **General prequantum spanning-lift area formula**:
  `IsPrequantumBundle.signedArea_eq_pathIntegral_of_spanningLift`.
- **Branch-cut-free doubled argument modulo `4π`**:
  `doubleArgModFourPi`, `doubleArgModFourPi_def`, `doubleArgModFourPi_one`,
  `doubleArgModFourPi_exp`, `doubleArgModFourPi_mul`, `doubleArgModFourPi_inv`,
  `continuous_doubleArgModFourPi`.
- **Hopf polygon area formula, vertex-gauge invariance, and global lift specialization**:
  `SphericalPolygon.signedArea_eq_sum_two_mul_arg_dihedral`,
  `SphericalPolygon.signedArea_eq_sum_doubleArgModFourPi`,
  `SphericalPolygon.sum_doubleArgModFourPi_smul_eq`,
  `SphericalPolygon.signedArea_eq_sum_choiceOfLift`.
- **Inductive horizontal lift and single-argument holonomy formula**:
  `SphericalPolygon.horizontalLiftStep`, `SphericalPolygon.horizontalLiftStep_zero`,
  `SphericalPolygon.horizontalLiftStep_succ`, `SphericalPolygon.hopfMap_horizontalLiftStep`,
  `SphericalPolygon.hopfMap_horizontalLiftStep_len`,
  `SphericalPolygon.signedArea_eq_two_mul_arg_horizontalLift`,
  `SphericalPolygon.fiberRatio_horizontalLiftStep_indep`.
- **Pole-triangulation recovery and concrete polygon benchmarks**:
  `SphericalPolygon.signedArea_eq_sum_poleLift_three_dihedral`,
  `SphericalPolygon.signedArea_eq_sum_girardUnsignedArea`,
  `hopfMap_dihedralSphere_sphereK_self`, `octantPolygon`, `octantPolygon_vertex`,
  `signedArea_octantPolygon`, `collapsedDigon`, `collapsedDigon_vertex`,
  `signedArea_collapsedDigon`.

## Source correspondence

- General prequantum loop area formula (`\label{eq:area_via_prequantum_bundle}`,
  `main.tex:380–385`, `arXiv:2303.14555`):
  `IsPrequantumBundle.signedArea_eq_pathIntegral_of_spanningLift`.
- Area formula via the Hopf fibration (`\label{th:area_formula}`,
  `main.tex:667–680`, `arXiv:2303.14555`):
  `SphericalPolygon.signedArea_eq_sum_two_mul_arg_dihedral`,
  `SphericalPolygon.signedArea_eq_sum_doubleArgModFourPi`.
- Global piecewise lift specialization (`\label{eq:ChoiceOfLift}`, `main.tex:685–695`,
  `arXiv:2303.14555`): `SphericalPolygon.signedArea_eq_sum_choiceOfLift`.
- Horizontal-lift area formula (`\label{cor:horizontal_lift_area_formula}`, `main.tex:702–718`,
  `arXiv:2303.14555`): `SphericalPolygon.horizontalLiftStep`,
  `SphericalPolygon.signedArea_eq_two_mul_arg_horizontalLift`,
  `SphericalPolygon.fiberRatio_horizontalLiftStep_indep`.
- Continuity of `2 arg` modulo `4π` and vertex-gauge invariance (`main.tex:720–726`,
  `arXiv:2303.14555`): `doubleArgModFourPi`, `doubleArgModFourPi_mul`,
  `continuous_doubleArgModFourPi`, `SphericalPolygon.sum_doubleArgModFourPi_smul_eq`.
- Pole-triangulation spherical excess sum (`\label{eq:gauss_bonnet}`, `main.tex:973–993`,
  `arXiv:2303.14555`): `SphericalPolygon.signedArea_eq_sum_poleLift_three_dihedral`,
  `SphericalPolygon.signedArea_eq_sum_girardUnsignedArea`.
- Degenerate zero-length edge and positive-octant checks (`main.tex:319, 340`,
  `arXiv:2303.14555`): `octantPolygon`, `signedArea_octantPolygon`, `collapsedDigon`,
  `signedArea_collapsedDigon`.

## Formalization Notes

- **Reference fiber basepoint in the pole-triangulation lift (`main.tex:991`,
  `arXiv:2303.14555`)**: To recover `\label{eq:gauss_bonnet}` from the Hopf fibration,
  `main.tex:991` writes the vertex lift in shorthand as `q_i := Dihedral(Z, p_i)`. Because the
  basepoint of `hopfMap` is `hopfMap 1 = sphereI`, `Dihedral(Z, p_i)` alone need not project to
  `p_i` when `Z ≠ sphereI`; for instance, at `Z = p_i = sphereK` one has
  `hopfMap (Dihedral(sphereK, sphereK)) = hopfMap 1 = sphereI ≠ sphereK`
  (`hopfMap_dihedralSphere_sphereK_self`). Right-multiplying by any reference lift
  `q_Z ∈ π⁻¹(Z)` yields `q_i = Dihedral(Z, p_i) * q_Z ∈ π⁻¹(p_i)` for arbitrary `Z ∈ S²`
  (`SphericalPolygon.signedArea_eq_sum_poleLift_three_dihedral`), reducing to
  `Dihedral(sphereI, p_i)` when `Z = sphereI` and `q_Z = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Quaternion Set TauCeti TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] finrank_real_complex_fact'
  Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### 1. General prequantum spanning-lift area formula -/

section PrequantumArea

/-- **General prequantum spanning-lift area formula** (`\label{eq:area_via_prequantum_bundle}`,
`arXiv:2303.14555`): for any prequantum circle bundle `π : (Q, α) → (S², σ)` over the unit sphere,
any oriented spherical polygon `Γ`, any `C²` spanning disk `S : D² → S²` of `Γ`, and any `C²`
disk lift `Stilde : D² → Q` satisfying `π ∘ Stilde = S`, the signed area `Γ.signedArea` equals the
boundary line integral `∮_{∂Stilde} α` modulo `4π`. -/
theorem IsPrequantumBundle.signedArea_eq_pathIntegral_of_spanningLift
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    [TopologicalSpace Q] [ChartedSpace HQ Q] {IQ : ModelWithCorners ℝ EQ HQ}
    [IsManifold IQ ∞ Q] {act : MulAction Circle Q} {π : Q → S²}
    {α : SmoothForm IQ Q ℝ 1}
    (h : IsPrequantumBundle IQ (𝓡 2) act π α TauCeti.sphereAreaForm)
    {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    {S : Metric.closedBall (0 : ℂ) 1 → S²} (hS : Γ.IsSpanningSurface S)
    {Stilde : Metric.closedBall (0 : ℂ) 1 → Q} (hStilde : ContMDiff (𝓡∂ 2) IQ 2 Stilde)
    (hlift : ∀ z, π (Stilde z) = S z) :
    Γ.signedArea =
      ((TauCeti.pathIntegral α.1 (Stilde ∘ unitDiskBoundaryLoop) 0 (2 * Real.pi) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  rw [Γ.signedArea_eq hS, h.lifted_greens_theorem hStilde hlift]

end PrequantumArea

/-! ### 2. Branch-cut-free doubled argument homomorphism `Circle → AddCircle (4π)` -/

section DoubleArgModFourPi

private lemma coe_addCircle_four_pi_eq_of_sub_eq_int_mul {x y : ℝ} {k : ℤ}
    (h : x - y = k * (4 * Real.pi)) :
    (x : AddCircle (4 * Real.pi)) = (y : AddCircle (4 * Real.pi)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, Int.cast_neg, neg_add_eq_sub]
  linarith

/-- Doubled principal complex argument `u ↦ (2 * arg u : AddCircle (4π))` from `Circle` into
`AddCircle (4 * Real.pi)`, eliminating the `±π` branch-cut jump of `Complex.arg` modulo `4π`
(`arXiv:2303.14555`). -/
def doubleArgModFourPi (u : Circle) : AddCircle (4 * Real.pi) :=
  ((2 * Complex.arg (u : ℂ) : ℝ) : AddCircle (4 * Real.pi))

/-- Unfolding identity for `doubleArgModFourPi` (`arXiv:2303.14555`). -/
theorem doubleArgModFourPi_def (u : Circle) :
    doubleArgModFourPi u = ((2 * Complex.arg (u : ℂ) : ℝ) : AddCircle (4 * Real.pi)) := (rfl)

/-- `doubleArgModFourPi` maps `1 : Circle` to `0 : AddCircle (4 * Real.pi)`
(`arXiv:2303.14555`). -/
@[simp]
theorem doubleArgModFourPi_one : doubleArgModFourPi 1 = 0 := by
  rw [doubleArgModFourPi_def, Circle.coe_one, Complex.arg_one, mul_zero, QuotientAddGroup.mk_zero]

/-- On `Circle.exp θ`, `doubleArgModFourPi` evaluates to `(2 * θ : AddCircle (4 * Real.pi))` for
every `θ : ℝ` without branch-cut restriction (`arXiv:2303.14555`). -/
@[simp]
theorem doubleArgModFourPi_exp (θ : ℝ) :
    doubleArgModFourPi (Circle.exp θ) = ((2 * θ : ℝ) : AddCircle (4 * Real.pi)) := by
  rw [doubleArgModFourPi_def]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp θ))
  exact coe_addCircle_four_pi_eq_of_sub_eq_int_mul (k := k) (by linarith)

/-- `doubleArgModFourPi` converts multiplication in `Circle` into addition in
`AddCircle (4 * Real.pi)` (`arXiv:2303.14555`). -/
theorem doubleArgModFourPi_mul (u v : Circle) :
    doubleArgModFourPi (u * v) = doubleArgModFourPi u + doubleArgModFourPi v := by
  conv_lhs => rw [← Circle.exp_arg u, ← Circle.exp_arg v, ← Circle.exp_add]
  rw [doubleArgModFourPi_exp, mul_add, QuotientAddGroup.mk_add, ← doubleArgModFourPi_def,
    ← doubleArgModFourPi_def]

/-- `doubleArgModFourPi` converts inversion in `Circle` into negation in
`AddCircle (4 * Real.pi)` (`arXiv:2303.14555`). -/
@[simp]
theorem doubleArgModFourPi_inv (u : Circle) :
    doubleArgModFourPi u⁻¹ = -doubleArgModFourPi u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← doubleArgModFourPi_mul, inv_mul_cancel, doubleArgModFourPi_one]

/-- `doubleArgModFourPi : Circle → AddCircle (4 * Real.pi)` is globally continuous across the
branch cut `u = -1` (`arXiv:2303.14555`). -/
theorem continuous_doubleArgModFourPi : Continuous doubleArgModFourPi := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let rel : Circle → ℂ := fun u ↦ ((u₀⁻¹ * u : Circle) : ℂ)
  have hrel_cont : Continuous rel :=
    continuous_subtype_val.comp (continuous_const.mul continuous_id)
  have hrel_u₀ : rel u₀ ∈ Complex.slitPlane := by
    dsimp only [rel]
    rw [inv_mul_cancel, Circle.coe_one]
    exact Complex.one_mem_slitPlane
  have harg_at : ContinuousAt (fun u : Circle ↦ Complex.arg (rel u)) u₀ :=
    (Complex.continuousAt_arg hrel_u₀).comp hrel_cont.continuousAt
  have hreal_at : ContinuousAt
      (fun u : Circle ↦ 2 * Complex.arg (u₀ : ℂ) + 2 * Complex.arg (rel u)) u₀ :=
    continuousAt_const.add (continuousAt_const.mul harg_at)
  have hquot_cont : Continuous (fun r : ℝ ↦ (r : AddCircle (4 * Real.pi))) :=
    continuous_quot_mk
  have heq : doubleArgModFourPi = fun u : Circle ↦
      ((2 * Complex.arg (u₀ : ℂ) + 2 * Complex.arg (rel u) : ℝ) : AddCircle (4 * Real.pi)) := by
    funext u
    calc doubleArgModFourPi u
        = doubleArgModFourPi (u₀ * (u₀⁻¹ * u)) := by rw [mul_inv_cancel_left]
      _ = doubleArgModFourPi u₀ + doubleArgModFourPi (u₀⁻¹ * u) :=
          doubleArgModFourPi_mul u₀ (u₀⁻¹ * u)
      _ = ((2 * Complex.arg (u₀ : ℂ) + 2 * Complex.arg (rel u) : ℝ) :
            AddCircle (4 * Real.pi)) := by
          rw [doubleArgModFourPi_def, doubleArgModFourPi_def, ← QuotientAddGroup.mk_add]
  rw [heq]
  exact hquot_cont.continuousAt.comp hreal_at

end DoubleArgModFourPi

/-! ### 3. Hopf polygon area formula, vertex-gauge invariance, and global lift -/

section HopfPolygonArea

private lemma fiberRatio_congr {q₁ q₂ q₁' q₂' : S³} (h₁ : q₁ = q₁') (h₂ : q₂ = q₂')
    (hp : hopfMap q₁ = hopfMap q₂) (hp' : hopfMap q₁' = hopfMap q₂') :
    fiberRatio q₁ q₂ hp = fiberRatio q₁' q₂' hp' := by
  subst h₁; subst h₂; rfl

private lemma dihedralSphere_congr {p₁ p₂ p₁' p₂' : S²} (h₁ : p₁ = p₁') (h₂ : p₂ = p₂')
    (hp : p₁ ≠ -p₂) (hp' : p₁' ≠ -p₂') :
    dihedralSphere p₁ p₂ hp = dihedralSphere p₁' p₂' hp' := by
  subst h₁; subst h₂; rfl

private lemma fiberRatio_smul_smul {x y : S³} (hx : hopfMap x = hopfMap y) (u v : Circle)
    (hxy : hopfMap (hopfCircleAction.smul u x) = hopfMap (hopfCircleAction.smul v y) :=
      (hopfMap_smul u x).trans (hx.trans (hopfMap_smul v y).symm)) :
    fiberRatio (hopfCircleAction.smul u x) (hopfCircleAction.smul v y) hxy =
      v * fiberRatio x y hx * u⁻¹ := by
  have hmul_smul : ∀ (a b : Circle) (q : S³),
      hopfCircleAction.smul (a * b) q = hopfCircleAction.smul a (hopfCircleAction.smul b q) :=
    hopfCircleAction.mul_smul
  apply hopfCircleAction_smul_injective (hopfCircleAction.smul u x)
  dsimp only
  rw [hopfCircleAction_smul_fiberRatio hxy, ← hmul_smul, inv_mul_cancel_right, hmul_smul,
    hopfCircleAction_smul_fiberRatio hx]

private lemma coe_two_mul_sum_arg_eq_sum_doubleArgModFourPi {ι : Type*} (s : Finset ι)
    (f : ι → Circle) :
    ((2 * ∑ i ∈ s, Complex.arg (f i : ℂ) : ℝ) : AddCircle (4 * Real.pi)) =
      ∑ i ∈ s, doubleArgModFourPi (f i) := by
  rw [Finset.mul_sum]
  exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (4 * Real.pi)))
    (fun i ↦ 2 * Complex.arg (f i : ℂ)) s

/-- **Area formula via the Hopf fibration** (`\label{th:area_formula}`, `arXiv:2303.14555`): for
any oriented spherical polygon `Γ` on `S²`
and any choice of vertex lifts `q : Fin n → S³` with `hopfMap (q i) = Γ.vertex i`,
`Area(Γ) = 2 ∑ᵢ arg(q_{i+1}̄ Dihedral(pᵢ, p_{i+1}) qᵢ) mod 4π`. -/
theorem SphericalPolygon.signedArea_eq_sum_two_mul_arg_dihedral {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) (q : Fin n → S³) (hq : ∀ i : Fin n, hopfMap (q i) = Γ.vertex i) :
    Γ.signedArea =
      ((2 * ∑ i : Fin n, Complex.arg (fiberRatio
          (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i)
          (q (finRotate n i))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans
            (hq (finRotate n i)).symm) : ℂ) : ℝ) : AddCircle (4 * Real.pi)) := by
  let hf : ∀ i : Fin n,
      hopfMap (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i) =
        hopfMap (q (finRotate n i)) :=
    fun i ↦ (hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans (hq (finRotate n i)).symm
  let uRatio : Fin n → Circle := fun i ↦
    fiberRatio (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i)
      (q (finRotate n i)) (hf i)
  let θ : Fin n → ℝ := fun i ↦ Complex.arg (uRatio i : ℂ)
  let hArc : Fin n → ℝ → S³ := fun i u ↦
    horizontalLiftArc (Γ.vertex i) (Γ.vertex (finRotate n i)) (q i) (smoothStep u)
  let uGauge : Fin n → ℝ → Circle := fun i u ↦ Circle.exp (smoothStep u * θ i)
  let segLift : Fin n → ℝ → S³ := fun i u ↦ hopfCircleAction.smul (uGauge i u) (hArc i u)
  have hstep_diff : ContDiff ℝ ∞ smoothStep := contDiff_smoothStep (by simp)
  have hhArc_diff : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (hArc i) := fun i ↦
    (contMDiff_horizontalLiftArc _ _ _).comp hstep_diff.contMDiff
  have huGauge_diff : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (uGauge i) := fun i ↦
    contMDiff_circleExp.comp (hstep_diff.mul contDiff_const).contMDiff
  have hseg_diff : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (segLift i) := fun i ↦
    isSmoothPrincipalCircleBundle_hopfMap.contMDiff_smul_comp (huGauge_diff i) (hhArc_diff i)
  have hv0 : ∀ (i : Fin n) (u : ℝ), u ≤ 1 / 4 → segLift i u = q i := fun i u hu ↦ by
    dsimp only [segLift, uGauge, hArc]
    rw [smoothStep_of_le hu, zero_mul, Circle.exp_zero, horizontalLiftArc_zero]
    exact hopfCircleAction.one_smul (q i)
  have hv1 : ∀ (i : Fin n) (u : ℝ), 3 / 4 ≤ u → segLift i u = q (finRotate n i) := fun i u hu ↦ by
    dsimp only [segLift, uGauge, hArc, θ]
    rw [smoothStep_of_ge hu, one_mul, Circle.exp_arg, horizontalLiftArc_one (Γ.ne_neg_next i)]
    exact hopfCircleAction_smul_fiberRatio (hf i)
  have hseg_proj : ∀ (i : Fin n) (u : ℝ), hopfMap (segLift i u) = polygonEdgeSeg Γ i u :=
    fun i u ↦ by
      dsimp only [segLift, hArc]
      rw [hopfMap_smul, hopfMap_horizontalLiftArc (hq i), ← polygonEdgeSeg_def]
  let Ctilde : ℝ → S³ := periodicSmoothChain segLift
  have hC_diff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde :=
    (contMDiff_periodicSmoothChain hseg_diff hv0 hv1).of_le (by simp)
  have hC_closed : Ctilde (2 * Real.pi) = Ctilde 0 := by
    simpa only [zero_add] using periodic_periodicSmoothChain segLift 0
  have hC_lift : ∀ t : ℝ, hopfMap (Ctilde t) = Γ.polygonLoop t := fun t ↦ by
    dsimp only [Ctilde]
    rw [periodicSmoothChain_def, hseg_proj, ← periodicSmoothChain_def (polygonEdgeSeg Γ) t,
      ← SphericalPolygon.polygonLoop_def]
  have hseg_int : ∀ i : Fin n, TauCeti.pathIntegral hopfOneForm.1 (segLift i) 0 1 = 2 * θ i := by
    intro i
    have hstep1 : ContDiff ℝ 1 smoothStep := hstep_diff.of_le (by simp)
    have hsmul := pathIntegral_hopfOneForm_smul ((huGauge_diff i).of_le (by simp))
      ((hhArc_diff i).of_le (by simp)) 0 1
    have hint_h : TauCeti.pathIntegral hopfOneForm.1 (hArc i) 0 1 = 0 := by
      have hcomp := TauCeti.pathIntegral_comp (hopfOneForm.isSmoothForm.of_le zero_le)
        (contMDiff_horizontalLiftArc (Γ.vertex i) (Γ.vertex (finRotate n i)) (q i) (k := 1))
        (σ := smoothStep) (σ' := deriv smoothStep)
        (fun t _ ↦ (hstep1.differentiable one_ne_zero t).hasDerivAt)
        hstep1.continuous_deriv_one.continuousOn (a := 0) (b := 1)
      exact hcomp.trans (pathIntegral_hopfOneForm_horizontalLiftArc (hq i) _ _)
    have hint_u : TauCeti.pathIntegral TauCeti.circleAngularForm (uGauge i) 0 1 = θ i := by
      let σ : ℝ → ℝ := fun u ↦ smoothStep u * θ i
      have hσ : ContDiff ℝ 1 σ := hstep1.mul contDiff_const
      have hcomp := TauCeti.pathIntegral_comp
        (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le)
        (contMDiff_circleExp (m := 1)) (σ := σ) (σ' := deriv σ)
        (fun t _ ↦ (hσ.differentiable one_ne_zero t).hasDerivAt)
        hσ.continuous_deriv_one.continuousOn (a := 0) (b := 1)
      have hσ0 : σ 0 = 0 := by dsimp only [σ]; rw [smoothStep_zero, zero_mul]
      have hσ1 : σ 1 = θ i := by dsimp only [σ]; rw [smoothStep_one, one_mul]
      rw [show uGauge i = Circle.exp ∘ σ from rfl, hcomp, hσ0, hσ1,
        TauCeti.pathIntegral_circleAngularForm_circleExp, sub_zero]
    dsimp only [segLift]
    rw [hsmul, hint_h, hint_u, zero_add]
  rw [Γ.signedArea_eq_pathIntegral_hopfOneForm hC_diff hC_closed hC_lift]
  congr 1
  rw [show Ctilde = periodicSmoothChain segLift from rfl,
    pathIntegral_periodicSmoothChain_two_pi hseg_diff hv0 hv1 hopfOneForm,
    Finset.sum_congr rfl fun i _ ↦ hseg_int i, ← Finset.mul_sum]

/-- Branch-cut-free formulation of the Hopf area formula in `AddCircle (4 * Real.pi)` via
`doubleArgModFourPi` (`\label{eq:FinalAreaFormula}`, `arXiv:2303.14555`). -/
theorem SphericalPolygon.signedArea_eq_sum_doubleArgModFourPi {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) (q : Fin n → S³) (hq : ∀ i : Fin n, hopfMap (q i) = Γ.vertex i) :
    Γ.signedArea =
      ∑ i : Fin n, doubleArgModFourPi (fiberRatio
        (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i)
        (q (finRotate n i))
        ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans
          (hq (finRotate n i)).symm)) := by
  rw [Γ.signedArea_eq_sum_two_mul_arg_dihedral q hq, coe_two_mul_sum_arg_eq_sum_doubleArgModFourPi]

/-- **Algebraic vertex-gauge invariance** (`arXiv:2303.14555`): rotating each vertex lift `q i` by
an arbitrary `Circle` phase `g i` leaves `∑ᵢ doubleArgModFourPi (fiberRatio ...)` invariant by
telescoping cancellation along `finRotate n`, without appealing to surface integrals. -/
theorem SphericalPolygon.sum_doubleArgModFourPi_smul_eq {n : ℕ} (Γ : SphericalPolygon n)
    (q : Fin n → S³) (hq : ∀ i : Fin n, hopfMap (q i) = Γ.vertex i) (g : Fin n → Circle) :
    ∑ i : Fin n, doubleArgModFourPi (fiberRatio
        (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) *
          hopfCircleAction.smul (g i) (q i))
        (hopfCircleAction.smul (g (finRotate n i)) (q (finRotate n i)))
        ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i)
          ((hopfMap_smul (g i) (q i)).trans (hq i))).trans
          ((hopfMap_smul (g (finRotate n i)) (q (finRotate n i))).trans
            (hq (finRotate n i))).symm)) =
      ∑ i : Fin n, doubleArgModFourPi (fiberRatio
        (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i)
        (q (finRotate n i))
        ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans
          (hq (finRotate n i)).symm)) := by
  have hbase : ∀ i : Fin n,
      hopfMap (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i) =
        hopfMap (q (finRotate n i)) :=
    fun i ↦ (hopfMap_dihedralSphere_mul (Γ.ne_neg_next i) (hq i)).trans (hq (finRotate n i)).symm
  let z : Fin n → Circle := fun i ↦
    fiberRatio (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) * q i)
      (q (finRotate n i)) (hbase i)
  have hterm : ∀ i : Fin n,
      doubleArgModFourPi (fiberRatio
          (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) *
            hopfCircleAction.smul (g i) (q i))
          (hopfCircleAction.smul (g (finRotate n i)) (q (finRotate n i)))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i)
            ((hopfMap_smul (g i) (q i)).trans (hq i))).trans
            ((hopfMap_smul (g (finRotate n i)) (q (finRotate n i))).trans
              (hq (finRotate n i))).symm)) =
        (doubleArgModFourPi (g (finRotate n i)) - doubleArgModFourPi (g i)) +
          doubleArgModFourPi (z i) := fun i ↦ by
    have hmul := mul_hopfCircleAction_smul
      (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i)) (q i) (g i)
    have hsmul_eq := (hopfMap_smul (g i) _).trans
      ((hbase i).trans (hopfMap_smul (g (finRotate n i)) (q (finRotate n i))).symm)
    have hprf : hopfMap
        (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) *
          hopfCircleAction.smul (g i) (q i)) =
        hopfMap (hopfCircleAction.smul (g (finRotate n i)) (q (finRotate n i))) :=
      (hopfMap_dihedralSphere_mul (Γ.ne_neg_next i)
        ((hopfMap_smul (g i) (q i)).trans (hq i))).trans
        ((hopfMap_smul (g (finRotate n i)) (q (finRotate n i))).trans
          (hq (finRotate n i))).symm
    have hfr : fiberRatio
        (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) *
          hopfCircleAction.smul (g i) (q i))
        (hopfCircleAction.smul (g (finRotate n i)) (q (finRotate n i))) hprf =
        g (finRotate n i) * z i * (g i)⁻¹ :=
      (fiberRatio_congr hmul rfl hprf hsmul_eq).trans
        (fiberRatio_smul_smul (hbase i) (g i) (g (finRotate n i)) hsmul_eq)
    rw [hfr, doubleArgModFourPi_mul, doubleArgModFourPi_mul, doubleArgModFourPi_inv]
    abel
  have hcancel :
      ∑ i : Fin n, (doubleArgModFourPi (g (finRotate n i)) - doubleArgModFourPi (g i)) = 0 := by
    rw [Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate n) (fun i ↦ doubleArgModFourPi (g i)), sub_self]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, hcancel, zero_add]

/-- **Global `choiceOfLift` area formula** (`\label{eq:ChoiceOfLift}`, `arXiv:2303.14555`):
evaluating the Hopf area formula on the canonical global vertex lifts `qᵢ = choiceOfLift pᵢ`
computes `Γ.signedArea` directly from the vertex coordinates of `Γ`. -/
theorem SphericalPolygon.signedArea_eq_sum_choiceOfLift {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) :
    Γ.signedArea =
      ((2 * ∑ i : Fin n, Complex.arg (fiberRatio
          (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) *
            choiceOfLift (Γ.vertex i))
          (choiceOfLift (Γ.vertex (finRotate n i)))
          ((hopfMap_dihedralSphere_mul (Γ.ne_neg_next i)
            (hopfMap_choiceOfLift (Γ.vertex i))).trans
            (hopfMap_choiceOfLift (Γ.vertex (finRotate n i))).symm) : ℂ) : ℝ) :
        AddCircle (4 * Real.pi)) :=
  Γ.signedArea_eq_sum_two_mul_arg_dihedral (fun i ↦ choiceOfLift (Γ.vertex i))
    fun i ↦ hopfMap_choiceOfLift (Γ.vertex i)

end HopfPolygonArea

/-! ### 4. Inductive horizontal lift and single-argument holonomy formula -/

section HorizontalLiftFormula

private lemma finRotate_pow_nat_apply_zero (n : ℕ) [NeZero n] (k : ℕ) :
    ((finRotate n ^ k) (0 : Fin n) : Fin n).val = k % n := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
      by_cases hlast : (finRotate (m + 1) ^ k) (0 : Fin (m + 1)) = Fin.last m
      · have hk : k % (m + 1) = m := by simpa [hlast] using ih.symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ← Nat.mod_add_mod, hk, Nat.mod_self]
      · have hk_ne : k % (m + 1) ≠ m := fun h ↦ hlast (Fin.ext (ih.trans h))
        have hk_lt : k % (m + 1) < m :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos m))) hk_ne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, ih, ← Nat.mod_add_mod,
          Nat.mod_eq_of_lt (Nat.succ_lt_succ hk_lt)]

private lemma finRotate_pow_val_apply_zero (n : ℕ) [NeZero n] (i : Fin n) :
    (finRotate n ^ (i : ℕ)) (0 : Fin n) = i :=
  Fin.ext ((finRotate_pow_nat_apply_zero n i).trans (Nat.mod_eq_of_lt i.isLt))

private lemma finRotate_pow_self_apply_zero (n : ℕ) [NeZero n] :
    (finRotate n ^ n) (0 : Fin n) = 0 :=
  Fin.ext ((finRotate_pow_nat_apply_zero n n).trans (Nat.mod_self n))

/-- Inductive discrete horizontal transport `q_{k+1} = Dihedral(p_k, p_{k+1}) * q_k` in `S³`
along the edges of an oriented spherical polygon `Γ` starting from `q₀` (`arXiv:2303.14555`). -/
def SphericalPolygon.horizontalLiftStep {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (q₀ : S³) : ℕ → S³
  | 0 => q₀
  | k + 1 =>
    dihedralSphere (Γ.vertex ((finRotate n ^ k) 0))
      (Γ.vertex (finRotate n ((finRotate n ^ k) 0)))
      (Γ.ne_neg_next ((finRotate n ^ k) 0)) *
      Γ.horizontalLiftStep q₀ k

/-- Initial value `Γ.horizontalLiftStep q₀ 0 = q₀` (`arXiv:2303.14555`). -/
@[simp]
theorem SphericalPolygon.horizontalLiftStep_zero {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (q₀ : S³) : Γ.horizontalLiftStep q₀ 0 = q₀ := (rfl)

/-- Step recurrence for `SphericalPolygon.horizontalLiftStep` (`arXiv:2303.14555`). -/
@[simp]
theorem SphericalPolygon.horizontalLiftStep_succ {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (q₀ : S³) (k : ℕ) :
    Γ.horizontalLiftStep q₀ (k + 1) =
      dihedralSphere (Γ.vertex ((finRotate n ^ k) 0))
        (Γ.vertex (finRotate n ((finRotate n ^ k) 0)))
        (Γ.ne_neg_next ((finRotate n ^ k) 0)) *
        Γ.horizontalLiftStep q₀ k := (rfl)

/-- For any `q₀ ∈ π⁻¹(p₀)` and step `k : ℕ`, `Γ.horizontalLiftStep q₀ k` projects under `hopfMap`
to `Γ.vertex ((finRotate n ^ k) 0)` (`arXiv:2303.14555`). -/
theorem SphericalPolygon.hopfMap_horizontalLiftStep {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    {q₀ : S³} (hq₀ : hopfMap q₀ = Γ.vertex 0) (k : ℕ) :
    hopfMap (Γ.horizontalLiftStep q₀ k) = Γ.vertex ((finRotate n ^ k) 0) := by
  induction k with
  | zero => simpa using hq₀
  | succ k ih =>
    rw [Γ.horizontalLiftStep_succ, hopfMap_dihedralSphere_mul _ ih, pow_succ',
      Equiv.Perm.mul_apply]

/-- After `n` horizontal transport steps around an `n`-gon `Γ`, `Γ.horizontalLiftStep q₀ n`
returns to the initial Hopf fiber `π⁻¹(p₀)` (`arXiv:2303.14555`). -/
theorem SphericalPolygon.hopfMap_horizontalLiftStep_len {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    {q₀ : S³} (hq₀ : hopfMap q₀ = Γ.vertex 0) :
    hopfMap (Γ.horizontalLiftStep q₀ n) = Γ.vertex 0 := by
  rw [Γ.hopfMap_horizontalLiftStep hq₀ n, finRotate_pow_self_apply_zero]

private lemma horizontalLiftStep_smul {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (u : Circle) (q₀ : S³) (k : ℕ) :
    Γ.horizontalLiftStep (hopfCircleAction.smul u q₀) k =
      hopfCircleAction.smul u (Γ.horizontalLiftStep q₀ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Γ.horizontalLiftStep_succ, ih, mul_hopfCircleAction_smul, ← Γ.horizontalLiftStep_succ]

/-- **Area formula by the horizontal lift** (`\label{cor:horizontal_lift_area_formula}`,
`arXiv:2303.14555`): for any initial lift `q₀ ∈ π⁻¹(p₀)`, horizontal transport around all `n`
edges concentrates the entire signed area into the closing holonomy
`Area(Γ) = 2 arg(q₀̄ q_n) mod 4π`. -/
theorem SphericalPolygon.signedArea_eq_two_mul_arg_horizontalLift {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {q₀ : S³} (hq₀ : hopfMap q₀ = Γ.vertex 0)
    (hf : hopfMap (Γ.horizontalLiftStep q₀ n) = hopfMap q₀ :=
      (Γ.hopfMap_horizontalLiftStep_len hq₀).trans hq₀.symm) :
    Γ.signedArea =
      ((2 * Complex.arg (fiberRatio (Γ.horizontalLiftStep q₀ n) q₀ hf : ℂ) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · let q : Fin (m + 1) → S³ := fun i ↦ Γ.horizontalLiftStep q₀ (i : ℕ)
    have hq : ∀ i : Fin (m + 1), hopfMap (q i) = Γ.vertex i := fun i ↦ by
      dsimp only [q]
      rw [Γ.hopfMap_horizontalLiftStep hq₀ (i : ℕ), finRotate_pow_val_apply_zero]
    rw [Γ.signedArea_eq_sum_two_mul_arg_dihedral q hq]
    congr 2
    rw [Finset.sum_eq_single (Fin.last m)]
    · have hpow : (finRotate (m + 1) ^ m) 0 = Fin.last m := by
        simpa only [Fin.val_last] using finRotate_pow_val_apply_zero (m + 1) (Fin.last m)
      have hrot_last : finRotate (m + 1) (Fin.last m) = 0 := finRotate_last
      have hstep : dihedralSphere (Γ.vertex (Fin.last m))
            (Γ.vertex (finRotate (m + 1) (Fin.last m))) (Γ.ne_neg_next (Fin.last m)) *
            q (Fin.last m) = Γ.horizontalLiftStep q₀ (m + 1) := by
        dsimp only [q]
        rw [Fin.val_last, Γ.horizontalLiftStep_succ q₀ m]
        exact congrArg (· * Γ.horizontalLiftStep q₀ m)
          (dihedralSphere_congr (congrArg Γ.vertex hpow.symm)
            (congrArg (fun j ↦ Γ.vertex (finRotate (m + 1) j)) hpow.symm) _ _)
      have hq_next : q (finRotate (m + 1) (Fin.last m)) = q₀ := by
        rw [hrot_last]; rfl
      rw [fiberRatio_congr hstep hq_next _ hf]
    · intro i _ hi
      have hpow : (finRotate (m + 1) ^ (i : ℕ)) 0 = i :=
        finRotate_pow_val_apply_zero (m + 1) i
      have hrot_val : (finRotate (m + 1) i : ℕ) = (i : ℕ) + 1 := by
        rw [coe_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have heq_q : dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate (m + 1) i))
            (Γ.ne_neg_next i) * q i = q (finRotate (m + 1) i) := by
        dsimp only [q]
        rw [hrot_val, Γ.horizontalLiftStep_succ]
        exact congrArg (· * Γ.horizontalLiftStep q₀ (i : ℕ))
          (dihedralSphere_congr (congrArg Γ.vertex hpow.symm)
            (congrArg (fun j ↦ Γ.vertex (finRotate (m + 1) j)) hpow.symm) _ _)
      rw [fiberRatio_congr heq_q rfl _ rfl, fiberRatio_self, Circle.coe_one, Complex.arg_one]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last m)) hmem

/-- The horizontal-lift holonomy `fiberRatio (Γ.horizontalLiftStep q₀ n) q₀ _` in `Circle` is
independent of the choice of initial point `q₀` in the fiber `π⁻¹(p₀)` (`arXiv:2303.14555`). -/
theorem SphericalPolygon.fiberRatio_horizontalLiftStep_indep {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {q₀ q₀' : S³}
    (hq₀ : hopfMap q₀ = Γ.vertex 0) (hq₀' : hopfMap q₀' = Γ.vertex 0)
    (hf : hopfMap (Γ.horizontalLiftStep q₀ n) = hopfMap q₀ :=
      (Γ.hopfMap_horizontalLiftStep_len hq₀).trans hq₀.symm)
    (hf' : hopfMap (Γ.horizontalLiftStep q₀' n) = hopfMap q₀' :=
      (Γ.hopfMap_horizontalLiftStep_len hq₀').trans hq₀'.symm) :
    fiberRatio (Γ.horizontalLiftStep q₀ n) q₀ hf =
      fiberRatio (Γ.horizontalLiftStep q₀' n) q₀' hf' := by
  let u : Circle := fiberRatio q₀ q₀' (hq₀.trans hq₀'.symm)
  have hq₀_eq : q₀' = hopfCircleAction.smul u q₀ :=
    (hopfCircleAction_smul_fiberRatio (hq₀.trans hq₀'.symm)).symm
  have hstep_eq : Γ.horizontalLiftStep q₀' n =
      hopfCircleAction.smul u (Γ.horizontalLiftStep q₀ n) := by
    rw [hq₀_eq, horizontalLiftStep_smul]
  have hsmul_hf := (hopfMap_smul u (Γ.horizontalLiftStep q₀ n)).trans
    (hf.trans (hopfMap_smul u q₀).symm)
  symm
  refine (fiberRatio_congr hstep_eq hq₀_eq hf' hsmul_hf).trans ?_
  rw [fiberRatio_smul_smul hf u u hsmul_hf, mul_comm u _, mul_inv_cancel_right]

end HorizontalLiftFormula

/-! ### 5. Pole-triangulation Girard recovery and concrete polygon benchmarks -/

section PoleTriangulationAndBenchmarks

/-- **Pole-lift three-dihedral decomposition** (`\label{eq:gauss_bonnet}`, `arXiv:2303.14555`):
for any pole `Z ∈ S²` non-antipodal to every vertex of `Γ` (`∀ i, Z ≠ -Γ.vertex i`) and any
reference lift `q_Z ∈ π⁻¹(Z)`, choosing `qᵢ = Dihedral(Z, pᵢ) * q_Z` expresses `Γ.signedArea` as
`2 ∑ᵢ arg` of the three-dihedral triangle holonomies over `(Z, pᵢ, p_{i+1})`. -/
theorem SphericalPolygon.signedArea_eq_sum_poleLift_three_dihedral {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {Z : S²} (hZ : ∀ i : Fin n, Z ≠ -Γ.vertex i)
    {q_Z : S³} (hqZ : hopfMap q_Z = Z) :
    Γ.signedArea =
      ((2 * ∑ i : Fin n, Complex.arg (fiberRatio
          (dihedralSphere (Γ.vertex (finRotate n i)) Z (ne_neg_symm (hZ (finRotate n i))) *
            (dihedralSphere (Γ.vertex i) (Γ.vertex (finRotate n i)) (Γ.ne_neg_next i) *
              (dihedralSphere Z (Γ.vertex i) (hZ i) * q_Z)))
          q_Z
          ((hopfMap_three_dihedralSphere_mul (hZ i) (Γ.ne_neg_next i)
            (ne_neg_symm (hZ (finRotate n i))) hqZ).trans hqZ.symm) : ℂ) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  let q : Fin n → S³ := fun i ↦ dihedralSphere Z (Γ.vertex i) (hZ i) * q_Z
  have hq : ∀ i : Fin n, hopfMap (q i) = Γ.vertex i :=
    fun i ↦ hopfMap_dihedralSphere_mul (hZ i) hqZ
  rw [Γ.signedArea_eq_sum_two_mul_arg_dihedral q hq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fiberRatio_poleLift_eq_three_dihedral hqZ (hZ i) (hZ (finRotate n i)) (Γ.ne_neg_next i)]

/-- **Pole-triangulation Girard spherical excess formula** (`\label{eq:gauss_bonnet}`,
`arXiv:2303.14555`): for any pole `Z ∈ S²` such that each sub-triangle `(pᵢ, p_{i+1}, Z)` is
non-collinear (`det3 pᵢ p_{i+1} Z ≠ 0`), `Γ.signedArea` equals the modulo-`4π` sum of the signed
Girard spherical triangle excesses `sign(det3 pᵢ p_{i+1} Z) * girardUnsignedArea pᵢ p_{i+1} Z`. -/
theorem SphericalPolygon.signedArea_eq_sum_girardUnsignedArea {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {Z : S²}
    (hdet : ∀ i : Fin n, det3 (Γ.vertex i).1 (Γ.vertex (finRotate n i)).1 Z.1 ≠ 0) :
    Γ.signedArea =
      ((∑ i : Fin n, Real.sign (det3 (Γ.vertex i).1 (Γ.vertex (finRotate n i)).1 Z.1) *
          girardUnsignedArea (Γ.vertex i) (Γ.vertex (finRotate n i)) Z : ℝ) :
        AddCircle (4 * Real.pi)) := by
  have hdetZ : ∀ i : Fin n, det3 Z.1 (Γ.vertex i).1 (Γ.vertex (finRotate n i)).1 ≠ 0 :=
    fun i ↦ by rw [← det3_cycle_right]; exact hdet i
  have hZ : ∀ i : Fin n, Z ≠ -Γ.vertex i :=
    fun i ↦ ne_neg_left_of_det3_ne_zero (hdetZ i)
  rw [Γ.signedArea_eq_sum_poleLift_three_dihedral hZ (hopfMap_choiceOfLift Z), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgir := two_mul_arg_fiberRatio_three_dihedral_eq_girard (hdetZ i) (hopfMap_choiceOfLift Z)
  have hcyc : girardUnsignedArea Z (Γ.vertex i) (Γ.vertex (finRotate n i)) =
      girardUnsignedArea (Γ.vertex i) (Γ.vertex (finRotate n i)) Z := by
    rw [girardUnsignedArea_def, girardUnsignedArea_def, girardExteriorSum_def,
      girardExteriorSum_def]
    ring
  rw [hgir, ← det3_cycle_right, hcyc]

/-- Evaluating `hopfMap` on `dihedralSphere sphereK sphereK` yields `sphereI ≠ sphereK`, showing
that `q_i := Dihedral(Z, p_i)` in `main.tex:991` requires right multiplication by a reference
fiber element `q_Z ∈ π⁻¹(Z)` whenever `Z ≠ sphereI` (`arXiv:2303.14555`). -/
theorem hopfMap_dihedralSphere_sphereK_self :
    hopfMap (dihedralSphere sphereK sphereK (self_ne_neg sphereK)) = sphereI ∧
      sphereI ≠ sphereK := by
  refine ⟨by rw [dihedralSphere_self, hopfMap_one], fun h ↦ ?_⟩
  have h0 := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h
  simp [coe_sphereI, coe_sphereK] at h0

/-- The positively oriented spherical triangle `(sphereI, sphereJ, sphereK)` bounding the first
octant of `S²` (`arXiv:2303.14555`). -/
def octantPolygon : SphericalPolygon 3 where
  vertex := ![sphereI, sphereJ, sphereK]
  ne_neg_next := octant_vertices_ne_neg

/-- Vertex table of `octantPolygon` (`arXiv:2303.14555`). -/
@[simp]
theorem octantPolygon_vertex :
    octantPolygon.vertex = ![sphereI, sphereJ, sphereK] := (rfl)

/-- The positive octant triangle `octantPolygon` has signed area `π / 2` in
`AddCircle (4 * Real.pi)` (`arXiv:2303.14555`). -/
theorem signedArea_octantPolygon :
    octantPolygon.signedArea = ((Real.pi / 2 : ℝ) : AddCircle (4 * Real.pi)) := by
  have hq₀ : hopfMap (1 : S³) = octantPolygon.vertex 0 := hopfMap_one
  rw [octantPolygon.signedArea_eq_two_mul_arg_horizontalLift hq₀]
  have p0 : (finRotate 3 ^ 0) (0 : Fin 3) = 0 := by decide
  have p1 : (finRotate 3 ^ 1) (0 : Fin 3) = 1 := by decide
  have p2 : (finRotate 3 ^ 2) (0 : Fin 3) = 2 := by decide
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have h1 : octantPolygon.horizontalLiftStep 1 1 =
      dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * 1 := by
    rw [octantPolygon.horizontalLiftStep_succ, octantPolygon.horizontalLiftStep_zero]
    exact congrArg (· * (1 : S³))
      (dihedralSphere_congr (by rw [p0]; rfl) (by rw [p0, r0]; rfl) _ _)
  have h2 : octantPolygon.horizontalLiftStep 1 2 =
      dihedralSphere sphereJ sphereK sphereJ_ne_neg_sphereK *
        (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * 1) := by
    rw [octantPolygon.horizontalLiftStep_succ, h1]
    exact congrArg (· * _) (dihedralSphere_congr (by rw [p1]; rfl) (by rw [p1, r1]; rfl) _ _)
  have h3 : octantPolygon.horizontalLiftStep 1 3 =
      dihedralSphere sphereK sphereI sphereK_ne_neg_sphereI *
        (dihedralSphere sphereJ sphereK sphereJ_ne_neg_sphereK *
          (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * 1)) := by
    rw [octantPolygon.horizontalLiftStep_succ, h2]
    exact congrArg (· * _) (dihedralSphere_congr (by rw [p2]; rfl) (by rw [p2, r2]; rfl) _ _)
  congr 1
  rw [fiberRatio_congr h3 rfl _ _]
  exact two_mul_arg_fiberRatio_octant hopfMap_one

/-- Degenerate `2`-gon `(p, p)` on `S²` with two zero-length edges at a single point `p`
(`arXiv:2303.14555`). -/
def collapsedDigon (p : S²) : SphericalPolygon 2 where
  vertex := ![p, p]
  ne_neg_next i := by
    have r0 : finRotate 2 0 = 1 := by decide
    have r1 : finRotate 2 1 = 0 := by decide
    fin_cases i
    · change p ≠ -(![p, p] : Fin 2 → S²) (finRotate 2 0)
      rw [r0]; exact self_ne_neg p
    · change p ≠ -(![p, p] : Fin 2 → S²) (finRotate 2 1)
      rw [r1]; exact self_ne_neg p

/-- Vertex table of `collapsedDigon p` (`arXiv:2303.14555`). -/
@[simp]
theorem collapsedDigon_vertex (p : S²) :
    (collapsedDigon p).vertex = ![p, p] := (rfl)

/-- Every collapsed zero-length-edge digon `(p, p)` has zero signed area in
`AddCircle (4 * Real.pi)` (`arXiv:2303.14555`). -/
@[simp]
theorem signedArea_collapsedDigon (p : S²) :
    (collapsedDigon p).signedArea = 0 := by
  let q₀ : S³ := choiceOfLift p
  have hq₀ : hopfMap q₀ = (collapsedDigon p).vertex 0 := hopfMap_choiceOfLift p
  have hv : ∀ j : Fin 2, (collapsedDigon p).vertex j = p := fun j ↦ by
    fin_cases j <;> rfl
  have h1 : (collapsedDigon p).horizontalLiftStep q₀ 1 = q₀ := by
    rw [(collapsedDigon p).horizontalLiftStep_succ, (collapsedDigon p).horizontalLiftStep_zero,
      dihedralSphere_congr (hv _) (hv _) _ (self_ne_neg p), dihedralSphere_self, one_mul]
  have h2 : (collapsedDigon p).horizontalLiftStep q₀ 2 = q₀ := by
    rw [(collapsedDigon p).horizontalLiftStep_succ, h1,
      dihedralSphere_congr (hv _) (hv _) _ (self_ne_neg p), dihedralSphere_self, one_mul]
  rw [(collapsedDigon p).signedArea_eq_two_mul_arg_horizontalLift hq₀,
    fiberRatio_congr h2 rfl _ rfl, fiberRatio_self, Circle.coe_one, Complex.arg_one, mul_zero,
    QuotientAddGroup.mk_zero]

end PoleTriangulationAndBenchmarks

end Papers.arxiv_2303_14555
