module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v2), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Closed Riemannian Manifold Identifiability and Gauge Invariance

This module formalizes the closed Riemannian manifold extension of the Section 1 Fokker–Planck
identifiability and unknown-viscosity gauge invariance results from Guo, Mou, Yang, and Zhou,
"Decoding Mean Field Games from Population and Environment Observations By Gaussian Processes"
(`arXiv:2312.06625v2`), specialized also to the smooth Riemannian two-torus `S¹ × S¹`, under
standard Lean axioms.

## Main declarations

* `SolvesManifoldFokkerPlanck`: time-dependent Fokker–Planck equation on a Riemannian manifold.
* `identifiability_closedManifold`: known-viscosity (`ν = 1`) strategy identifiability on an
  arbitrary closed smooth Riemannian manifold via the Riemannian divergence theorem.
* `identifiability_torusSphereProd`: specialization to the Riemannian product `S¹ × S¹`.
* `manifold_fokkerPlanck_viscosity_gauge`: unknown-viscosity gauge invariance
  `(ν, u) ↦ (ν + C, u - C log m)` on a Riemannian manifold.

## Source correspondence

* Section 1 (`arXiv:2312.06625v2`, Fokker–Planck identifiability and viscosity gauge invariance):
  manifold generalizations and `S¹ × S¹` specialization.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_2312_06625

/-- Pointwise Fokker–Planck equation on a Riemannian manifold `(M, I)`. -/
def SolvesManifoldFokkerPlanck {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (ν : ℝ) (u m : ℝ → M → ℝ) (t : ℝ) (x : M) : Prop :=
  deriv (fun s ↦ m s x) t - ν * TauCeti.Manifold.laplaceBeltrami I (m t) x -
    TauCeti.Manifold.divergence I (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y) x = 0

theorem SolvesManifoldFokkerPlanck_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (ν : ℝ) (u m : ℝ → M → ℝ) (t : ℝ) (x : M) : SolvesManifoldFokkerPlanck I ν u m t x =
    (deriv (fun s ↦ m s x) t - ν * TauCeti.Manifold.laplaceBeltrami I (m t) x -
      TauCeti.Manifold.divergence I (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y) x = 0) :=
  by rfl

@[simp] theorem SolvesManifoldFokkerPlanck_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (ν : ℝ) (u m : ℝ → M → ℝ) (t : ℝ) (x : M) : SolvesManifoldFokkerPlanck I ν u m t x ↔
    deriv (fun s ↦ m s x) t - ν * TauCeti.Manifold.laplaceBeltrami I (m t) x -
      TauCeti.Manifold.divergence I (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y) x = 0 :=
  by exact Iff.rfl

/-- Closed Riemannian manifold version of known-viscosity (`ν = 1`) strategy identifiability. -/
theorem identifiability_closedManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u₁ u₂ m : ℝ → M → ℝ} {t : ℝ} (hm_nonneg : ∀ x, 0 ≤ m t x) (hm : ContMDiff I 𝓘(ℝ) 1 (m t))
    (hu₁ : ContMDiff I 𝓘(ℝ) 2 (u₁ t)) (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u₂ t))
    (hfp₁ : ∀ x, SolvesManifoldFokkerPlanck I 1 u₁ m t x)
    (hfp₂ : ∀ x, SolvesManifoldFokkerPlanck I 1 u₂ m t x) :
    (∫ x, m t x * ‖TauCeti.Manifold.mgradient I (u₁ t) x -
        TauCeti.Manifold.mgradient I (u₂ t) x‖ ^ 2 ∂TauCeti.riemannianVolume I M) = 0 ∧
    (∀ x, 0 < m t x →
      TauCeti.Manifold.mgradient I (u₁ t) x = TauCeti.Manifold.mgradient I (u₂ t) x) ∧
    (∀ᵐ x ∂((TauCeti.riemannianVolume I M).withDensity (fun y ↦ ENNReal.ofReal (m t y))),
      TauCeti.Manifold.mgradient I (u₁ t) x = TauCeti.Manifold.mgradient I (u₂ t) x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let f : M → ℝ := fun x ↦ u₁ t x - u₂ t x
  let X : (x : M) → TangentSpace I x := fun x ↦
    m t x • (TauCeti.Manifold.mgradient I (u₁ t) x - TauCeti.Manifold.mgradient I (u₂ t) x)
  let g : M → ℝ := fun x ↦
    m t x * ‖TauCeti.Manifold.mgradient I (u₁ t) x - TauCeti.Manifold.mgradient I (u₂ t) x‖ ^ 2
  have hf_c2 : ContMDiff I 𝓘(ℝ) 2 f := hu₁.sub hu₂
  have hf_c1 : ContMDiff I 𝓘(ℝ) 1 f := hf_c2.of_le (by simp)
  have hgrad_f_eq : ∀ x, TauCeti.Manifold.mgradient I f x =
      TauCeti.Manifold.mgradient I (u₁ t) x - TauCeti.Manifold.mgradient I (u₂ t) x := fun x ↦ by
    have hf' : f = u₁ t + -u₂ t := funext fun _ ↦ sub_eq_add_neg _ _
    have hu2neg : MDifferentiable I 𝓘(ℝ) (-u₂ t) := hu₂.neg.mdifferentiable (by simp)
    have hadd := congrFun (TauCeti.Manifold.mgradient_add (I := I)
      (hu₁.mdifferentiable (by simp)) hu2neg) x
    change TauCeti.Manifold.mgradient I (u₁ t + -u₂ t) x = _ at hadd
    rw [hf', hadd]; simp [sub_eq_add_neg]
  have hX_c1 : ContMDiff I I.tangent 1 (T% X) := by
    rw [show X = fun y ↦ m t y • TauCeti.Manifold.mgradient I f y from
      funext fun y ↦ by rw [hgrad_f_eq y]]
    exact hm.smul_section (TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf_c2))
  have hX₁_c1 : ContMDiff I I.tangent 1
      (T% (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u₁ t) y)) :=
    hm.smul_section (TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu₁))
  have hX₂_c1 : ContMDiff I I.tangent 1
      (T% (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u₂ t) y)) :=
    hm.smul_section (TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu₂))
  have hdiv_X : ∀ x, TauCeti.Manifold.divergence I X x = 0 := fun x ↦ by
    have hX_sub : X = (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u₁ t) y) +
        ((-1 : ℝ) • fun y ↦ m t y • TauCeti.Manifold.mgradient I (u₂ t) y) :=
      funext fun y ↦ by simp [X, sub_eq_add_neg]
    have hd2 := hX₂_c1.mdifferentiableAt one_ne_zero (x := x)
    have hd2neg : MDiffAt (T% ((-1 : ℝ) • fun y ↦
        m t y • TauCeti.Manifold.mgradient I (u₂ t) y)) x :=
      ((contMDiff_const (c := (-1 : ℝ))).smul_section hX₂_c1).mdifferentiableAt one_ne_zero
    rw [hX_sub, TauCeti.Manifold.divergence_add I _ _ x
        (hX₁_c1.mdifferentiableAt one_ne_zero) hd2neg,
      TauCeti.Manifold.divergence_smul I (-1) _ x hd2]
    have h1 := hfp₁ x; have h2 := hfp₂ x
    simp only [SolvesManifoldFokkerPlanck_iff, one_mul] at h1 h2; linarith
  have hibp := TauCeti.Manifold.integral_mul_divergence hf_c1
    (HasCompactSupport.of_compactSpace f) hX_c1
  have h_lhs : (∫ x, f x * TauCeti.Manifold.divergence I X x ∂TauCeti.riemannianVolume I M) = 0 :=
    by simp [hdiv_X]
  have h_rhs : (fun x ↦ mvfderiv I f x (X x)) = g := funext fun x ↦ by
    rw [← TauCeti.Manifold.inner_mgradient, hgrad_f_eq x]
    simp only [X, g, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hint0 : (∫ x, g x ∂TauCeti.riemannianVolume I M) = 0 := by
    rw [← h_rhs]; linarith [hibp, h_lhs]
  have hcont_g : Continuous g := by
    rw [show g = fun x ↦ m t x * ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 from
      funext fun x ↦ by simp only [g, hgrad_f_eq x]]
    exact hm.continuous.mul (TauCeti.Manifold.continuous_norm_sq_mgradient hf_c1)
  have hint_g : Integrable g (TauCeti.riemannianVolume I M) :=
    hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hm_nonneg x) (sq_nonneg _))
    hint_g).1 hint0
  have hpt : ∀ x, g x = 0 := fun x ↦ by
    by_contra hne
    have hUpos : 0 < TauCeti.riemannianVolume I M {y | g y ≠ 0} :=
      (isOpen_ne.preimage hcont_g).measure_pos (TauCeti.riemannianVolume I M) ⟨x, hne⟩
    exact hUpos.ne' (ae_iff.1 hae)
  have hpos_eq : ∀ x, 0 < m t x →
      TauCeti.Manifold.mgradient I (u₁ t) x = TauCeti.Manifold.mgradient I (u₂ t) x :=
    fun x hx ↦ sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 (hpt x)).resolve_left hx.ne')))
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (m t y)) :=
    ENNReal.measurable_ofReal.comp hm.continuous.measurable
  refine ⟨hint0, hpos_eq, ?_⟩; rw [ae_withDensity_iff hmeas]
  exact Filter.Eventually.of_forall fun x hx ↦
    hpos_eq x (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx))

section TorusSphereProd

open scoped TauCeti

private local instance instIsContMDiffRiemannianBundleSphereOne :
    IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (n' := 1) le_top

/-- Specialization of `identifiability_closedManifold` to the smooth Riemannian two-torus
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
-/
theorem identifiability_torusSphereProd
    {u₁ u₂ m : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} {t : ℝ}
    (hm_nonneg : ∀ x, 0 ≤ m t x) (hm : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ) 1 (m t))
    (hu₁ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ) 2 (u₁ t))
    (hu₂ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ) 2 (u₂ t))
    (hfp₁ : ∀ x, SolvesManifoldFokkerPlanck ((𝓡 1).prod (𝓡 1)) 1 u₁ m t x)
    (hfp₂ : ∀ x, SolvesManifoldFokkerPlanck ((𝓡 1).prod (𝓡 1)) 1 u₂ m t x) :
    ∀ x, 0 < m t x → TauCeti.Manifold.mgradient ((𝓡 1).prod (𝓡 1)) (u₁ t) x =
      TauCeti.Manifold.mgradient ((𝓡 1).prod (𝓡 1)) (u₂ t) x :=
  (identifiability_closedManifold ((𝓡 1).prod (𝓡 1)) hm_nonneg hm hu₁ hu₂ hfp₁ hfp₂).2.1

end TorusSphereProd

/-- Unknown-viscosity gauge invariance on a Riemannian manifold. -/
theorem manifold_fokkerPlanck_viscosity_gauge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ν : ℝ} {u m : ℝ → M → ℝ} {t : ℝ} {x : M} (C : ℝ) (hm_pos : 0 < m t x)
    (hm : ContMDiff I 𝓘(ℝ) 2 (m t)) (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    (hfp : SolvesManifoldFokkerPlanck I ν u m t x) :
    SolvesManifoldFokkerPlanck I (ν + C) (fun s y ↦ u s y - C * Real.log (m s y)) m t x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hm_nhds_pos : ∀ᶠ y in 𝓝 x, 0 < m t y :=
    hm.continuous.continuousAt.eventually (lt_mem_nhds hm_pos)
  let X₁ : (y : M) → TangentSpace I y := fun y ↦
    m t y • TauCeti.Manifold.mgradient I (fun z ↦ u t z - C * Real.log (m t z)) y
  let X₂ : (y : M) → TangentSpace I y := fun y ↦
    m t y • TauCeti.Manifold.mgradient I (u t) y - C • TauCeti.Manifold.mgradient I (m t) y
  have hflux_eq : X₁ =ᶠ[𝓝 x] X₂ := by
    filter_upwards [hm_nhds_pos] with y hypos
    have hmd := hm.mdifferentiableAt (by simp) (x := y)
    have hud := hu.mdifferentiableAt (by simp) (x := y)
    have hlog_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ Real.log (m t z)) y :=
      (Real.differentiableAt_log hypos.ne').comp_mdifferentiableAt hmd
    have hgrad_sub : TauCeti.Manifold.mgradient I (fun z ↦ u t z - C * Real.log (m t z)) y =
        TauCeti.Manifold.mgradient I (u t) y -
          C • TauCeti.Manifold.mgradient I (fun z ↦ Real.log (m t z)) y := by
      apply ext_inner_right ℝ; intro v
      rw [inner_sub_left, real_inner_smul_left, TauCeti.Manifold.inner_mgradient,
        TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient,
        show (fun z ↦ u t z - C * Real.log (m t z)) = u t - C • fun z ↦ Real.log (m t z) from
          funext fun z ↦ by simp [smul_eq_mul],
        mvfderiv_sub hud (hlog_md.const_smul C), sub_apply, sub_right_inj,
        ← TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.mgradient_smul, Pi.smul_apply,
        real_inner_smul_left, TauCeti.Manifold.inner_mgradient]
    dsimp [X₁, X₂]; rw [hgrad_sub, TauCeti.Manifold.mgradient_log hmd, smul_sub, smul_smul,
      smul_smul]; congr 2; field_simp [hypos.ne']
  have hX₁_c1 : ContMDiff I I.tangent 1
      (T% (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y)) :=
    (hm.of_le (by simp)).smul_section (TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu))
  have hgrad_m_c1 : ContMDiff I I.tangent 1 (T% (TauCeti.Manifold.mgradient I (m t))) :=
    TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hm)
  have hneg_c1 : ContMDiff I I.tangent 1
      (T% (fun y ↦ (-C) • TauCeti.Manifold.mgradient I (m t) y)) :=
    (contMDiff_const (c := -C)).smul_section hgrad_m_c1
  have hX₂_c1 : ContMDiff I I.tangent 1 (T% X₂) := by
    have hadd := hX₁_c1.add_section hneg_c1
    rwa [show (fun y ↦ (⟨y, ((fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y) + fun y ↦
      (-C) • TauCeti.Manifold.mgradient I (m t) y) y⟩ : TangentBundle I M)) = fun y ↦ (⟨y, X₂ y⟩ :
      TangentBundle I M) from funext fun y ↦ by simp [X₂, sub_eq_add_neg, neg_smul]] at hadd
  have hdiff_ev0 : (fun y ↦ ((X₁ - X₂) y : E)) =ᶠ[𝓝 x] 0 := hflux_eq.mono fun y hy ↦ by
    change (X₁ y - X₂ y : TangentSpace I y) = (0 : TangentSpace I y); simp [hy]
  have hzero_md : MDiffAt (T% (0 : (y : M) → TangentSpace I y)) x := by
    have h0 := ((contMDiff_const (c := (0 : ℝ))).smul_section hX₁_c1).mdifferentiableAt
      one_ne_zero (x := x)
    convert h0 using 2; simp
  have hdiv_congr : TauCeti.Manifold.divergence I X₁ x = TauCeti.Manifold.divergence I X₂ x := by
    rw [show X₁ = X₂ + (X₁ - X₂) from funext fun y ↦ by simp [sub_eq_add_neg],
      TauCeti.Manifold.divergence_add I X₂ (X₁ - X₂) x (hX₂_c1.mdifferentiableAt one_ne_zero)
        (hzero_md.congr_of_eventuallyEq (hflux_eq.mono fun y hy ↦ congrArg
          (Bundle.TotalSpace.mk' E y) (by simp [hy]))),
      TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport I
        (notMem_tsupport_iff_eventuallyEq.2 hdiff_ev0), add_zero]
  have hdiv_rhs : TauCeti.Manifold.divergence I X₂ x =
      TauCeti.Manifold.divergence I (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y) x -
        C * TauCeti.Manifold.laplaceBeltrami I (m t) x := by
    have hneg_md : MDiffAt (T% ((-C) • TauCeti.Manifold.mgradient I (m t))) x :=
      hneg_c1.mdifferentiableAt one_ne_zero
    rw [show X₂ = (fun y ↦ m t y • TauCeti.Manifold.mgradient I (u t) y) +
          ((-C) • TauCeti.Manifold.mgradient I (m t)) from
        funext fun y ↦ by simp [X₂, sub_eq_add_neg, neg_smul],
      TauCeti.Manifold.divergence_add I _ _ x (hX₁_c1.mdifferentiableAt one_ne_zero) hneg_md,
      TauCeti.Manifold.divergence_smul I (-C) _ x (hgrad_m_c1.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.laplaceBeltrami_def]; ring
  rw [SolvesManifoldFokkerPlanck_iff] at hfp ⊢
  change deriv (fun s ↦ m s x) t - (ν + C) * TauCeti.Manifold.laplaceBeltrami I (m t) x -
    TauCeti.Manifold.divergence I X₁ x = 0
  rw [hdiv_congr, hdiv_rhs]; linarith

end Papers.arxiv_2312_06625

end
