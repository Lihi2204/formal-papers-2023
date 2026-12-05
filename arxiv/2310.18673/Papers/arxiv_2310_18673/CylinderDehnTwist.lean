module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Smooth Cylinder Dehn Twist Counterexample

Constructs the smooth Dehn twist `Manifold.cylinderDehnTwist` on the compact cylinder manifold
with boundary `Circle × Set.Icc (0 : ℝ) 1` equipped with product model `(𝓡 1).prod (𝓡∂ 1)`,
proving that it fixes collar neighborhoods of both boundary components `Circle × {0}` and
`Circle × {1}` (`Manifold.cylinderDehnTwist_eq_left`, `Manifold.cylinderDehnTwist_eq_right`),
is not the identity diffeomorphism (`Manifold.cylinderDehnTwist_ne_id`), and is not continuously
homotopic to the identity relative to the boundary `Circle × {0, 1}`
(`Manifold.not_homotopicRelBoundary_cylinderDehnTwist`).

This provides the genuine smooth-manifold counterexample for `\label{ex:bordismsindexings}` of
`main.tex` (`arXiv:2310.18673`).

## Main declarations

* `Manifold.dehnTwistBump`: smooth bump function on `ℝ` centered at `1` with `rIn = 1 / 4` and
  `rOut = 1 / 2`.
* `Manifold.contMDiff_dehnTwistPhase`: smoothness of the twisting phase map
  `(z, t) ↦ Circle.exp (2 * π * dehnTwistBump (t : ℝ))`.
* `Manifold.cylinderDehnTwist`: smooth Dehn twist diffeomorphism of `Circle × Set.Icc (0 : ℝ) 1`
  sending `(z, t) ↦ (Circle.exp (2 * π * dehnTwistBump (t : ℝ)) * z, t)`.
* `Manifold.cylinderDehnTwist_eq_left`, `Manifold.cylinderDehnTwist_eq_right`,
  `Manifold.cylinderDehnTwist_eq_on_boundary`: collar fixation on `t ≤ 1 / 4` and `3 / 4 ≤ t`,
  and fixation on the manifold boundary.
* `Manifold.cylinderDehnTwist_ne_id`: `cylinderDehnTwist ≠ Diffeomorph.refl _ _ _`.
* `Manifold.not_homotopicRelBoundary_cylinderDehnTwist`,
  `Manifold.not_homotopicRel_manifoldBoundary_cylinderDehnTwist`: nonexistence of a continuous
  homotopy to the identity fixing `Circle × {0, 1}` (equivalently the manifold boundary).

## Source correspondence

* `main.tex`: refutes the claim
  that the only boundary-collar-fixing diffeomorphism (or isotopy class) of `X × [0, 1]` is the
  identity, witnessed on the smooth cylinder `Circle × Set.Icc (0 : ℝ) 1`.

## Formalization Notes

Refutes `\label{ex:bordismsindexings}` at `n = 1`, `X = Circle`.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

noncomputable section

open Real Set
open scoped _root_.Manifold ContDiff

namespace Manifold

/-- Smooth cutoff bump function on `ℝ` centered at `1` with inner radius `1 / 4` and outer
radius `1 / 2`. It vanishes identically for `t ≤ 1 / 2` and equals `1` on `[3 / 4, 1]`. -/
def dehnTwistBump : ContDiffBump (1 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner radius of `dehnTwistBump`. -/
@[simp]
theorem dehnTwistBump_rIn : dehnTwistBump.rIn = 1 / 4 :=
  rfl

/-- Outer radius of `dehnTwistBump`. -/
@[simp]
theorem dehnTwistBump_rOut : dehnTwistBump.rOut = 1 / 2 :=
  rfl

/-- The cutoff bump `dehnTwistBump` vanishes for all `t ≤ 1 / 2`. -/
theorem dehnTwistBump_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) : dehnTwistBump t = 0 := by
  apply dehnTwistBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith), dehnTwistBump_rOut]
  linarith

/-- The cutoff bump `dehnTwistBump` equals `1` on `[3 / 4, 1]`. -/
theorem dehnTwistBump_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    dehnTwistBump t = 1 := by
  apply dehnTwistBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith [ht.2]), dehnTwistBump_rIn]
  linarith [ht.1]

/-- The cutoff bump `dehnTwistBump` vanishes at `0`. -/
@[simp]
theorem dehnTwistBump_zero : dehnTwistBump 0 = 0 :=
  dehnTwistBump_eq_zero_of_le (by norm_num)

/-- The cutoff bump `dehnTwistBump` equals `1` at `1`. -/
@[simp]
theorem dehnTwistBump_one : dehnTwistBump 1 = 1 :=
  dehnTwistBump_eq_one_of_mem_Icc ⟨by norm_num, le_rfl⟩

/-- The twisting phase `(z, t) ↦ Circle.exp (2 * π * dehnTwistBump (t : ℝ))` is smooth on the
cylinder `Circle × Set.Icc (0 : ℝ) 1`. -/
theorem contMDiff_dehnTwistPhase :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) ∞
      fun p : Circle × Set.Icc (0 : ℝ) 1 ↦ Circle.exp (2 * π * dehnTwistBump (p.2 : ℝ)) := by
  have hreal : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun p : Circle × Set.Icc (0 : ℝ) 1 ↦ 2 * π * dehnTwistBump (p.2 : ℝ) :=
    (contDiff_const.mul dehnTwistBump.contDiff).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact contMDiff_circleExp.comp hreal

/-- The smooth Dehn twist diffeomorphism of the cylinder `Circle × Set.Icc (0 : ℝ) 1` equipped
with the product smooth manifold-with-boundary structure `(𝓡 1).prod (𝓡∂ 1)`. It maps
`(z, t) ↦ (Circle.exp (2 * π * dehnTwistBump (t : ℝ)) * z, t)`. -/
def cylinderDehnTwist :
    (Circle × Set.Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
      (Circle × Set.Icc (0 : ℝ) 1) where
  toFun p := (Circle.exp (2 * π * dehnTwistBump (p.2 : ℝ)) * p.1, p.2)
  invFun p := ((Circle.exp (2 * π * dehnTwistBump (p.2 : ℝ)))⁻¹ * p.1, p.2)
  left_inv p := by
    ext1 <;> simp
  right_inv p := by
    ext1 <;> simp
  contMDiff_toFun := (contMDiff_dehnTwistPhase.mul contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_dehnTwistPhase.inv.mul contMDiff_fst).prodMk contMDiff_snd

/-- Evaluation formula for `cylinderDehnTwist`. -/
@[simp]
theorem cylinderDehnTwist_apply (p : Circle × Set.Icc (0 : ℝ) 1) :
    cylinderDehnTwist p = (Circle.exp (2 * π * dehnTwistBump (p.2 : ℝ)) * p.1, p.2) :=
  rfl

/-- Evaluation formula for the inverse diffeomorphism `cylinderDehnTwist.symm`. -/
@[simp]
theorem cylinderDehnTwist_symm_apply (p : Circle × Set.Icc (0 : ℝ) 1) :
    cylinderDehnTwist.symm p = ((Circle.exp (2 * π * dehnTwistBump (p.2 : ℝ)))⁻¹ * p.1, p.2) :=
  rfl

/-- `cylinderDehnTwist` is the identity on the left boundary collar `t ≤ 1 / 4`. -/
theorem cylinderDehnTwist_eq_left (z : Circle) (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) ≤ 1 / 4) :
    cylinderDehnTwist (z, t) = (z, t) := by
  have hle : (t : ℝ) ≤ 1 / 2 := ht.trans (by norm_num)
  simp [dehnTwistBump_eq_zero_of_le hle]

/-- `cylinderDehnTwist` is the identity on the right boundary collar `3 / 4 ≤ t`. -/
theorem cylinderDehnTwist_eq_right (z : Circle) (t : Set.Icc (0 : ℝ) 1) (ht : 3 / 4 ≤ (t : ℝ)) :
    cylinderDehnTwist (z, t) = (z, t) := by
  have hmem : (t : ℝ) ∈ Icc (3 / 4 : ℝ) 1 := ⟨ht, t.2.2⟩
  simp [dehnTwistBump_eq_one_of_mem_Icc hmem]

/-- `cylinderDehnTwist` fixes every point on the manifold boundary of
`Circle × Set.Icc (0 : ℝ) 1`. -/
theorem cylinderDehnTwist_eq_on_boundary (p : Circle × Set.Icc (0 : ℝ) 1)
    (hp : p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) :
    cylinderDehnTwist p = p := by
  rw [boundary_product (𝓡 1)] at hp
  rcases p with ⟨z, t⟩
  rcases hp.2 with (rfl | rfl)
  · exact cylinderDehnTwist_eq_left z ⊥ (by simp)
  · exact cylinderDehnTwist_eq_right z ⊤ (by simp only [Set.Icc.coe_top]; norm_num)

/-- `cylinderDehnTwist` is not the identity diffeomorphism of `Circle × Set.Icc (0 : ℝ) 1`,
witnessed at a point `(1, t₀)` where `dehnTwistBump t₀ = 1 / 2`. -/
theorem cylinderDehnTwist_ne_id :
    cylinderDehnTwist ≠
      Diffeomorph.refl ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) ∞ := by
  intro h
  have h12 : dehnTwistBump (1 / 2 : ℝ) = 0 := dehnTwistBump_eq_zero_of_le le_rfl
  have h34 : dehnTwistBump (3 / 4 : ℝ) = 1 :=
    dehnTwistBump_eq_one_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hivt : (1 / 2 : ℝ) ∈ Icc (dehnTwistBump (1 / 2 : ℝ)) (dehnTwistBump (3 / 4 : ℝ)) := by
    rw [h12, h34]
    norm_num
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    dehnTwistBump.continuous.continuousOn hivt
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩
  have hval := DFunLike.congr_fun h (1, ⟨t₀, ht₀_Icc⟩)
  simp only [cylinderDehnTwist_apply, Diffeomorph.coe_refl, id_eq, Prod.mk.injEq,
    mul_one, and_true] at hval
  have hpi : 2 * π * dehnTwistBump t₀ = π := by
    rw [ht₀_eq]
    ring
  rw [hpi] at hval
  exact Circle.exp_pi_ne_one hval

/-- There is no continuous homotopy from `cylinderDehnTwist` to the identity fixing the boundary
`Circle × {0, 1}`. -/
theorem not_homotopicRelBoundary_cylinderDehnTwist :
    ¬ ContinuousMap.HomotopicRel
      (cylinderDehnTwist : C(Circle × Set.Icc (0 : ℝ) 1, Circle × Set.Icc (0 : ℝ) 1))
      (ContinuousMap.id _)
      ((Set.univ : Set Circle) ×ˢ {(0 : Set.Icc (0 : ℝ) 1), 1}) := by
  rintro ⟨H⟩
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_coe (x : ℝ) : e (x : AddCircle (1 : ℝ)) = Circle.exp (2 * π * x) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  have he_symm_one : e.symm (1 : Circle) = (0 : AddCircle (1 : ℝ)) := by
    rw [← Circle.exp_zero, ← mul_zero (2 * π), ← he_coe, e.symm_apply_apply]
    simp
  let γ₀ : Path (0 : AddCircle (1 : ℝ)) 0 :=
    { toFun := fun t ↦ (dehnTwistBump (t : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := (QuotientAddGroup.continuous_mk.comp dehnTwistBump.continuous).comp
        continuous_subtype_val
      source' := by simp
      target' := by
        simp [QuotientAddGroup.eq_zero_iff] }
  let γ₁ : Path (0 : AddCircle (1 : ℝ)) 0 := Path.refl (0 : AddCircle (1 : ℝ))
  have hγ₀_eval (t : unitInterval) : e.symm (H (0, (1, t))).1 = γ₀ t := by
    rw [H.apply_zero]
    simp only [ContinuousMap.coe_ofClass, cylinderDehnTwist_apply, mul_one]
    rw [← he_coe (dehnTwistBump (t : ℝ)), e.symm_apply_apply]
    rfl
  have hγ₁_eval (t : unitInterval) : e.symm (H (1, (1, t))).1 = γ₁ t := by
    rw [H.apply_one]
    simp only [ContinuousMap.id_apply, he_symm_one]
    rfl
  have h0_mem : ((1 : Circle), (0 : Set.Icc (0 : ℝ) 1)) ∈
      (Set.univ : Set Circle) ×ˢ {(0 : Set.Icc (0 : ℝ) 1), 1} :=
    ⟨mem_univ _, Or.inl rfl⟩
  have h1_mem : ((1 : Circle), (1 : Set.Icc (0 : ℝ) 1)) ∈
      (Set.univ : Set Circle) ×ˢ {(0 : Set.Icc (0 : ℝ) 1), 1} :=
    ⟨mem_univ _, Or.inr rfl⟩
  let F : Path.Homotopy γ₀ γ₁ :=
    { toFun := fun st ↦ e.symm (H (st.1, (1, st.2))).1
      continuous_toFun := e.symm.continuous.comp
        (continuous_fst.comp (H.continuous.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))
      map_zero_left := hγ₀_eval
      map_one_left := hγ₁_eval
      prop' := fun s t ht ↦ by
        dsimp only [ContinuousMap.coe_mk]
        rcases ht with (rfl | rfl)
        · have hs := H.eq_snd s h0_mem
          simp only [ContinuousMap.id_apply] at hs
          rw [hs, he_symm_one]
          exact γ₀.source.symm
        · have hs := H.eq_snd s h1_mem
          simp only [ContinuousMap.id_apply] at hs
          rw [hs, he_symm_one]
          exact γ₀.target.symm }
  have hquot : (Path.Homotopic.Quotient.mk γ₀ :
      Path.Homotopic.Quotient (0 : AddCircle (1 : ℝ)) 0) = Path.Homotopic.Quotient.mk γ₁ :=
    Path.Homotopic.Quotient.eq.mpr ⟨F⟩
  have hw0 : (AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀)) :
      ℝ) = 1 := by
    have h := AddCircle.windingNumber_eq_div (p := (1 : ℝ)) γ₀
      ⟨fun t ↦ dehnTwistBump (t : ℝ), dehnTwistBump.continuous.comp continuous_subtype_val⟩ rfl
    simpa using h
  have hw1 : (AddCircle.windingNumber (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)) :
      ℝ) = 0 := by
    have h := AddCircle.windingNumber_eq_div (p := (1 : ℝ)) γ₁ ⟨fun _ ↦ 0, continuous_const⟩ rfl
    simpa using h
  rw [hquot, hw1] at hw0
  norm_num at hw0

/-- Manifold-boundary formulation of `not_homotopicRelBoundary_cylinderDehnTwist`: there is no
continuous homotopy from `cylinderDehnTwist` to the identity fixing
`((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)`. -/
theorem not_homotopicRel_manifoldBoundary_cylinderDehnTwist :
    ¬ ContinuousMap.HomotopicRel
      (cylinderDehnTwist : C(Circle × Set.Icc (0 : ℝ) 1, Circle × Set.Icc (0 : ℝ) 1))
      (ContinuousMap.id _)
      (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) := by
  have hbd : ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1) =
      (Set.univ : Set Circle) ×ˢ {(0 : Set.Icc (0 : ℝ) 1), 1} := by
    rw [boundary_product (𝓡 1)]
    rfl
  rw [hbd]
  exact not_homotopicRelBoundary_cylinderDehnTwist

end Manifold

end

end Papers.arxiv_2310_18673
