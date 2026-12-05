module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "The existence of
   ground state solutions for nonlinear p-Laplacian equations on lattice graphs",
   arXiv:2310.08119, https://arxiv.org/abs/2310.08119v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Papers.arxiv_2310_08119.NehariReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sphere Tangent Charts, Coercivity on the Nehari Manifold, and Palais--Smale Equivalence

This module formalizes the Banach-manifold geometry of the unit sphere $S \subset E$, the
coercivity of $\Phi$ on the Nehari manifold $\mathcal{N}$, and the Palais--Smale and
critical-point equivalence between the restricted functional $\Psi = \hat{\Psi}|_S$ and $\Phi$ on
$\mathcal{N}$.

## Main declarations

* `kineticEnergy_sphere`, `tangentSpace`, `kineticDeriv_sphere_self`, `isCompl_span_tangentSpace`,
  `tangentProj`: tangent space $T_w S = \ker \phi'(w)$, direct sum decomposition
  $E = \mathbb{R} w \oplus T_w S$, and continuous linear projection onto $T_w S$.
* `sphereChartDomain`, `sphereChartToFun`, `sphereChartInvFun`, `contDiffOn_sphereTransition`,
  `SphereModelSpace`, `sphereChartedSpace`, `isManifold_sphere`: $C^\infty$ radial stereographic
  charts and Mathlib `ChartedSpace` / `IsManifold` Banach-manifold structure on $S$ for
  $1 < p < \infty$.
* `spherePsi`, `contDiff_spherePsi_comp_invFun`, `contMDiff_spherePsi`, `spherePsiDeriv`,
  `hasFDerivAt_spherePsi_comp_invFun`: $C^1$ Banach-manifold regularity (`ContMDiff`) and tangent
  derivative of $\Psi = \hat{\Psi}|_S$.
* `tendsto_energyFunctional_nehariManifold`,
  `bddAbove_norm_of_bddAbove_energyFunctional_nehariManifold`: coercivity of $\Phi$ on $\mathcal{N}$
  and uniform norm bounds for bounded-energy Nehari sequences.
* `spherePsiDeriv_norm_sandwich`, `isPalaisSmaleSeq_spherePsi_iff_bounded`,
  `isPalaisSmaleSeqAt_spherePsi_iff_nehari`, `spherePsiDeriv_eq_zero_iff_fderiv_eq_zero`:
  Palais--Smale sequence and critical-point equivalence between $\Psi$ on $S$ and $\Phi$ on
  $\mathcal{N}$.

## Source correspondence

Corresponds to `p-laplacian.tex` (Section 3, lines 529--682):
* Lemma (line 529) and Cor `\label{corollary3.5}`: `tangentSpace`, `isCompl_span_tangentSpace`,
  `sphereChartDomain`, `sphereChartToFun`, `sphereChartInvFun`, `contDiffOn_sphereTransition`,
  `sphereChartedSpace`, `isManifold_sphere`, `spherePsi`, `contDiff_spherePsi_comp_invFun`,
  `contMDiff_spherePsi`, `spherePsiDeriv`, `hasFDerivAt_spherePsi_comp_invFun`.
* Prop `\label{coercive}`: `tendsto_energyFunctional_nehariManifold`.
* Prop `\label{3.7}` and Cor (line 679): `spherePsiDeriv_norm_sandwich`,
  `isPalaisSmaleSeq_spherePsi_iff_bounded`, `isPalaisSmaleSeqAt_spherePsi_iff_nehari`,
  `spherePsiDeriv_eq_zero_iff_fderiv_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Manifold

namespace Papers.arxiv_2310_08119

section TangentSpaceAndCharts

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- On the unit sphere `S`, `kineticEnergy w = 1 / p`. -/
theorem kineticEnergy_sphere {w : EnergySpace N V p hp hV}
    (hw : w ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1) : kineticEnergy w = 1 / p := by
  rw [kineticEnergy_def, mem_sphere_zero_iff_norm.mp hw, Real.one_rpow, mul_one]

section
variable (hp₁ : 1 < p)

/-- Tangent space $T_w S = \ker(\phi'(w))$ at `w ∈ E`. -/
def tangentSpace (w : EnergySpace N V p hp hV) : Submodule ℝ (EnergySpace N V p hp hV) :=
  LinearMap.ker (kineticDeriv hp₁ w).toLinearMap

/-- Unfolding formula for `tangentSpace`. -/
theorem tangentSpace_def (w : EnergySpace N V p hp hV) :
    tangentSpace hp₁ w = LinearMap.ker (kineticDeriv hp₁ w).toLinearMap := by rfl

/-- Membership characterization `v ∈ tangentSpace hp₁ w ↔ kineticDeriv hp₁ w v = 0`. -/
@[simp] theorem mem_tangentSpace_iff (w v : EnergySpace N V p hp hV) :
    v ∈ tangentSpace hp₁ w ↔ kineticDeriv hp₁ w v = 0 := Iff.rfl

/-- `tangentSpace hp₁ w` is closed in `E`. -/
theorem isClosed_tangentSpace (w : EnergySpace N V p hp hV) :
    IsClosed (tangentSpace hp₁ w : Set (EnergySpace N V p hp hV)) :=
  (isClosed_singleton (x := (0 : ℝ))).preimage (kineticDeriv hp₁ w).continuous

/-- `tangentSpace hp₁ w` is a complete normed space (real Banach space). -/
instance completeSpace_tangentSpace (w : EnergySpace N V p hp hV) :
    CompleteSpace (tangentSpace hp₁ w) := (isClosed_tangentSpace hp₁ w).completeSpace_coe

/-- On the unit sphere `S`, `kineticDeriv hp₁ w w = 1`. -/
theorem kineticDeriv_sphere_self {w : EnergySpace N V p hp hV}
    (hw : w ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1) : kineticDeriv hp₁ w w = 1 := by
  rw [kineticDeriv_self, mem_sphere_zero_iff_norm.mp hw, Real.one_rpow]

/-- Direct sum decomposition `E = ℝ w ⊕ T_w S` for every `w ∈ S`. -/
theorem isCompl_span_tangentSpace {w : EnergySpace N V p hp hV}
    (hw : w ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    IsCompl (Submodule.span ℝ ({w} : Set (EnergySpace N V p hp hV))) (tangentSpace hp₁ w) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; rintro v ⟨hv_s, hv_t⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_s
    rw [SetLike.mem_coe, mem_tangentSpace_iff, map_smul, smul_eq_mul,
      kineticDeriv_sphere_self hp₁ hw, mul_one] at hv_t
    rw [hv_t, zero_smul, Submodule.mem_bot]
  · rw [eq_top_iff]; intro v _
    exact Submodule.mem_sup.mpr ⟨kineticDeriv hp₁ w v • w,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w)),
      v - kineticDeriv hp₁ w v • w, by
        rw [mem_tangentSpace_iff, map_sub, map_smul, smul_eq_mul,
          kineticDeriv_sphere_self hp₁ hw, mul_one, sub_self], by abel⟩

/-- Continuous linear projection `E →L[ℝ] T_w S` along `ℝ w` for `w ∈ S`. -/
def tangentProj (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    EnergySpace N V p hp hV →L[ℝ] tangentSpace hp₁ w.1 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨v - kineticDeriv hp₁ w.1 v • w.1, by
        rw [mem_tangentSpace_iff, map_sub, map_smul, smul_eq_mul,
          kineticDeriv_sphere_self hp₁ w.2, mul_one, sub_self]⟩
      map_add' := fun u v ↦ by
        ext x; change (u + v - kineticDeriv hp₁ w.1 (u + v) • w.1) x =
          ((u - kineticDeriv hp₁ w.1 u • w.1) + (v - kineticDeriv hp₁ w.1 v • w.1)) x
        rw [map_add, add_smul]; simp [sub_eq_add_neg]; ring
      map_smul' := fun c u ↦ by
        ext x; change (c • u - kineticDeriv hp₁ w.1 (c • u) • w.1) x =
          (c • (u - kineticDeriv hp₁ w.1 u • w.1)) x
        rw [map_smul, smul_eq_mul, smul_sub, smul_smul] }
    3 fun v ↦ by
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hkd : |kineticDeriv hp₁ w.1 v| ≤ 2 * ‖v‖ := by
        calc |kineticDeriv hp₁ w.1 v| ≤ ‖kineticDeriv hp₁ w.1‖ * ‖v‖ :=
              (kineticDeriv hp₁ w.1).le_opNorm v
          _ ≤ (2 * ‖w.1‖ ^ (p - 1)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (norm_kineticDeriv_le hp₁ w.1) (norm_nonneg v)
          _ = 2 * ‖v‖ := by rw [hw1, Real.one_rpow, mul_one]
      change ‖v - kineticDeriv hp₁ w.1 v • w.1‖ ≤ 3 * ‖v‖
      calc ‖v - kineticDeriv hp₁ w.1 v • w.1‖ ≤ ‖v‖ + |kineticDeriv hp₁ w.1 v| * ‖w.1‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le v (kineticDeriv hp₁ w.1 v • w.1)
        _ ≤ ‖v‖ + 2 * ‖v‖ := by rw [hw1, mul_one]; exact add_le_add le_rfl hkd
        _ = 3 * ‖v‖ := by ring

/-- Unfolding formula for `tangentProj`. -/
theorem tangentProj_def (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (v : EnergySpace N V p hp hV) :
    (tangentProj hp₁ w v : EnergySpace N V p hp hV) = v - kineticDeriv hp₁ w.1 v • w.1 := by rfl

/-- Evaluation formula for `tangentProj`. -/
@[simp] theorem tangentProj_apply (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (v : EnergySpace N V p hp hV) :
    (tangentProj hp₁ w v : EnergySpace N V p hp hV) = v - kineticDeriv hp₁ w.1 v • w.1 := by rfl

/-- Idempotence of `tangentProj` on `T_w S`. -/
theorem tangentProj_eq_self (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    {v : EnergySpace N V p hp hV} (hv : v ∈ tangentSpace hp₁ w.1) :
    tangentProj hp₁ w v = ⟨v, hv⟩ := by
  ext x; rw [tangentProj_apply, (mem_tangentSpace_iff hp₁ w.1 v).mp hv, zero_smul, sub_zero]

/-- Norm bound `‖tangentProj hp₁ w v‖ ≤ 3 * ‖v‖`. -/
theorem norm_tangentProj_le (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (v : EnergySpace N V p hp hV) : ‖tangentProj hp₁ w v‖ ≤ 3 * ‖v‖ :=
  (tangentProj hp₁ w).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (by norm_num : (0 : ℝ) ≤ 3) _) (norm_nonneg v))

/-- Open hemisphere chart domain `{w ∈ S | 0 < ϕ'(w₀)(w)}` around `w₀ ∈ S`. -/
def sphereChartDomain (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    Set (Metric.sphere (0 : EnergySpace N V p hp hV) 1) := {w | 0 < kineticDeriv hp₁ w₀.1 w.1}

/-- Unfolding formula for `sphereChartDomain`. -/
theorem sphereChartDomain_def (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    sphereChartDomain hp₁ w₀ = {w | 0 < kineticDeriv hp₁ w₀.1 w.1} := by rfl

/-- Membership characterization for `sphereChartDomain`. -/
@[simp] theorem mem_sphereChartDomain_iff
    (w₀ w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    w ∈ sphereChartDomain hp₁ w₀ ↔ 0 < kineticDeriv hp₁ w₀.1 w.1 := Iff.rfl

/-- Every point `w₀ ∈ S` lies in its own chart domain. -/
theorem self_mem_sphereChartDomain (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    w₀ ∈ sphereChartDomain hp₁ w₀ := by
  rw [mem_sphereChartDomain_iff, kineticDeriv_sphere_self hp₁ w₀.2]; exact zero_lt_one

/-- `sphereChartDomain hp₁ w₀` is open in the unit sphere `S`. -/
theorem isOpen_sphereChartDomain (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    IsOpen (sphereChartDomain hp₁ w₀) :=
  isOpen_lt continuous_const ((kineticDeriv hp₁ w₀.1).continuous.comp continuous_subtype_val)

/-- Radial stereographic chart map `S → T_{w₀} S`. -/
def sphereChartToFun (w₀ w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    tangentSpace hp₁ w₀.1 := by
  classical
  exact if hw : w ∈ sphereChartDomain hp₁ w₀ then
    ⟨(kineticDeriv hp₁ w₀.1 w.1)⁻¹ • w.1 - w₀.1, by
      rw [mem_tangentSpace_iff, map_sub, map_smul, smul_eq_mul,
        inv_mul_cancel₀ ((mem_sphereChartDomain_iff hp₁ w₀ w).mp hw).ne',
        kineticDeriv_sphere_self hp₁ w₀.2, sub_self]⟩ else 0

/-- Unfolding formula for `sphereChartToFun`. -/
theorem sphereChartToFun_def (w₀ w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    sphereChartToFun hp₁ w₀ w = by
      classical
      exact if hw : w ∈ sphereChartDomain hp₁ w₀ then
        ⟨(kineticDeriv hp₁ w₀.1 w.1)⁻¹ • w.1 - w₀.1, by
          rw [mem_tangentSpace_iff, map_sub, map_smul, smul_eq_mul,
            inv_mul_cancel₀ ((mem_sphereChartDomain_iff hp₁ w₀ w).mp hw).ne',
            kineticDeriv_sphere_self hp₁ w₀.2, sub_self]⟩ else 0 := by rfl

/-- Explicit coordinate formula for `sphereChartToFun` on `sphereChartDomain`. -/
theorem coe_sphereChartToFun_of_mem {w₀ w : Metric.sphere (0 : EnergySpace N V p hp hV) 1}
    (hw : w ∈ sphereChartDomain hp₁ w₀) :
    (sphereChartToFun hp₁ w₀ w : EnergySpace N V p hp hV) =
      (kineticDeriv hp₁ w₀.1 w.1)⁻¹ • w.1 - w₀.1 := by
  classical
  rw [sphereChartToFun_def, dite_eq_left hw]

/-- At the chart basepoint `w₀`, `sphereChartToFun` vanishes. -/
@[simp] theorem sphereChartToFun_self (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    sphereChartToFun hp₁ w₀ w₀ = 0 := by
  ext x; rw [coe_sphereChartToFun_of_mem hp₁ (self_mem_sphereChartDomain hp₁ w₀),
    kineticDeriv_sphere_self hp₁ w₀.2, inv_one, one_smul, sub_self, ZeroMemClass.coe_zero]

private lemma add_tangentSpace_ne_zero (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w₀.1) : w₀.1 + z.1 ≠ 0 := fun h0 ↦ by
  have hk : kineticDeriv hp₁ w₀.1 (w₀.1 + z.1) = 1 := by
    rw [map_add, kineticDeriv_sphere_self hp₁ w₀.2, (mem_tangentSpace_iff hp₁ w₀.1 z.1).mp z.2,
      add_zero]
  rw [h0, map_zero] at hk; exact zero_ne_one hk

/-- Inverse radial stereographic chart map `T_{w₀} S → S`, sending `z` to `(w₀ + z) / ‖w₀ + z‖`.
-/
def sphereChartInvFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w₀.1) : Metric.sphere (0 : EnergySpace N V p hp hV) 1 :=
  ⟨‖w₀.1 + z.1‖⁻¹ • (w₀.1 + z.1), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (add_tangentSpace_ne_zero hp₁ w₀ z))]⟩

/-- Unfolding formula for `sphereChartInvFun`. -/
theorem sphereChartInvFun_def (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w₀.1) :
    sphereChartInvFun hp₁ w₀ z = ⟨‖w₀.1 + z.1‖⁻¹ • (w₀.1 + z.1), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (add_tangentSpace_ne_zero hp₁ w₀ z))]⟩ := by rfl

/-- Ambient energy-space value of `sphereChartInvFun`. -/
@[simp] theorem coe_sphereChartInvFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w₀.1) :
    (sphereChartInvFun hp₁ w₀ z : EnergySpace N V p hp hV) =
      ‖w₀.1 + z.1‖⁻¹ • (w₀.1 + z.1) := by rfl

/-- At `z = 0`, `sphereChartInvFun` returns `w₀`. -/
@[simp] theorem sphereChartInvFun_zero (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    sphereChartInvFun hp₁ w₀ 0 = w₀ := by
  ext x; rw [coe_sphereChartInvFun, ZeroMemClass.coe_zero, add_zero,
    mem_sphere_zero_iff_norm.mp w₀.2, inv_one, one_smul]

/-- `sphereChartInvFun` maps all of `T_{w₀} S` into `sphereChartDomain w₀`. -/
theorem sphereChartInvFun_mem_sphereChartDomain
    (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) (z : tangentSpace hp₁ w₀.1) :
    sphereChartInvFun hp₁ w₀ z ∈ sphereChartDomain hp₁ w₀ := by
  rw [mem_sphereChartDomain_iff, coe_sphereChartInvFun, map_smul, smul_eq_mul, map_add,
    kineticDeriv_sphere_self hp₁ w₀.2, (mem_tangentSpace_iff hp₁ w₀.1 z.1).mp z.2, add_zero,
    mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr (add_tangentSpace_ne_zero hp₁ w₀ z))

/-- Left inverse identity `sphereChartToFun w₀ (sphereChartInvFun w₀ z) = z`. -/
theorem sphereChartToFun_sphereChartInvFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w₀.1) : sphereChartToFun hp₁ w₀ (sphereChartInvFun hp₁ w₀ z) = z := by
  ext x; rw [coe_sphereChartToFun_of_mem hp₁ (sphereChartInvFun_mem_sphereChartDomain hp₁ w₀ z),
    coe_sphereChartInvFun, map_smul, smul_eq_mul, map_add, kineticDeriv_sphere_self hp₁ w₀.2,
    (mem_tangentSpace_iff hp₁ w₀.1 z.1).mp z.2, add_zero, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (add_tangentSpace_ne_zero hp₁ w₀ z)), one_smul,
    add_sub_cancel_left]

/-- Right inverse identity `sphereChartInvFun w₀ (sphereChartToFun w₀ w) = w`. -/
theorem sphereChartInvFun_sphereChartToFun {w₀ w : Metric.sphere (0 : EnergySpace N V p hp hV) 1}
    (hw : w ∈ sphereChartDomain hp₁ w₀) :
    sphereChartInvFun hp₁ w₀ (sphereChartToFun hp₁ w₀ w) = w := by
  ext x; have ht : 0 < kineticDeriv hp₁ w₀.1 w.1 := (mem_sphereChartDomain_iff hp₁ w₀ w).mp hw
  have hsum : w₀.1 + (sphereChartToFun hp₁ w₀ w).1 = (kineticDeriv hp₁ w₀.1 w.1)⁻¹ • w.1 := by
    rw [coe_sphereChartToFun_of_mem hp₁ hw, add_sub_cancel]
  rw [coe_sphereChartInvFun, hsum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
    mem_sphere_zero_iff_norm.mp w.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- Continuity of `sphereChartInvFun hp₁ w₀`. -/
theorem continuous_sphereChartInvFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    Continuous (sphereChartInvFun hp₁ w₀) := by
  refine Continuous.subtype_mk ?_ _
  have hadd : Continuous (fun z : tangentSpace hp₁ w₀.1 ↦ w₀.1 + z.1) :=
    continuous_const.add continuous_subtype_val
  exact (hadd.norm.inv₀ fun z ↦ norm_ne_zero_iff.mpr (add_tangentSpace_ne_zero hp₁ w₀ z)).smul hadd

/-- Continuity of `sphereChartToFun hp₁ w₀` on `sphereChartDomain hp₁ w₀`. -/
theorem continuousOn_sphereChartToFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    ContinuousOn (sphereChartToFun hp₁ w₀) (sphereChartDomain hp₁ w₀) := by
  have hcont : ContinuousOn (fun w : Metric.sphere (0 : EnergySpace N V p hp hV) 1 ↦
      tangentProj hp₁ w₀ ((kineticDeriv hp₁ w₀.1 w.1)⁻¹ • w.1 - w₀.1))
      (sphereChartDomain hp₁ w₀) :=
    (tangentProj hp₁ w₀).continuous.continuousOn.comp (((((kineticDeriv hp₁ w₀.1).continuous.comp
      continuous_subtype_val).continuousOn.inv₀ fun w hw ↦
        ((mem_sphereChartDomain_iff hp₁ w₀ w).mp hw).ne').smul
      continuous_subtype_val.continuousOn).sub continuousOn_const) (Set.mapsTo_univ _ _)
  refine hcont.congr fun w hw ↦ ?_
  ext x; rw [coe_sphereChartToFun_of_mem hp₁ hw, tangentProj_apply, map_sub, map_smul, smul_eq_mul,
    inv_mul_cancel₀ ((mem_sphereChartDomain_iff hp₁ w₀ w).mp hw).ne',
    kineticDeriv_sphere_self hp₁ w₀.2, sub_self, zero_smul, sub_zero]

/-- Norm-canceling formula for chart transitions on the unit sphere `S`. -/
theorem sphereTransition_eq {w₁ w₂ : Metric.sphere (0 : EnergySpace N V p hp hV) 1}
    {z : tangentSpace hp₁ w₁.1} (hz : sphereChartInvFun hp₁ w₁ z ∈ sphereChartDomain hp₁ w₂) :
    (sphereChartToFun hp₁ w₂ (sphereChartInvFun hp₁ w₁ z) : EnergySpace N V p hp hV) =
      (kineticDeriv hp₁ w₂.1 (w₁.1 + z.1))⁻¹ • (w₁.1 + z.1) - w₂.1 := by
  rw [coe_sphereChartToFun_of_mem hp₁ hz, coe_sphereChartInvFun, map_smul, smul_eq_mul, mul_inv,
    inv_inv, smul_smul, mul_right_comm ‖w₁.1 + z.1‖ _ _,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (add_tangentSpace_ne_zero hp₁ w₁ z)), one_mul]

/-- Chart transition maps on `S` are $C^\infty$ (`ContDiffOn ℝ ⊤`) for every `1 < p < ∞`. -/
theorem contDiffOn_sphereTransition (w₁ w₂ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    ContDiffOn ℝ ⊤
      (fun z : tangentSpace hp₁ w₁.1 ↦ sphereChartToFun hp₁ w₂ (sphereChartInvFun hp₁ w₁ z))
      {z : tangentSpace hp₁ w₁.1 | sphereChartInvFun hp₁ w₁ z ∈ sphereChartDomain hp₁ w₂} := by
  let A : tangentSpace hp₁ w₁.1 → EnergySpace N V p hp hV := fun z ↦ w₁.1 + z.1
  have hA : ContDiff ℝ ⊤ A := contDiff_const.add (tangentSpace hp₁ w₁.1).subtypeL.contDiff
  let denom : tangentSpace hp₁ w₁.1 → ℝ := fun z ↦ kineticDeriv hp₁ w₂.1 (w₁.1 + z.1)
  have hne : ∀ z ∈ {z : tangentSpace hp₁ w₁.1 |
      sphereChartInvFun hp₁ w₁ z ∈ sphereChartDomain hp₁ w₂}, denom z ≠ 0 := fun z hz ↦ by
    rw [Set.mem_ofPred_eq, mem_sphereChartDomain_iff, coe_sphereChartInvFun, map_smul,
      smul_eq_mul] at hz; exact right_ne_zero_of_mul hz.ne'
  have hambient : ContDiffOn ℝ ⊤ (fun z : tangentSpace hp₁ w₁.1 ↦
      tangentProj hp₁ w₂ ((denom z)⁻¹ • A z - w₂.1))
      {z | sphereChartInvFun hp₁ w₁ z ∈ sphereChartDomain hp₁ w₂} :=
    (tangentProj hp₁ w₂).contDiff.comp_contDiffOn
      (((((kineticDeriv hp₁ w₂.1).contDiff.comp hA).contDiffOn.inv hne).smul hA.contDiffOn).sub
        contDiffOn_const)
  refine hambient.congr fun z hz ↦ Subtype.ext ?_
  have htan : (denom z)⁻¹ • A z - w₂.1 ∈ tangentSpace hp₁ w₂.1 := by
    rw [mem_tangentSpace_iff, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ (hne z hz),
      kineticDeriv_sphere_self hp₁ w₂.2, sub_self]
  rw [tangentProj_apply, (mem_tangentSpace_iff hp₁ w₂.1 _).mp htan, zero_smul, sub_zero,
    ← sphereTransition_eq hp₁ hz]

end

/-- Restriction $\Psi = \hat{\Psi}|_S$ of the reduced Nehari functional to the unit sphere `S`. -/
def spherePsi (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) : ℝ :=
  hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w.1

/-- Manifold tangent derivative $\Psi'(w) : T_w S \to \mathbb{R}$, given by
`‖hatNehariProj w‖ * Φ'(hatNehariProj w)` restricted to `T_w S`. -/
def spherePsiDeriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) : tangentSpace hp₁ w.1 →L[ℝ] ℝ :=
  (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ •
    energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1)).comp
    (tangentSpace hp₁ w.1).subtypeL

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Unfolding formula for `spherePsi`. -/
theorem spherePsi_def (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 w = hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 := by rfl

/-- Local chart expression `spherePsi (sphereChartInvFun w₀ z) = hatPsi (w₀ + z)`. -/
theorem spherePsi_comp_invFun_eq (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w₀.1) :
    spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w₀ z) =
      hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w₀.1 + z.1) := by
  rw [spherePsi_def, coe_sphereChartInvFun, hatPsi_smul hp₁ hV_lb hA1 hA3 hA4 hA5
    (inv_pos.mpr (norm_pos_iff.mpr (add_tangentSpace_ne_zero hp₁ w₀ z)))]

/-- `spherePsi` is $C^1$ in every stereographic chart `sphereChartInvFun w₀`. -/
theorem contDiff_spherePsi_comp_invFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    ContDiff ℝ 1 (fun z : tangentSpace hp₁ w₀.1 ↦
      spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w₀ z)) := by
  rw [show (fun z : tangentSpace hp₁ w₀.1 ↦
      spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w₀ z)) =
      fun z ↦ hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w₀.1 + z.1) from
    funext (spherePsi_comp_invFun_eq hp₁ hV_lb hA1 hA3 hA4 hA5 w₀), ← contDiffOn_univ]
  exact (contDiffOn_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5).comp
    ((contDiff_const.add (tangentSpace hp₁ w₀.1).subtypeL.contDiff).of_le le_top).contDiffOn
    fun z _ ↦ add_tangentSpace_ne_zero hp₁ w₀ z

/-- Unfolding formula for `spherePsiDeriv`. -/
theorem spherePsiDeriv_def (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w =
      (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ •
        energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1)).comp
        (tangentSpace hp₁ w.1).subtypeL := by rfl

/-- Evaluation formula `spherePsiDeriv w z = ‖hatNehariProj w‖ * Φ'(hatNehariProj w) z`. -/
@[simp] theorem spherePsiDeriv_apply (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (z : tangentSpace hp₁ w.1) :
    spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w z =
      ‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ *
        energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1)
          z.1 := by rfl

/-- Chart derivative of `spherePsi ∘ sphereChartInvFun w₀` at `z = 0` equals `spherePsiDeriv w₀`.
-/
theorem hasFDerivAt_spherePsi_comp_invFun (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    HasFDerivAt (fun z : tangentSpace hp₁ w₀.1 ↦
      spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w₀ z))
      (spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w₀) 0 := by
  rw [show (fun z : tangentSpace hp₁ w₀.1 ↦
      spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphereChartInvFun hp₁ w₀ z)) =
      fun z ↦ hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w₀.1 + z.1) from
    funext (spherePsi_comp_invFun_eq hp₁ hV_lb hA1 hA3 hA4 hA5 w₀),
    hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hhat := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (hasFDerivAt_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero w₀.2))) hc
  have htend : Tendsto (fun z : tangentSpace hp₁ w₀.1 ↦ z.1) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.continuousAt
  filter_upwards [htend.eventually hhat] with z hz
  have hz' : ‖hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w₀.1 + z.1) -
      hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w₀.1 -
      hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w₀.1 z.1‖ ≤ c * ‖z‖ := hz
  simpa only [zero_add, ZeroMemClass.coe_zero, add_zero, spherePsiDeriv_apply, hatPsiDeriv_apply,
    mem_sphere_zero_iff_norm.mp w₀.2, div_one, id_eq] using hz'

end

/-- Canonical reference point `‖δ_0‖⁻¹ • δ_0` on the unit sphere `S`. -/
def sphereBasePoint (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) : Metric.sphere (0 : EnergySpace N V p hp hV) 1 :=
  let e₀ := deltaE N V p hp hV 0
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EnergySpace N V p hp hV ↦ u 0) h0
    simp [e₀] at h1
  ⟨‖e₀‖⁻¹ • e₀, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]⟩

/-- Model Banach space `T_{w_0} S` for the unit sphere `S` in `E`. -/
abbrev SphereModelSpace (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p) (hp₁ : 1 < p)
    (hV : ∀ x, 0 < V x) :=
  tangentSpace hp₁ (sphereBasePoint N V p hp hV).1

/-- Continuous linear equivalence between any tangent hyperplane `T_w S` (`w ∈ S`) and the
reference model space `SphereModelSpace`. -/
def tangentEquivModel (hp₁ : 1 < p) (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    tangentSpace hp₁ w.1 ≃L[ℝ] SphereModelSpace N V p hp hp₁ hV := by
  classical
  let w₀ := sphereBasePoint N V p hp hV
  by_cases hsub : ∀ z : tangentSpace hp₁ w.1, z.1 ∈ SphereModelSpace N V p hp hp₁ hV
  · have hrel : ∀ x : EnergySpace N V p hp hV,
        kineticDeriv hp₁ w₀.1 x = kineticDeriv hp₁ w.1 x * kineticDeriv hp₁ w₀.1 w.1 := fun x ↦ by
      have hmem : x - kineticDeriv hp₁ w.1 x • w.1 ∈ tangentSpace hp₁ w.1 := by
        rw [mem_tangentSpace_iff, map_sub, map_smul, smul_eq_mul,
          kineticDeriv_sphere_self hp₁ w.2, mul_one, sub_self]
      have h0 : kineticDeriv hp₁ w₀.1 (x - kineticDeriv hp₁ w.1 x • w.1) = 0 :=
        (mem_tangentSpace_iff hp₁ w₀.1 _).mp (hsub ⟨_, hmem⟩)
      rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    have hc_ne : kineticDeriv hp₁ w₀.1 w.1 ≠ 0 := fun hc0 ↦ by
      have h1 := hrel w₀.1
      rw [kineticDeriv_sphere_self hp₁ w₀.2, hc0, mul_zero] at h1
      exact one_ne_zero h1
    have hsup : ∀ u : SphereModelSpace N V p hp hp₁ hV, u.1 ∈ tangentSpace hp₁ w.1 := fun u ↦ by
      rw [mem_tangentSpace_iff]
      have hu0 : kineticDeriv hp₁ w₀.1 u.1 = 0 := (mem_tangentSpace_iff hp₁ w₀.1 u.1).mp u.2
      rw [hrel u.1] at hu0
      exact (mul_eq_zero.mp hu0).resolve_right hc_ne
    exact
      { toFun := fun z ↦ ⟨z.1, hsub z⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun u ↦ ⟨u.1, hsup u⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  · have hex : ∃ z : tangentSpace hp₁ w.1, kineticDeriv hp₁ w₀.1 z.1 ≠ 0 := by
      simpa only [SphereModelSpace, mem_tangentSpace_iff, not_forall] using hsub
    let z₀ := Classical.choose hex
    have hz₀ : kineticDeriv hp₁ w₀.1 z₀.1 ≠ 0 := Classical.choose_spec hex
    let a : EnergySpace N V p hp hV := (kineticDeriv hp₁ w₀.1 z₀.1)⁻¹ • z₀.1
    have ha_w : kineticDeriv hp₁ w.1 a = 0 := by
      dsimp [a]; rw [map_smul, smul_eq_mul, (mem_tangentSpace_iff hp₁ w.1 z₀.1).mp z₀.2, mul_zero]
    have ha_0 : kineticDeriv hp₁ w₀.1 a = 1 := by
      dsimp [a]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz₀]
    let b : EnergySpace N V p hp hV := w.1 - kineticDeriv hp₁ w₀.1 w.1 • a
    have hb_0 : kineticDeriv hp₁ w₀.1 b = 0 := by
      dsimp [b]; rw [map_sub, map_smul, smul_eq_mul, ha_0, mul_one, sub_self]
    have hb_w : kineticDeriv hp₁ w.1 b = 1 := by
      dsimp [b]; rw [map_sub, map_smul, smul_eq_mul, kineticDeriv_sphere_self hp₁ w.2,
        ha_w, mul_zero, sub_zero]
    let F : EnergySpace N V p hp hV →L[ℝ] EnergySpace N V p hp hV :=
      ContinuousLinearMap.id ℝ _ - (kineticDeriv hp₁ w₀.1).smulRight (a - b)
    let G : EnergySpace N V p hp hV →L[ℝ] EnergySpace N V p hp hV :=
      ContinuousLinearMap.id ℝ _ - (kineticDeriv hp₁ w.1).smulRight (b - a)
    have hF_mem : ∀ z : tangentSpace hp₁ w.1, F z.1 ∈ SphereModelSpace N V p hp hp₁ hV := fun z ↦ by
      rw [SphereModelSpace, mem_tangentSpace_iff]
      dsimp [F]; rw [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_sub, map_smul, map_sub, ha_0, hb_0, sub_zero,
        smul_eq_mul, mul_one, sub_self]
    have hG_mem : ∀ u : SphereModelSpace N V p hp hp₁ hV, G u.1 ∈ tangentSpace hp₁ w.1 := fun u ↦ by
      rw [mem_tangentSpace_iff]
      dsimp [G]; rw [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_sub, map_smul, map_sub, hb_w, ha_w, sub_zero,
        smul_eq_mul, mul_one, sub_self]
    exact
      { toFun := fun z ↦ ⟨F z.1, hF_mem z⟩
        map_add' := fun x y ↦ Subtype.ext (F.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (F.map_smul c x.1)
        invFun := fun u ↦ ⟨G u.1, hG_mem u⟩
        left_inv := fun z ↦ Subtype.ext <| by
          have hz_w : kineticDeriv hp₁ w.1 z.1 = 0 := (mem_tangentSpace_iff hp₁ w.1 z.1).mp z.2
          have hFz_w : kineticDeriv hp₁ w.1 (F z.1) = kineticDeriv hp₁ w₀.1 z.1 := by
            dsimp [F]; rw [sub_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.smulRight_apply, map_sub, hz_w, map_smul, map_sub, ha_w, hb_w,
              smul_eq_mul]
            ring
          dsimp [G]; rw [sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, hFz_w]
          dsimp [F]; rw [sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply]
          ext x; simp; ring
        right_inv := fun u ↦ Subtype.ext <| by
          have hu_0 : kineticDeriv hp₁ w₀.1 u.1 = 0 := (mem_tangentSpace_iff hp₁ w₀.1 u.1).mp u.2
          have hGu_0 : kineticDeriv hp₁ w₀.1 (G u.1) = kineticDeriv hp₁ w.1 u.1 := by
            dsimp [G]; rw [sub_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.smulRight_apply, map_sub, hu_0, map_smul, map_sub, hb_0, ha_0,
              smul_eq_mul]
            ring
          dsimp [F]; rw [sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, hGu_0]
          dsimp [G]; rw [sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply]
          ext x; simp; ring
        continuous_toFun := Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (G.continuous.comp continuous_subtype_val) _ }

/-- Stereographic `OpenPartialHomeomorph` chart at `w₀ ∈ S` modeled on `SphereModelSpace`. -/
def sphereOpenPartialHomeomorph (hp₁ : 1 < p)
    (w₀ : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    OpenPartialHomeomorph (Metric.sphere (0 : EnergySpace N V p hp hV) 1)
      (SphereModelSpace N V p hp hp₁ hV) where
  toFun w := tangentEquivModel hp₁ w₀ (sphereChartToFun hp₁ w₀ w)
  invFun u := sphereChartInvFun hp₁ w₀ ((tangentEquivModel hp₁ w₀).symm u)
  source := sphereChartDomain hp₁ w₀
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := sphereChartInvFun_mem_sphereChartDomain hp₁ w₀ _
  left_inv' _ hw := by
    rw [ContinuousLinearEquiv.symm_apply_apply, sphereChartInvFun_sphereChartToFun hp₁ hw]
  right_inv' _ _ := by
    rw [sphereChartToFun_sphereChartInvFun, ContinuousLinearEquiv.apply_symm_apply]
  open_source := isOpen_sphereChartDomain hp₁ w₀
  open_target := isOpen_univ
  continuousOn_toFun := (tangentEquivModel hp₁ w₀).continuous.comp_continuousOn
    (continuousOn_sphereChartToFun hp₁ w₀)
  continuousOn_invFun := ((continuous_sphereChartInvFun hp₁ w₀).comp
    (tangentEquivModel hp₁ w₀).symm.continuous).continuousOn

/-- Mathlib `ChartedSpace` structure on the unit sphere `S ⊂ E` modeled on `SphereModelSpace`. -/
@[instance_reducible]
def sphereChartedSpace (hp₁ : 1 < p) :
    ChartedSpace (SphereModelSpace N V p hp hp₁ hV)
      (Metric.sphere (0 : EnergySpace N V p hp hV) 1) where
  atlas := Set.range (sphereOpenPartialHomeomorph hp₁)
  chartAt := sphereOpenPartialHomeomorph hp₁
  mem_chart_source w := self_mem_sphereChartDomain hp₁ w
  chart_mem_atlas w := ⟨w, rfl⟩

/-- The unit sphere `S ⊂ E` equipped with `sphereChartedSpace hp₁` is a `C^n` Banach manifold
(`IsManifold`) for every smoothness order `n` (including `C^∞`). -/
theorem isManifold_sphere (hp₁ : 1 < p) (n : WithTop ℕ∞) :
    let _ : ChartedSpace (SphereModelSpace N V p hp hp₁ hV)
      (Metric.sphere (0 : EnergySpace N V p hp hV) 1) := sphereChartedSpace hp₁
    IsManifold 𝓘(ℝ, SphereModelSpace N V p hp hp₁ hV) n
      (Metric.sphere (0 : EnergySpace N V p hp hV) 1) := by
  intro _
  refine isManifold_of_contDiffOn 𝓘(ℝ, SphereModelSpace N V p hp hp₁ hV) n
    (Metric.sphere (0 : EnergySpace N V p hp hV) 1) fun e e' he he' ↦ ?_
  obtain ⟨w₁, rfl⟩ := he
  obtain ⟨w₂, rfl⟩ := he'
  have hcomp : ContDiffOn ℝ n
      (fun u : SphereModelSpace N V p hp hp₁ hV ↦
        tangentEquivModel hp₁ w₂ (sphereChartToFun hp₁ w₂
          (sphereChartInvFun hp₁ w₁ ((tangentEquivModel hp₁ w₁).symm u))))
      {u : SphereModelSpace N V p hp hp₁ hV |
        sphereChartInvFun hp₁ w₁ ((tangentEquivModel hp₁ w₁).symm u) ∈
          sphereChartDomain hp₁ w₂} :=
    ((tangentEquivModel hp₁ w₂).contDiff.comp_contDiffOn
      ((contDiffOn_sphereTransition hp₁ w₁ w₂).comp
        (tangentEquivModel hp₁ w₁).symm.contDiff.contDiffOn fun _ hu ↦ hu)).of_le le_top
  exact (hcomp.congr fun _ _ ↦ rfl).mono fun _ hu ↦ hu.1.2

/-- Manifold $C^1$ regularity (`ContMDiff`) of $\Psi = \hat{\Psi}|_S$ on the Banach manifold `S`. -/
theorem contMDiff_spherePsi (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    let _ : ChartedSpace (SphereModelSpace N V p hp hp₁ hV)
      (Metric.sphere (0 : EnergySpace N V p hp hV) 1) := sphereChartedSpace hp₁
    ContMDiff 𝓘(ℝ, SphereModelSpace N V p hp hp₁ hV) 𝓘(ℝ, ℝ) 1
      (spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5) := by
  intro _
  have : IsManifold 𝓘(ℝ, SphereModelSpace N V p hp hp₁ hV) 1
      (Metric.sphere (0 : EnergySpace N V p hp hV) 1) :=
    isManifold_sphere (N := N) (V := V) (p := p) (hp := hp) (hV := hV) hp₁ 1
  rw [contMDiff_iff]
  refine ⟨?_, fun w _ ↦ ?_⟩
  · have hΨ_eq : spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 =
        fun w : Metric.sphere (0 : EnergySpace N V p hp hV) 1 ↦
          hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 :=
      funext (spherePsi_def hp₁ hV_lb hA1 hA3 hA4 hA5)
    rw [hΨ_eq]
    exact (contDiffOn_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5).continuousOn.comp_continuous
      continuous_subtype_val fun w ↦ sphere_ne_zero w.2
  · have hchart : ContDiff ℝ 1
        (fun u : SphereModelSpace N V p hp hp₁ hV ↦
          spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5
            (sphereChartInvFun hp₁ w ((tangentEquivModel hp₁ w).symm u))) :=
      (contDiff_spherePsi_comp_invFun hp₁ hV_lb hA1 hA3 hA4 hA5 w).comp
        (tangentEquivModel hp₁ w).symm.contDiff
    exact hchart.contDiffOn.congr fun _ _ ↦ rfl

end TangentSpaceAndCharts

section CoercivityOnNehari

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

private lemma exists_ne_zero_of_ne_zero {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    ∃ x : LatticeVertex N, w x ≠ 0 := by
  by_contra! hz; exact hw (EnergySpace.ext (funext hz))

private lemma tsum_antideriv_le_of_eps (hp₁ : 1 < p) {V₁ q ε C : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x) (hq : p < q) (hε : 0 < ε) (hC : 0 < C)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hbound : ∀ x s, |f x s| ≤ ε * |s| ^ (p - 1) + C * |s| ^ (q - 1))
    (u : EnergySpace N V p hp hV) :
    |potentialEnergy f u| ≤ (ε / p) * V₁⁻¹ * ‖u‖ ^ p +
      (C / p) * ‖(⟨⇑u, (lp_embedding hp hq.le (memℓp_energySpace hp₁ hV₁ hVb u)).1⟩ :
        lpReal (LatticeVertex N) q)‖ ^ q := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq0 : 0 < q := hp0.trans hq
  have hmem_p := memℓp_energySpace hp₁ hV₁ hVb u
  let uq : lpReal (LatticeVertex N) q := ⟨⇑u, (lp_embedding hp hq.le hmem_p).1⟩
  have hsum_p : Summable (fun x : LatticeVertex N ↦ |u x| ^ p) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem_p.summable ((ENNReal.toReal_ofReal hp0.le).symm ▸ hp0)
  have hsum_q : Summable (fun x : LatticeVertex N ↦ |u x| ^ q) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      uq.2.summable ((ENNReal.toReal_ofReal hq0.le).symm ▸ hq0)
  have hsum_ant := summable_antideriv hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 u
  have htsum_abs : |potentialEnergy f u| ≤
      ∑' x : LatticeVertex N, (1 / p) * (ε * |u x| ^ p + C * |u x| ^ q) := by
    rw [potentialEnergy_def, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum_ant.norm).trans (hsum_ant.norm.tsum_le_tsum
      (fun x ↦ by simpa [Real.norm_eq_abs] using (antideriv_abs_le_of_growth hp₁ hq hC.le
        ((assumptionA1_def N p f).mp hA1).1 hbound x (u x)).2)
      (((hsum_p.mul_left ε).add (hsum_q.mul_left C)).mul_left _))
  rw [tsum_mul_left, (hsum_p.mul_left ε).tsum_add (hsum_q.mul_left C), tsum_mul_left,
    tsum_mul_left, ← lpReal_rpow_eq_tsum hq0 u uq.2] at htsum_abs
  have hp_le := tsum_abs_rpow_le_energy hp₁ le_rfl hV₁ hVb u
  rw [div_self hp0.ne', Real.rpow_neg_one] at hp_le
  exact htsum_abs.trans (by
    calc (1 / p) * (ε * ∑' x, |u x| ^ p + C * ‖uq‖ ^ q)
        ≤ (1 / p) * (ε * (V₁⁻¹ * ‖u‖ ^ p) + C * ‖uq‖ ^ q) := by gcongr
      _ = _ := by ring)

private lemma coercivity_case_lq_zero (hp₁ : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) {u : ℕ → EnergySpace N V p hp hV}
    (hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f)) {d : ℝ}
    (hu_bdd : ∀ n, energyFunctional f (u n) ≤ d) {q : ℝ} (hq : p < q)
    (hq_spec : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (x : LatticeVertex N) (s : ℝ),
      |f x s| ≤ ε * |s| ^ (p - 1) + C * |s| ^ (q - 1))
    {V₁ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x)
    (hvq_zero : Tendsto (fun n ↦ ‖(⟨⇑(‖u n‖⁻¹ • u n), (lp_embedding hp hq.le
      (memℓp_energySpace hp₁ hV₁ hVb (‖u n‖⁻¹ • u n))).1⟩ : lpReal (LatticeVertex N) q)‖)
      atTop (𝓝 0)) : False := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq0 : 0 < q := hp0.trans hq
  let v : ℕ → EnergySpace N V p hp hV := fun n ↦ ‖u n‖⁻¹ • u n
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (TauCeti.mem_nehariManifold_iff.mp (hu_neh n)).1)]
  let lam : ℝ := (p * max (d + 1) 1) ^ (1 / p)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (mul_pos hp0 (lt_max_of_lt_right zero_lt_one)) _
  have hlam_p : (1 / p) * lam ^ p = max (d + 1) 1 := by
    dsimp [lam]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    field_simp [hp0.ne']
  have hpot_zero : Tendsto (fun n ↦ potentialEnergy f (lam • v n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε' hε'
    let ε : ℝ := p * (ε' / 2) * V₁ / lam ^ p; have hε : 0 < ε := by positivity
    obtain ⟨C, hC, hbound⟩ := hq_spec ε hε
    have hlam_vq : Tendsto (fun n ↦ (C / p) * (lam ^ q * ‖(⟨⇑(v n), (lp_embedding hp hq.le
        (memℓp_energySpace hp₁ hV₁ hVb (v n))).1⟩ : lpReal (LatticeVertex N) q)‖ ^ q))
        atTop (𝓝 0) := by
      simpa [v, Real.zero_rpow hq0.ne'] using
        (((hvq_zero.rpow_const (Or.inr hq0.le)).const_mul (lam ^ q)).const_mul (C / p))
    filter_upwards [hlam_vq.eventually (Iio_mem_nhds (half_pos hε'))] with n hn
    have hant := tsum_antideriv_le_of_eps hp₁ hV₁ hVb hq hε hC hA1 hA3 hbound (lam • v n)
    have hnorm_lam : ‖lam • v n‖ ^ p = lam ^ p := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, hv_norm n, mul_one]
    have hq_norm_lam : ‖(⟨⇑(lam • v n), (lp_embedding hp hq.le
        (memℓp_energySpace hp₁ hV₁ hVb (lam • v n))).1⟩ : lpReal (LatticeVertex N) q)‖ ^ q =
        lam ^ q * ‖(⟨⇑(v n), (lp_embedding hp hq.le
        (memℓp_energySpace hp₁ hV₁ hVb (v n))).1⟩ : lpReal (LatticeVertex N) q)‖ ^ q := by
      rw [lpReal_rpow_eq_tsum hq0, lpReal_rpow_eq_tsum hq0, ← tsum_mul_left]
      exact tsum_congr fun x ↦ by
        rw [EnergySpace.smul_apply, abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg _)]
    rw [hnorm_lam, hq_norm_lam] at hant
    have heps_part : (ε / p) * V₁⁻¹ * lam ^ p = ε' / 2 := by
      dsimp [ε]; field_simp [hp0.ne', hV₁.ne', (Real.rpow_pos_of_pos hlam p).ne']
    rw [dist_zero_right, Real.norm_eq_abs]; linarith [heps_part]
  have hphi_lim : Tendsto (fun n ↦ energyFunctional f (lam • v n)) atTop
      (𝓝 ((1 / p) * lam ^ p)) := by
    rw [show (fun n ↦ energyFunctional f (lam • v n)) =
        fun n ↦ (1 / p) * lam ^ p - potentialEnergy f (lam • v n) from funext fun n ↦ by
      rw [energyFunctional_def, kineticEnergy_def, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
        hv_norm n, mul_one]]
    simpa using tendsto_const_nhds.sub hpot_zero
  have hle_d : ∀ n, energyFunctional f (lam • v n) ≤ d := fun n ↦ by
    have hv_eq : hatNehariProj hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 hA4 hA5 (v n) = u n := by
      dsimp [v]; rw [hatNehariProj_smul hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 hA4 hA5 (inv_pos.mpr
        (norm_pos_iff.mpr (TauCeti.mem_nehariManifold_iff.mp (hu_neh n)).1)),
        hatNehariProj_eq_self_of_mem_nehariManifold hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 hA4 hA5 (hu_neh n)]
    calc energyFunctional f (lam • v n)
        ≤ rayEnergy f (v n) (rayScale hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 hA4 hA5 (v n)) := by
          rw [← rayEnergy_def]
          exact rayEnergy_le_rayScale hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 hA4 hA5 (v n) hlam.le
      _ = energyFunctional f (u n) := by rw [rayEnergy_def, ← hatNehariProj_def, hv_eq]
      _ ≤ d := hu_bdd n
  linarith [le_of_tendsto hphi_lim (Eventually.of_forall hle_d), le_max_left (d + 1) 1, hlam_p]

/-- Coercivity of `Φ` on the Nehari manifold `N`: if `u n ∈ N` and `‖u n‖ → ∞`, then
`Φ (u n) → ∞`. -/
theorem tendsto_energyFunctional_nehariManifold {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    {u : ℕ → EnergySpace N V p hp hV}
    (hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f))
    (hu_norm : Tendsto (fun n ↦ ‖u n‖) atTop atTop) :
    Tendsto (fun n ↦ energyFunctional f (u n)) atTop atTop := by
  by_contra hnot; rw [Filter.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨d, hd_freq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_le⟩ :=
    extraction_forall_of_frequently (fun _ : ℕ ↦ hd_freq.mono fun _ h ↦ h.le)
  let u' : ℕ → EnergySpace N V p hp hV := u ∘ φ
  have hu'_neh : ∀ n, u' n ∈ TauCeti.nehariManifold (energyFunctional f) := fun n ↦ hu_neh (φ n)
  have hu'_norm : Tendsto (fun n ↦ ‖u' n‖) atTop atTop := hu_norm.comp hφ_mono.tendsto_atTop
  obtain ⟨V₁, _, hV₁, hVb⟩ := exists_bounds_of_assumptionA2 hA2
  obtain ⟨hT, hperV, hperf, _⟩ := (assumptionA2_def N T V f).mp hA2
  have hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x := ⟨V₁, hV₁, fun x ↦ (hVb x).1⟩
  obtain ⟨q, hq, hq_spec⟩ := lemma_epsilon hp₁ hA1 hA3
  let v : ℕ → EnergySpace N V p hp hV := fun n ↦ ‖u' n‖⁻¹ • u' n
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (TauCeti.mem_nehariManifold_iff.mp (hu'_neh n)).1)]
  let vq : ℕ → lpReal (LatticeVertex N) q := fun n ↦
    ⟨⇑(v n), (lp_embedding hp hq.le (memℓp_energySpace hp₁ hV₁ (fun x ↦ (hVb x).1) (v n))).1⟩
  by_cases hvq_zero : Tendsto (fun n ↦ ‖vq n‖) atTop (𝓝 0)
  · exact coercivity_case_lq_zero hp₁ hA1 hA3 hA4 hA5 hu'_neh hφ_le hq
      hq_spec hV₁ (fun x ↦ (hVb x).1) hvq_zero
  · rw [Metric.tendsto_atTop] at hvq_zero; push Not at hvq_zero
    obtain ⟨A, hA, hfreq_A⟩ := hvq_zero
    obtain ⟨σ₁, hσ₁_mono, hσ₁_ge⟩ := extraction_forall_of_frequently
      (fun _ : ℕ ↦ (frequently_atTop.mpr hfreq_A).mono fun _ h ↦ by
        simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (lp.norm_nonneg' _)] using h)
    have hp0 : 0 < p := zero_lt_one.trans hp₁; have hq0 : 0 < q := hp0.trans hq
    have hqp : 0 < q - p := sub_pos.mpr hq
    let vp_bd : ℝ := V₁ ^ (-(1 / p)); have hvp_bd : 0 < vp_bd := Real.rpow_pos_of_pos hV₁ _
    let B : ℝ := (A / vp_bd ^ (p / q)) ^ (q / (q - p)); have hB : 0 < B := by positivity
    have hy_ex : ∀ k, ∃ y : LatticeVertex N, B / 2 ≤ |v (σ₁ k) y| := fun k ↦ by
      let w := v (σ₁ k); have hmem_p := memℓp_energySpace hp₁ hV₁ (fun x ↦ (hVb x).1) w
      let wp : lpReal (LatticeVertex N) p := ⟨⇑w, hmem_p⟩
      let winf : lp (fun _ : LatticeVertex N ↦ ℝ) ∞ := ⟨⇑w, (lp_embedding hp hq.le hmem_p).2.1⟩
      have hwp_le : ‖wp‖ ≤ vp_bd := by
        have h1 := tsum_abs_rpow_le_energy hp₁ le_rfl hV₁ (fun x ↦ (hVb x).1) w
        rw [← lpReal_rpow_eq_tsum hp0 w hmem_p, hv_norm (σ₁ k), Real.one_rpow, mul_one,
          div_self hp0.ne', Real.rpow_neg_one] at h1
        exact (Real.rpow_le_rpow_iff (lp.norm_nonneg' wp) hvp_bd.le hp0).mp (by
          dsimp [vp_bd]; rwa [← Real.rpow_mul hV₁.le, neg_mul, one_div_mul_cancel hp0.ne',
            Real.rpow_neg_one])
      have hpow_le : A ≤ ‖winf‖ ^ ((q - p) / q) * vp_bd ^ (p / q) :=
        (hσ₁_ge k).trans ((lp_interpolation_rpow hp hq wp).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (lp.norm_nonneg' wp) hwp_le (div_nonneg hp0.le hq0.le))
          (Real.rpow_nonneg (lp.norm_nonneg' winf) _)))
      have hrpow := Real.rpow_le_rpow (by positivity)
        ((div_le_iff₀ (Real.rpow_pos_of_pos hvp_bd _)).mpr hpow_le) (div_nonneg hq0.le hqp.le)
      rw [← Real.rpow_mul (lp.norm_nonneg' winf),
        show ((q - p) / q) * (q / (q - p)) = 1 by field_simp [hq0.ne', hqp.ne'],
        Real.rpow_one] at hrpow
      by_contra! hall
      have hle : ‖winf‖ ≤ B / 2 := lp.norm_le_of_forall_le (half_pos hB).le fun y ↦ (hall y).le
      linarith
    choose y hy_ge using hy_ex
    choose m hm_omega using fun k ↦ exists_shift_mem_periodicOmega hT (y k)
    let v_tilde : ℕ → EnergySpace N V p hp hV := fun k ↦ shiftEnergy hperV (m k) (v (σ₁ k))
    let u_tilde : ℕ → EnergySpace N V p hp hV := fun k ↦ shiftEnergy hperV (m k) (u' (σ₁ k))
    let z : ℕ → LatticeVertex N := fun k ↦ y k - (T : ℤ) • m k
    have : Finite (periodicOmega N T) := (finite_periodicOmega N T).to_subtype
    obtain ⟨⟨x₀, _⟩, hx₀_inf⟩ := Finite.exists_infinite_fiber
      (fun k : ℕ ↦ (⟨z k, hm_omega k⟩ : periodicOmega N T))
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := extraction_forall_of_frequently (fun _ : ℕ ↦
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp (by
        simpa [Set.preimage, Subtype.ext_iff] using hx₀_inf)))
    obtain ⟨v_lim, σ₂, hσ₂_mono, _, hv_pt⟩ := energySpace_weak_subseq hp₁ hV₁ hVb
      (u := fun j ↦ v_tilde (τ j)) ⟨1, fun j ↦ by
        dsimp [v_tilde]; rw [LinearIsometryEquiv.norm_map, hv_norm]⟩
    have hv_x₀_ge : ∀ j, B / 2 ≤ |v_tilde (τ j) (z (τ j))| := fun j ↦ by
      dsimp [v_tilde, z]; rw [shiftEnergy_apply, sub_add_cancel]; exact hy_ge (τ j)
    have hv_x₀_lim : B / 2 ≤ |v_lim x₀| := ge_of_tendsto (hv_pt x₀).abs
      (Eventually.of_forall fun k ↦ by simpa only [hτ_eq (σ₂ k)] using hv_x₀_ge (σ₂ k))
    have hu_x₀_tendsto : Tendsto (fun k ↦ |u_tilde (τ (σ₂ k)) x₀|) atTop atTop := by
      have heq : (fun k ↦ |u_tilde (τ (σ₂ k)) x₀|) =
          fun k ↦ ‖u' (σ₁ (τ (σ₂ k)))‖ * |v_tilde (τ (σ₂ k)) x₀| := by
        ext k; dsimp [u_tilde, v_tilde, v]
        rw [shiftEnergy_apply, shiftEnergy_apply, EnergySpace.smul_apply, abs_mul, abs_inv,
          abs_norm, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr
            (TauCeti.mem_nehariManifold_iff.mp (hu'_neh _)).1), one_mul]
      rw [heq]; exact (hu'_norm.comp (hσ₁_mono.tendsto_atTop.comp
        (hτ_mono.tendsto_atTop.comp hσ₂_mono.tendsto_atTop))).atTop_mul_pos
        (lt_of_lt_of_le (half_pos hB) hv_x₀_lim) (hv_pt x₀).abs
    let M : ℝ := (1 / p + 1) / (B / 2) ^ p
    obtain ⟨R, _, hR⟩ := (assumptionA5_def N p f).mp hA5 M
    obtain ⟨k, hk_x₀, hk_R⟩ := ((Eventually.of_forall fun k ↦ by
      simpa only [hτ_eq (σ₂ k)] using hv_x₀_ge (σ₂ k)).and
      (hu_x₀_tendsto.eventually_ge_atTop R)).exists
    set U := u_tilde (τ (σ₂ k)); set V_u := v_tilde (τ (σ₂ k))
    have hU_neh : U ∈ TauCeti.nehariManifold (energyFunctional f) := by
      rw [mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3]
      have h0 := (mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3 _).mp
        (hu'_neh (σ₁ (τ (σ₂ k))))
      refine ⟨fun hU0 ↦ h0.1 ((shiftEnergy hperV _).map_eq_zero_iff.mp hU0), ?_⟩
      have hed := energyDeriv_shift hp₁ hV_lb hperV hA1 hA3 hperf (m (τ (σ₂ k)))
        (u' (σ₁ (τ (σ₂ k)))) (u' (σ₁ (τ (σ₂ k))))
      have hed0 : energyDeriv hp₁ hV_lb hA1 hA3 (u' (σ₁ (τ (σ₂ k))))
          (u' (σ₁ (τ (σ₂ k)))) = 0 := by rw [energyDeriv_self, sub_eq_zero]; exact h0.2
      rwa [hed0, energyDeriv_self, sub_eq_zero] at hed
    have hU_pos : 0 < energyFunctional f U := by
      have hmem := (TauCeti.mem_nehariManifold_iff.mp hU_neh).2
      rw [fderiv_energyFunctional hp₁ hV_lb hA1 hA3] at hmem
      have hid := energyFunctional_sub_one_div_mul_deriv hp₁ hV_lb hA1 hA3 U
      rw [hmem, mul_zero, sub_zero] at hid
      obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_ne_zero (TauCeti.mem_nehariManifold_iff.mp hU_neh).1
      have h1 : Summable (fun x : LatticeVertex N ↦ (1 / p) * f x (U x) * U x) := by
        simpa [mul_assoc] using (summable_f_mul hp₁ hV_lb hA1 hA3 U U).mul_left (1 / p)
      rw [hid]; exact (sub_pos.mpr (lemma_f_antideriv hp₁ hA3 hA4 hy₀ y₀).2).trans_le
        ((h1.sub (summable_antideriv hp₁ hV_lb hA1 hA3 U)).le_tsum y₀ fun y _ ↦
          (eq_or_ne (U y) 0).elim (fun h0 ↦ by simp [h0])
            fun hny ↦ (sub_pos.mpr (lemma_f_antideriv hp₁ hA3 hA4 hny y).2).le)
    have hU_norm_pos : 0 < ‖U‖ := norm_pos_iff.mpr (TauCeti.mem_nehariManifold_iff.mp hU_neh).1
    have hant_le : antideriv f x₀ (U x₀) ≤ potentialEnergy f U := by
      rw [potentialEnergy_def]
      exact (summable_antideriv hp₁ hV_lb hA1 hA3 U).le_tsum x₀ fun x _ ↦
        (eq_or_ne (U x) 0).elim (fun h0 ↦ by simp [h0])
          fun hnx ↦ (lemma_f_antideriv hp₁ hA3 hA4 hnx x).1.le
    have hU_eq : |U x₀| = ‖U‖ * |V_u x₀| := by
      dsimp [U, V_u, u_tilde, v_tilde, v]
      rw [shiftEnergy_apply, shiftEnergy_apply, EnergySpace.smul_apply, abs_mul, abs_inv, abs_norm,
        (shiftEnergy hperV _).norm_map _, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr
          (TauCeti.mem_nehariManifold_iff.mp (hu'_neh (σ₁ (τ (σ₂ k))))).1), one_mul]
    have hA5_k := hR x₀ (U x₀) hk_R
    have hquot : 1 / p + 1 ≤ antideriv f x₀ (U x₀) / ‖U‖ ^ p := by
      have h1 : antideriv f x₀ (U x₀) / ‖U‖ ^ p =
          (antideriv f x₀ (U x₀) / |U x₀| ^ p) * |V_u x₀| ^ p := by
        rw [hU_eq, Real.mul_rpow (norm_nonneg U) (abs_nonneg _)]
        field_simp [(Real.rpow_pos_of_pos hU_norm_pos p).ne',
          (Real.rpow_pos_of_pos (lt_of_lt_of_le (half_pos hB) hk_x₀) p).ne']
      rw [h1]
      calc 1 / p + 1 = M * (B / 2) ^ p := by
            dsimp [M]; field_simp [(Real.rpow_pos_of_pos (half_pos hB) p).ne']
        _ ≤ _ := mul_le_mul hA5_k (Real.rpow_le_rpow (half_pos hB).le hk_x₀ hp0.le)
            (Real.rpow_nonneg (half_pos hB).le p) ((by dsimp [M]; positivity : 0 ≤ M).trans hA5_k)
    have hdiv_pos : 0 < energyFunctional f U / ‖U‖ ^ p :=
      div_pos hU_pos (Real.rpow_pos_of_pos hU_norm_pos p)
    have hdiv_eq : energyFunctional f U / ‖U‖ ^ p = 1 / p - potentialEnergy f U / ‖U‖ ^ p := by
      rw [energyFunctional_def, kineticEnergy_def, sub_div]
      congr 1; field_simp [(Real.rpow_pos_of_pos hU_norm_pos p).ne']
    have hpot_div := div_le_div_of_nonneg_right hant_le (Real.rpow_nonneg (norm_nonneg U) p)
    linarith

/-- Norm boundedness of bounded-energy sequences on the Nehari manifold `N`. -/
theorem bddAbove_norm_of_bddAbove_energyFunctional_nehariManifold {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    {u : ℕ → EnergySpace N V p hp hV}
    (hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f))
    {M : ℝ} (hu_bdd : ∀ n, energyFunctional f (u n) ≤ M) : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ n > m, (m : ℝ) + 1 ≤ ‖u n‖ := fun m ↦ by
    obtain ⟨n, hn⟩ := hnot (max ((m : ℝ) + 1) (∑ i ∈ Finset.range (m + 1), ‖u i‖ + 1))
    have hn_ge : m + 1 ≤ n := by
      by_contra! hlt
      have hle : ‖u n‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖u i‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)
      linarith [le_max_right ((m : ℝ) + 1) (∑ i ∈ Finset.range (m + 1), ‖u i‖ + 1)]
    exact ⟨n, hn_ge, (le_max_left _ _).trans hn.le⟩
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) fun _ prev ↦ Classical.choose (hex prev)
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hex (σ k))).1
  have hσ_ge : ∀ k : ℕ, (k : ℝ) ≤ ‖u (σ k)‖ := fun k ↦ by
    induction k with
    | zero => simp [norm_nonneg]
    | succ k _ =>
      have hk : (σ k : ℝ) + 1 ≤ ‖u (σ (k + 1))‖ := (Classical.choose_spec (hex (σ k))).2
      have hsk : (k : ℝ) ≤ σ k := Nat.cast_le.mpr (hσ_mono.id_le k)
      rw [Nat.cast_succ]; linarith
  have hlim := tendsto_energyFunctional_nehariManifold hp₁ hA1 hA2 hA3 hA4 hA5
    (fun k ↦ hu_neh (σ k)) (tendsto_atTop_mono hσ_ge tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop M).exists
  linarith [hu_bdd (σ k)]

end CoercivityOnNehari

section PalaisSmaleEquivalence

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Norm sandwich `‖Ψ'(w)‖ ≤ ‖m(w)‖ ‖Φ'(m(w))‖ ≤ 3 ‖Ψ'(w)‖`, valid for every `N ∈ ℕ`. -/
theorem spherePsiDeriv_norm_sandwich (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ ≤
        ‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ *
          ‖energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1)‖ ∧
      ‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ *
          ‖energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1)‖ ≤
        3 * ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ := by
  set u := hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (TauCeti.mem_nehariManifold_iff.mp
    (hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero w.2))).1
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_,
    (le_div_iff₀' hu_pos).mp (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)⟩
  · rw [spherePsiDeriv_apply, Real.norm_eq_abs, abs_mul, abs_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((energyDeriv hp₁ hV_lb hA1 hA3 u).le_opNorm z.1)
      (norm_nonneg u)
  · let z : tangentSpace hp₁ w.1 := tangentProj hp₁ w v
    have hderiv_w : energyDeriv hp₁ hV_lb hA1 hA3 u w.1 = 0 := by
      rw [show u = rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 • w.1 from
        hatNehariProj_def _ _ _ _ _ _ _]
      exact energyDeriv_rayScale_apply hp₁ hV_lb hA1 hA3 hA4 hA5 w.1
    have hderiv_v : energyDeriv hp₁ hV_lb hA1 hA3 u v = energyDeriv hp₁ hV_lb hA1 hA3 u z.1 := by
      have hv : v = z.1 + kineticDeriv hp₁ w.1 v • w.1 := by dsimp [z]; rw [tangentProj_apply]; abel
      rw [hv, map_add, map_smul, smul_eq_mul, hderiv_w, mul_zero, add_zero]
    have hmul : ‖u‖ * ‖energyDeriv hp₁ hV_lb hA1 hA3 u v‖ ≤
        (3 * ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖) * ‖v‖ := by
      rw [hderiv_v, Real.norm_eq_abs, ← abs_norm u, ← abs_mul, ← spherePsiDeriv_apply]
      calc |spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w z|
          ≤ ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ * ‖z‖ :=
            (spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w).le_opNorm z
        _ ≤ ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ * (3 * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_tangentProj_le hp₁ w v) (norm_nonneg _)
        _ = (3 * ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w‖) * ‖v‖ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hu_pos]; linarith

/-- Palais--Smale equivalence (bounded-energy form) between `Ψ` on `S` and `Φ` on `N`. -/
theorem isPalaisSmaleSeq_spherePsi_iff_bounded {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (w : ℕ → Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    (BddAbove (Set.range fun n ↦ |spherePsi hp₁ (exists_lb_of_assumptionA2 hA2)
        hA1 hA3 hA4 hA5 (w n)|) ∧
      Tendsto (fun n ↦ ‖spherePsiDeriv hp₁ (exists_lb_of_assumptionA2 hA2)
        hA1 hA3 hA4 hA5 (w n)‖) atTop (𝓝 0)) ↔
      (BddAbove (Set.range fun n ↦ |energyFunctional f
          (hatNehariProj hp₁ (exists_lb_of_assumptionA2 hA2) hA1 hA3 hA4 hA5 (w n).1)|) ∧
        Tendsto (fun n ↦ ‖fderiv ℝ (energyFunctional f)
          (hatNehariProj hp₁ (exists_lb_of_assumptionA2 hA2) hA1 hA3 hA4 hA5 (w n).1)‖)
          atTop (𝓝 0)) := by
  set hV_lb := exists_lb_of_assumptionA2 hA2
  set u : ℕ → EnergySpace N V p hp hV := fun n ↦ hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (w n).1
  have hval_fn : (fun n ↦ |spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)|) =
      fun n ↦ |energyFunctional f (u n)| := funext fun n ↦ by
    rw [spherePsi_def, hatPsi_def]
  have hu_neh : ∀ n, u n ∈ TauCeti.nehariManifold (energyFunctional f) := fun n ↦
    hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero (w n).2)
  obtain ⟨δ, hδ, hdelta⟩ := exists_pos_le_rayScale_sphere hp₁ hV_lb hA1 hA3 hA4 hA5
  have hδ_le : ∀ n, δ ≤ ‖u n‖ := fun n ↦ by
    dsimp [u]; rw [norm_hatNehariProj, mem_sphere_zero_iff_norm.mp (w n).2, mul_one]
    exact hdelta (w n).1 (w n).2
  have hfd_eq : ∀ n, ‖fderiv ℝ (energyFunctional f) (u n)‖ =
      ‖energyDeriv hp₁ hV_lb hA1 hA3 (u n)‖ := fun n ↦ by
    rw [fderiv_energyFunctional hp₁ hV_lb hA1 hA3]
  constructor
  · rintro ⟨⟨M, hM⟩, hps_S⟩
    obtain ⟨_, _⟩ := bddAbove_norm_of_bddAbove_energyFunctional_nehariManifold hp₁ hA1 hA2 hA3 hA4
      hA5 hu_neh (fun n ↦ (le_abs_self _).trans (hM ⟨n, congrFun hval_fn n⟩))
    refine ⟨by rw [← hval_fn]; exact ⟨M, hM⟩, squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hps_S.const_mul (3 / δ))⟩
    rw [hfd_eq n]
    calc ‖energyDeriv hp₁ hV_lb hA1 hA3 (u n)‖
        ≤ (3 * ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)‖) / ‖u n‖ :=
          (le_div_iff₀' (hδ.trans_le (hδ_le n))).mpr
            (spherePsiDeriv_norm_sandwich hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)).2
      _ ≤ (3 * ‖spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)‖) / δ :=
          div_le_div_of_nonneg_left (by positivity) hδ (hδ_le n)
      _ = _ := by ring
  · rintro ⟨⟨M, hM⟩, hps_N⟩
    obtain ⟨C, hC⟩ := bddAbove_norm_of_bddAbove_energyFunctional_nehariManifold hp₁ hA1 hA2 hA3 hA4
      hA5 hu_neh (fun n ↦ (le_abs_self _).trans (hM ⟨n, rfl⟩))
    refine ⟨by rw [hval_fn]; exact ⟨M, hM⟩, squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hps_N.const_mul C)⟩
    rw [hfd_eq n]
    exact (spherePsiDeriv_norm_sandwich hp₁ hV_lb hA1 hA3 hA4 hA5 (w n)).1.trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))

/-- Levelwise Palais--Smale equivalence between `Ψ` on `S` and `Φ` on `N`. -/
theorem isPalaisSmaleSeqAt_spherePsi_iff_nehari {T : ℕ} (hp₁ : 1 < p)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA2 : AssumptionA2 N T V f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (c : ℝ) (w : ℕ → Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    (Tendsto (fun n ↦ spherePsi hp₁ (exists_lb_of_assumptionA2 hA2) hA1 hA3 hA4 hA5 (w n))
        atTop (𝓝 c) ∧
      Tendsto (fun n ↦ ‖spherePsiDeriv hp₁ (exists_lb_of_assumptionA2 hA2)
        hA1 hA3 hA4 hA5 (w n)‖) atTop (𝓝 0)) ↔
      TauCeti.IsPalaisSmaleSeqAt (energyFunctional f) c
        (fun n ↦ hatNehariProj hp₁ (exists_lb_of_assumptionA2 hA2) hA1 hA3 hA4 hA5 (w n).1) := by
  set hV_lb := exists_lb_of_assumptionA2 hA2
  rw [TauCeti.isPalaisSmaleSeqAt_iff, show (energyFunctional f ∘
      fun n ↦ hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (w n).1) =
      fun n ↦ spherePsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w n) from
    funext fun n ↦ by simp only [Function.comp_def, spherePsi_def, hatPsi_def]]
  constructor
  · rintro ⟨hval, hps⟩
    exact ⟨hval, ((isPalaisSmaleSeq_spherePsi_iff_bounded hp₁ hA1 hA2 hA3 hA4 hA5 w).mp
      ⟨hval.abs.bddAbove_range, hps⟩).2⟩
  · rintro ⟨hval, hps⟩
    exact ⟨hval, ((isPalaisSmaleSeq_spherePsi_iff_bounded hp₁ hA1 hA2 hA3 hA4 hA5 w).mpr
      ⟨by simpa only [spherePsi_def, hatPsi_def] using hval.abs.bddAbove_range, hps⟩).2⟩

/-- Critical point correspondence: `spherePsiDeriv w = 0 ↔ fderiv ℝ Φ (hatNehariProj w.1) = 0`.
-/
theorem spherePsiDeriv_eq_zero_iff_fderiv_eq_zero (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    spherePsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w = 0 ↔
      fderiv ℝ (energyFunctional f) (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1) = 0 := by
  have hu_pos : 0 < ‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ := norm_pos_iff.mpr
    (TauCeti.mem_nehariManifold_iff.mp
      (hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero w.2))).1
  rw [fderiv_energyFunctional hp₁ hV_lb hA1 hA3]
  obtain ⟨h1, h2⟩ := spherePsiDeriv_norm_sandwich hp₁ hV_lb hA1 hA3 hA4 hA5 w
  constructor
  · intro h0; rw [h0, norm_zero, mul_zero] at h2
    exact norm_eq_zero.mp ((mul_eq_zero.mp (le_antisymm h2
      (mul_nonneg hu_pos.le (norm_nonneg _)))).resolve_left hu_pos.ne')
  · intro h0; rw [h0, norm_zero, mul_zero] at h1
    exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))

end PalaisSmaleEquivalence

end Papers.arxiv_2310_08119
