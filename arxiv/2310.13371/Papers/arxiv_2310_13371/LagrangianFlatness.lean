/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Control Systems by Quasi-Static Feedback of Classical States", arXiv:2310.13371,
   https://arxiv.org/abs/2310.13371, DOI: https://doi.org/10.1016/j.ifacol.2024.08.290. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13371.FlatnessDefs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Configuration Flat Lagrangian Systems, Order Bounds, and Feedback Jacobian

This module formalizes Section 4 (`\label{sec_5}`, Theorems 3 and 4, equations
`\label{para_map}`, and `\label{y_kapp}`) of
`main.tex` (`arXiv:2310.13371v1`, Hartl–Gstöttner–Kolar–Schöberl).

## Main declarations

* `Papers.arxiv_2310_13371.coordJacobian_qParam_top_eq_zero`,
  `exists_qParam_factorization_subTwo`: Theorem 3 Part 1: a Definition-1 configuration
  parameterization
  `(F_q(y_{[0, R-1]}), F_v(y_{[0, R-1]}))` with `F_v = D_t F_q` has `∂F_q / ∂y_{[R-1]} = 0`, so
  `F_q` factors through `y_{[0, R-2]}` on convex jet domains.
* `Papers.arxiv_2310_13371.IsLagrangianFlatParamOn`,
  `Papers.arxiv_2310_13371.IsLagrangianFlatParamOn.contDiffOn_vParam`: Section 3.2/4 Lagrangian
  flat parameterization carrier with `q = F_q(y_{[0, R-2]})`, `v = F_v(y_{[0, R-1]}) = D_t F_q`,
  `u = F_u(y_{[0, R]})`, trajectory evaluation `param_of_trajectory`, and full state rank.
* `Papers.arxiv_2310_13371.coordJacobian_lagrangianVel_top`: top-order partial derivative shift
  `∂F_v / ∂y^j_{[R j - 1]} = ∂F_q / ∂y^j_{[R j - 2]}`.
* `Papers.arxiv_2310_13371.surjective_fderiv_configFlatOut_at_flatPoint`: every Lagrangian
  configuration flat output `φ : ℝ^n → ℝ^{n-1}` is a smooth submersion at `F_q(Z_q₀)`.
* `Papers.arxiv_2310_13371.lagrangianFlatOrder_bounds_and_explicit_derivs`: Theorem 3
  (`\label{thm_3}`, parts i–iii) establishing `2 ≤ R ≤ 4`, existence of `j₀` where `y^{j₀}_{[2]}`
  enters `F_q` explicitly, and explicit appearance of `y^{j₀}_{[3]}` in `F_v` and `y^{j₀}_{[4]}`
  in `F_u`.
* `Papers.arxiv_2310_13371.packedLagrangianStateParam`,
  `Papers.arxiv_2310_13371.lagrangianFeedbackJacobian`,
  `Papers.arxiv_2310_13371.squareLagrangianFeedbackJacobian`,
  `Papers.arxiv_2310_13371.lagrangian_quasiStaticFeedback_iff`: full two-sided Theorem 4.

## Source correspondence

Corresponds to Section 4 (Theorems 3–4) of `main.tex`
(`arXiv:2310.13371v1`):
* `\label{para_map}`, `\label{calc_F_v_0}`: `coordJacobian_qParam_top_eq_zero`,
  `exists_qParam_factorization_subTwo`, `IsLagrangianFlatParamOn`,
  `IsLagrangianFlatParamOn.contDiffOn_vParam`.
* `\label{thm_3}`, `\label{flat_para_sec_2}`: `coordJacobian_lagrangianVel_top`,
  `surjective_fderiv_configFlatOut_at_flatPoint`,
  `lagrangianFlatOrder_bounds_and_explicit_derivs`.
* `\label{thm_4}`, `\label{y_kapp}`: `packedLagrangianStateParam`,
  `lagrangianFeedbackJacobian`, `squareLagrangianFeedbackJacobian`,
  `lagrangian_quasiStaticFeedback_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Order-Drop Lemma for Configuration Parameterizations -/

section OrderDrop

/-- **Theorem 3 Part 1 (Order-Drop, Differential Version)**: if `F_q : JetSpace 0 (R - 1) → ℝⁿ`
and `F_v : JetSpace 0 (R - 1) → ℝⁿ` satisfy `F_v Z = jetTotalDeriv F_q (res Z)` for all
`Y ∈ Ω`, then `∂F_q^i / ∂y^j_{[R j - 1]} = 0` everywhere on the projected open domain. -/
theorem coordJacobian_qParam_top_eq_zero {n m : ℕ} {R : Fin m → ℕ}
    {F_q F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))}
    (hΩ_v : IsOpen Ω_v) (hΩ : IsOpen Ω)
    (hmaps : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_v)
    (hFq : ContDiffOn ℝ ∞ F_q Ω_v)
    (hvel : ∀ Y ∈ Ω,
      F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y) =
        jetTotalDeriv F_q (jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R) Y))
    {Y : JetSpace 0 (natToIntMultiIndex R)} (hY : Y ∈ Ω) (i : Fin n) {j : Fin m}
    (h1 : 1 ≤ R j) :
    AdjointSensitivity.coordJacobian F_q (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y) i
        ⟨j, R j - 1, Nat.zero_le _, by simp only [subOneIntMultiIndex_apply]; omega⟩ = 0 := by
  let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_add_one_le R)
  let q_top : JetIdx 0 (natToIntMultiIndex R) := ⟨j, R j, Nat.zero_le _, by simp⟩
  let q_top₁ : JetIdx 0 (subOneIntMultiIndex R + 1) :=
    ⟨j, (R j - 1) + 1, Nat.zero_le _,
      succ_jet_bound ⟨j, R j - 1, Nat.zero_le _, by simp only [subOneIntMultiIndex_apply]; omega⟩⟩
  have hcomp_res : jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res₁ Y) =
      res_v Y := by ext p; rfl
  have hev : ((fun Y' ↦ jetTotalDeriv F_q (res₁ Y') i)) =ᶠ[𝓝 Y]
      fun Y' ↦ F_v (res_v Y') i :=
    Filter.Eventually.mono (hΩ.mem_nhds hY) fun Y' hY' ↦ (congr_fun (hvel Y' hY') i).symm
  have hFq_c2 : ContDiffAt ℝ 2 (fun Z' ↦ F_q Z' i)
      (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res₁ Y)) := by
    rw [hcomp_res]
    exact (((contDiffOn_pi.mp hFq) i).contDiffAt (hΩ_v.mem_nhds (hmaps hY))).of_le (by simp)
  have htd_cd := contDiffOn_jetTotalDeriv hΩ_v hFq
  have htd_d : DifferentiableAt ℝ (fun Y' ↦ jetTotalDeriv F_q Y' i) (res₁ Y) :=
    ((contDiffOn_pi.mp htd_cd) i).contDiffAt
      ((hΩ_v.preimage
        (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R))).continuous).mem_nhds
        (by change jetRestrict _ _ (res₁ Y) ∈ Ω_v; rw [hcomp_res]; exact hmaps hY))
      |>.differentiableAt (by simp)
  have hlhs_hd : HasFDerivAt (fun Y' ↦ jetTotalDeriv F_q (res₁ Y') i)
      ((fderiv ℝ (fun Y' ↦ jetTotalDeriv F_q Y' i) (res₁ Y)).comp res₁) Y :=
    htd_d.hasFDerivAt.comp Y res₁.hasFDerivAt
  have hfv_d : DifferentiableAt ℝ (fun Y' ↦ F_v (res_v Y') i) Y :=
    (hlhs_hd.congr_of_eventuallyEq hev.symm).differentiableAt
  have hres_v_shift : ∀ s : ℝ, res_v (Y + s • Pi.single q_top (1 : ℝ)) = res_v Y := fun s ↦ by
    rw [map_add, map_smul, jetRestrict_single_of_gt (subOneIntMultiIndex_le_nat R) j (R j)
      (by simp) (by simp only [subOneIntMultiIndex_apply]; omega), smul_zero, add_zero]
  have hcurve : HasDerivAt (fun s : ℝ ↦ F_v (res_v (Y + s • Pi.single q_top (1 : ℝ))) i) 0 0 := by
    simp only [hres_v_shift]; exact hasDerivAt_const 0 _
  have hchain : HasDerivAt (fun s : ℝ ↦ F_v (res_v (Y + s • Pi.single q_top (1 : ℝ))) i)
      (fderiv ℝ (fun Y' ↦ F_v (res_v Y') i) Y (Pi.single q_top (1 : ℝ))) 0 := by
    have haff : HasDerivAt (fun s : ℝ ↦ Y + s • Pi.single q_top (1 : ℝ))
        (0 + (1 : ℝ) • Pi.single q_top (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) Y).add ((hasDerivAt_id (0 : ℝ)).smul_const _)
    have haff' : HasDerivAt (fun s : ℝ ↦ Y + s • Pi.single q_top (1 : ℝ))
        (Pi.single q_top (1 : ℝ)) 0 := by
      simpa using haff
    have hdf : HasFDerivAt (fun Y' ↦ F_v (res_v Y') i)
        (fderiv ℝ (fun Y' ↦ F_v (res_v Y') i) Y) (Y + (0 : ℝ) • Pi.single q_top (1 : ℝ)) := by
      simpa using hfv_d.hasFDerivAt
    exact hdf.comp_hasDerivAt 0 haff'
  have hzero_deriv : fderiv ℝ (fun Y' ↦ F_v (res_v Y') i) Y (Pi.single q_top (1 : ℝ)) = 0 :=
    hchain.unique hcurve
  rw [← hev.fderiv_eq, hlhs_hd.fderiv, ContinuousLinearMap.comp_apply,
    jetRestrict_single_of_le (subOneIntMultiIndex_add_one_le R) j (R j) (by simp)
      (by simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega)] at hzero_deriv
  have htop := coordJacobian_jetTotalDeriv_top (B := subOneIntMultiIndex R)
    hFq_c2 j (R j - 1) (by simp only [subOneIntMultiIndex_apply]; omega)
  have hidx : (⟨j, R j, Nat.zero_le _, by
      simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega⟩ :
      JetIdx 0 (subOneIntMultiIndex R + 1)) =
      ⟨j, (R j - 1) + 1, Nat.zero_le _,
        succ_jet_bound ⟨j, R j - 1, Nat.zero_le _, by
          simp only [subOneIntMultiIndex_apply]; omega⟩⟩ :=
    JetIdx.ext rfl (by change R j = R j - 1 + 1; omega)
  rw [AdjointSensitivity.coordJacobian_apply, ← hcomp_res, ← AdjointSensitivity.coordJacobian_apply,
    ← htop, ← hidx, AdjointSensitivity.coordJacobian_apply]
  exact hzero_deriv

/-- **Theorem 3 Part 1 (Order-Drop, Factorization on Convex Domains)**: on any open convex
domain `Ω_v ⊆ JetSpace 0 (R - 1)` contained in the projection of `Ω` where `F_q` is smooth and
`F_v = D_t F_q`, `F_q` depends only on `y_{[0, R-2]}` and factors as
`F_q Z = F_q_sub (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z)` when `1 ≤ R`. -/
theorem exists_qParam_factorization_subTwo {n m : ℕ} {R : Fin m → ℕ} (hR1 : ∀ j, 1 ≤ R j)
    {F_q F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))}
    (hΩ_v : IsOpen Ω_v) (hconv : Convex ℝ Ω_v) (hΩ : IsOpen Ω)
    (hmaps : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_v)
    (hsurj : Ω_v ⊆ (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) '' Ω)
    (hFq : ContDiffOn ℝ ∞ F_q Ω_v)
    (hvel : ∀ Y ∈ Ω,
      F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y) =
        jetTotalDeriv F_q (jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R) Y)) :
    ∃ (F_q_sub : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)),
      ∀ Z ∈ Ω_v, F_q Z = F_q_sub (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z) := by
  classical
  let res := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  refine ⟨fun Z_q ↦ if h : ∃ Z ∈ Ω_v, res Z = Z_q then F_q h.choose else 0, fun Z hZ ↦ ?_⟩
  have hex : ∃ Z' ∈ Ω_v, res Z' = res Z := ⟨Z, hZ, rfl⟩
  change F_q Z = if h : ∃ Z' ∈ Ω_v, res Z' = res Z then F_q h.choose else 0
  simp only [hex, ↓reduceDIte]
  obtain ⟨hZ'_mem, hres_eq⟩ := hex.choose_spec
  let Z' := hex.choose
  have hdiff_ker : ∀ W ∈ Ω_v, fderiv ℝ F_q W (Z - Z') = 0 := by
    intro W hW
    obtain ⟨Y, hY, rfl⟩ := hsurj hW
    have hFq_d := (hFq.contDiffAt (hΩ_v.mem_nhds hW)).differentiableAt (by simp)
    have hsub : Z - Z' = ∑ j : Fin m, (Z ⟨j, R j - 1, Nat.zero_le _, by
        have hj1 := hR1 j; simp only [subOneIntMultiIndex_apply]; omega⟩ -
        Z' ⟨j, R j - 1, Nat.zero_le _, by
          have hj1 := hR1 j; simp only [subOneIntMultiIndex_apply]; omega⟩) •
        Pi.single (⟨j, R j - 1, Nat.zero_le _, by
          have hj1 := hR1 j; simp only [subOneIntMultiIndex_apply]; omega⟩ :
          JetIdx 0 (subOneIntMultiIndex R)) (1 : ℝ) := by
      ext p
      rw [Pi.sub_apply, Finset.sum_apply]
      have htop : ∀ j : Fin m, (⟨j, R j - 1, Nat.zero_le _, by
          have hj1 := hR1 j; simp only [subOneIntMultiIndex_apply]; omega⟩ :
          JetIdx 0 (subOneIntMultiIndex R)) = p ↔
          p.comp = j ∧ p.order = R j - 1 := fun j ↦ by
        refine ⟨fun h ↦ ⟨(congrArg JetIdx.comp h).symm, (congrArg JetIdx.order h).symm⟩,
          fun ⟨hc, ho⟩ ↦ JetIdx.ext hc.symm ho.symm⟩
      by_cases hp : p.order = R p.comp - 1
      · rw [Finset.sum_eq_single p.comp]
        · have hp_eq : (⟨p.comp, R p.comp - 1, Nat.zero_le _, by
              have hp1 := hR1 p.comp; simp only [subOneIntMultiIndex_apply]; omega⟩ :
              JetIdx 0 (subOneIntMultiIndex R)) = p := JetIdx.ext rfl hp.symm
          simp [hp_eq]
        · intro j _ hj; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, ite_eq_right_iff]
          intro h; exact absurd ((congrArg JetIdx.comp h).symm) hj
        · intro h; exact absurd (Finset.mem_univ p.comp) h
      · have hp1 := hR1 p.comp
        have hlt : p.order < R p.comp - 1 := by
          have hb := p.order_le; simp only [subOneIntMultiIndex_apply] at hb; omega
        have hp_eq : res Z ⟨p.comp, p.order, Nat.zero_le _, by
            simp only [subTwoIntMultiIndex_apply]; omega⟩ =
            res Z' ⟨p.comp, p.order, Nat.zero_le _, by
              simp only [subTwoIntMultiIndex_apply]; omega⟩ :=
          (congr_fun hres_eq _).symm
        have hzz' : Z p = Z' p := by simpa [res, jetRestrict_apply] using hp_eq
        rw [hzz', sub_self]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (⟨j, R j - 1, Nat.zero_le _, by
            have hj1 := hR1 j; simp only [subOneIntMultiIndex_apply]; omega⟩ :
            JetIdx 0 (subOneIntMultiIndex R)) ≠ p := fun h ↦ by
          have := (htop j).mp h; rw [this.1] at hp; exact hp this.2
        simp [Pi.single_eq_of_ne hne.symm]
    rw [hsub, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul]
    have hcj : fderiv ℝ F_q (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y)
        (Pi.single ⟨j, R j - 1, Nat.zero_le _, by
          have hj1 := hR1 j; simp only [subOneIntMultiIndex_apply]; omega⟩
          (1 : ℝ)) = 0 := by
      ext i
      have hi := coordJacobian_qParam_top_eq_zero hΩ_v hΩ hmaps hFq hvel hY i (hR1 j)
      have hp_i : HasFDerivAt (fun z' ↦ F_q z' i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (fderiv ℝ F_q (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y)))
          (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt).comp _
          hFq_d.hasFDerivAt
      rw [AdjointSensitivity.coordJacobian_apply, hp_i.fderiv] at hi
      exact hi
    rw [hcj, smul_zero]
  let S : Set ℝ := {t : ℝ | Z' + t • (Z - Z') ∈ Ω_v}
  have hS_open : IsOpen S :=
    hΩ_v.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hS_conv : Convex ℝ S := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    change Z' + (a * t₁ + b * t₂) • (Z - Z') ∈ Ω_v
    have hcomb := hconv ht₁ ht₂ ha hb hab
    have heq : a • (Z' + t₁ • (Z - Z')) + b • (Z' + t₂ • (Z - Z')) =
        Z' + (a * t₁ + b * t₂) • (Z - Z') := by
      ext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (Z' p) * hab
    rwa [← heq]
  have h0S : (0 : ℝ) ∈ S := by change Z' + (0 : ℝ) • (Z - Z') ∈ Ω_v; simpa using hZ'_mem
  have h1S : (1 : ℝ) ∈ S := by change Z' + (1 : ℝ) • (Z - Z') ∈ Ω_v; simpa using hZ
  let γ : ℝ → Fin n → ℝ := fun t ↦ F_q (Z' + t • (Z - Z'))
  have hγ_hd : ∀ t ∈ S, HasDerivAt γ 0 t := fun t ht ↦ by
    have hFq_d := (hFq.contDiffAt (hΩ_v.mem_nhds ht)).differentiableAt (by simp)
    have haff : HasDerivAt (fun s : ℝ ↦ Z' + s • (Z - Z')) (Z - Z') t :=
      ((hasDerivAt_const t Z').add ((hasDerivAt_id t).smul_const (Z - Z'))).congr_deriv
        (by simp)
    have hd := hFq_d.hasFDerivAt.comp_hasDerivAt t haff
    rwa [hdiff_ker _ ht] at hd
  have heq_end := hS_open.is_const_of_deriv_eq_zero hS_conv.isPreconnected
    (fun t ht ↦ (hγ_hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hγ_hd t ht).deriv) h1S h0S
  change F_q Z = F_q Z'
  have h1 : γ 1 = F_q Z := by simp [γ]
  have h0 : γ 0 = F_q Z' := by simp [γ]
  rw [← h1, ← h0]
  exact heq_end

end OrderDrop

/-! ### 2. Lagrangian Flat Parameterizations (`\label{para_map}`, Theorem 3) -/

section LagrangianFlatness

/-- **Lagrangian Flat Parameterization**: local
parameterization `(q, v, u) = (F_q(y_{[0, R-2]}), F_v(y_{[0, R-1]}), F_u(y_{[0, R]}))` of a
Lagrangian control system `dq/dt = v`, `dv/dt = f(q, v, u)` with configuration flat output
`y = φ(q)`, velocity parameterization `F_v = D_t F_q`, left-inverse consistency along local
classical trajectories (`param_of_trajectory`), and full row rank of the state Jacobian. -/
structure IsLagrangianFlatParamOn {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (R : Fin m → ℕ)
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ))
    (F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ))
    (Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R)))
    (Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R)))
    (Ω : Set (JetSpace 0 (natToIntMultiIndex R))) (U_q : Set (Fin n → ℝ)) : Prop where
  isOpen_qDomain : IsOpen Ω_q
  isOpen_vDomain : IsOpen Ω_v
  isOpen_jetDomain : IsOpen Ω
  isOpen_configDomain : IsOpen U_q
  mapsTo_qDomain : MapsTo (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)) Ω_v Ω_q
  mapsTo_vDomain : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_v
  mapsTo_configDomain : ∀ Z_q ∈ Ω_q, F_q Z_q ∈ U_q
  contDiffOn_qParam : ContDiffOn ℝ ∞ F_q Ω_q
  velParam_eq_totalDeriv : ∀ Z ∈ Ω_v,
    F_v Z = jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z)
  contDiffOn_uParam : ContDiffOn ℝ ∞ F_u Ω
  contDiffOn_configFlatOut : ContDiffOn ℝ ∞ φ U_q
  contDiff_accel :
    ContDiff ℝ ∞ (fun qvu : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦ f qvu.1 qvu.2.1 qvu.2.2)
  dynamics_compat : ∀ Y ∈ Ω,
    let Z_v := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y
    let Z_q := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z_v
    jetTotalDeriv F_v (jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R) Y) =
      f (F_q Z_q) (F_v Z_v) (F_u Y)
  leftInverse_configFlatOut_q : ∀ Z_q ∈ Ω_q, ∀ (j : Fin m) (h0 : (0 : ℤ) ≤ subTwoIntMultiIndex R j),
    φ (F_q Z_q) j = Z_q ⟨j, 0, Nat.zero_le _, h0⟩
  leftInverse_configFlatOut : ∀ Y ∈ Ω,
    φ (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y)) =
      jetSliceCLM 0 le_rfl (fun _ ↦ by simp) Y
  param_of_trajectory : ∀ (q v : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
    ContDiff ℝ ∞ q → ContDiff ℝ ∞ v → ContDiff ℝ ∞ u →
    (∀ t : ℝ, q t ∈ U_q ∧ HasDerivAt q (v t) t ∧ HasDerivAt v (f (q t) (v t) (u t)) t) →
    jetProlong 0 (natToIntMultiIndex R) (fun t ↦ φ (q t)) 0 ∈ Ω →
    q 0 = F_q (jetProlong 0 (subTwoIntMultiIndex R) (fun t ↦ φ (q t)) 0)
  fullRowRank_stateParam : ∀ Z ∈ Ω_v,
    LinearIndependent ℝ
      (fun r : Fin (2 * n) ↦
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ packStateEquiv n
            (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'), F_v Z')) Z r)

/-- Smoothness of `F_v` on `Ω_v` deduced from `F_v = D_t F_q` (`contDiffOn_jetTotalDeriv`). -/
theorem IsLagrangianFlatParamOn.contDiffOn_vParam {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {R : Fin m → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q) :
    ContDiffOn ℝ ∞ F_v Ω_v := by
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  have hmaps : MapsTo res₁ Ω_v
      (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) ⁻¹' Ω_q) := fun Z hZ ↦ by
    have hcomp : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
        jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z := by ext p; rfl
    change jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) ∈ Ω_q
    rw [hcomp]; exact hlag.mapsTo_qDomain hZ
  have htd := (contDiffOn_jetTotalDeriv hlag.isOpen_qDomain hlag.contDiffOn_qParam).comp
    res₁.contDiff.contDiffOn hmaps
  exact htd.congr fun Z hZ ↦ hlag.velParam_eq_totalDeriv Z hZ

/-- Top-order partial derivative shift for Lagrangian velocity parameterization:
when `1 ≤ R j`, `∂F_v^i / ∂y^j_{[R j - 1]}(Z) = ∂F_q^i / ∂y^j_{[R j - 2]}(Z|_{[0, R-2]})`. -/
theorem coordJacobian_lagrangianVel_top {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {R : Fin m → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {Z : JetSpace 0 (subOneIntMultiIndex R)} (hZ : Z ∈ Ω_v) (i : Fin n)
    (j : Fin m) (hR2 : 2 ≤ R j) :
    AdjointSensitivity.coordJacobian F_v Z i
        ⟨j, R j - 1, Nat.zero_le _, by simp; omega⟩ =
      AdjointSensitivity.coordJacobian F_q
        (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z) i
        ⟨j, R j - 2, Nat.zero_le _, by simp; omega⟩ := by
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  have hev : F_v =ᶠ[𝓝 Z] fun Z' ↦ jetTotalDeriv F_q (res₁ Z') :=
    Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hZ) hlag.velParam_eq_totalDeriv
  rw [AdjointSensitivity.coordJacobian_congr hev]
  have hcomp_res : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
      jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z := by ext p; rfl
  have hFq_c2 : ContDiffAt ℝ 2 (fun Z' ↦ F_q Z' i)
      (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z)) := by
    rw [hcomp_res]
    exact (((contDiffOn_pi.mp hlag.contDiffOn_qParam) i).contDiffAt
      (hlag.isOpen_qDomain.mem_nhds (hlag.mapsTo_qDomain hZ))).of_le (by simp)
  have htd_diff : DifferentiableAt ℝ (fun Y' ↦ jetTotalDeriv F_q Y' i) (res₁ Z) := by
    have htd_cd := contDiffOn_jetTotalDeriv hlag.isOpen_qDomain hlag.contDiffOn_qParam
    exact ((contDiffOn_pi.mp htd_cd) i).contDiffAt
      ((hlag.isOpen_qDomain.preimage
        (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))).continuous).mem_nhds
        (by change jetRestrict _ _ (res₁ Z) ∈ Ω_q; rw [hcomp_res]; exact hlag.mapsTo_qDomain hZ))
      |>.differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun Z' ↦ jetTotalDeriv F_q (res₁ Z') i)
      ((fderiv ℝ (fun Y' ↦ jetTotalDeriv F_q Y' i) (res₁ Z)).comp res₁) Z :=
    htd_diff.hasFDerivAt.comp Z res₁.hasFDerivAt
  have htop := coordJacobian_jetTotalDeriv_top (B := subTwoIntMultiIndex R)
    hFq_c2 j (R j - 2) (by simp; omega)
  have hs := jetRestrict_single_of_le (subTwoIntMultiIndex_add_one_le R) j (R j - 1)
    (by simp; omega) (by simp; omega)
  rw [AdjointSensitivity.coordJacobian_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hs,
    ← AdjointSensitivity.coordJacobian_apply]
  have hidx : (⟨j, R j - 1, Nat.zero_le _, by simp; omega⟩ :
      JetIdx 0 (subTwoIntMultiIndex R + 1)) =
      ⟨j, (R j - 2) + 1, Nat.zero_le _,
        succ_jet_bound ⟨j, R j - 2, Nat.zero_le _, by simp; omega⟩⟩ :=
    JetIdx.ext rfl (by change R j - 1 = R j - 2 + 1; omega)
  rw [hidx, htop, hcomp_res]

/-- Coordinate gradient of `packedLagrangianStateParam`: in adapted coordinates
`g = adaptedConfigMap φ gLast`, row `rLast = n - 1` vanishes on jet coordinates `y^j_{[α]}` with
`α ≥ 2` whenever `∀ i, ∂F_q^i / ∂y^j_{[2]} = 0`. Let us first state the chain-rule helper for
`packedTangentStateMap`. -/
private lemma differentiableAt_packedTangentStateMap {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q v : Fin n → ℝ} (hg : ContDiffAt ℝ 2 g q) :
    DifferentiableAt ℝ (packedTangentStateMap g) (packStateEquiv n (q, v)) := by
  let x₀ := packStateEquiv n (q, v)
  let prQ : (Fin (2 * n) → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) ⟨i.1, by omega⟩
  have hprQ : prQ x₀ = q := by ext i; simp [prQ, x₀, i.2]
  have hg1 : DifferentiableAt ℝ g (prQ x₀) := by
    rw [hprQ]; exact (hg.of_le one_le_two).differentiableAt one_ne_zero
  refine (packStateEquiv n).differentiableAt.comp x₀ (DifferentiableAt.prodMk ?_ ?_)
  · exact hg1.comp x₀ prQ.differentiableAt
  · rw [differentiableAt_pi]; intro i
    change DifferentiableAt ℝ (fun x : Fin (2 * n) → ℝ ↦
      ∑ k : Fin n, AdjointSensitivity.coordJacobian g (prQ x) i k * x ⟨n + k.1, by omega⟩) x₀
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have hfg : DifferentiableAt ℝ (fderiv ℝ (fun q' ↦ g q' i)) (prQ x₀) := by
      rw [hprQ]; exact (((contDiffAt_pi.mp hg) i).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).differentiableAt.comp _
      (hfg.comp x₀ prQ.differentiableAt)).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ)
        ⟨n + k.1, by omega⟩).differentiableAt

private lemma coordJacobian_comp_packedTangentStateMap {n m : ℕ} {R : Fin m → ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {Z : JetSpace 0 (subOneIntMultiIndex R)}
    (hFq : ContDiffAt ℝ 2 F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z))
    (hg : ContDiffAt ℝ 2 g (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z))) :
    AdjointSensitivity.coordJacobian
        (fun Z' ↦ packStateEquiv n
          ((g ∘ F_q) (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
            jetTotalDeriv (g ∘ F_q)
              (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))) Z =
      AdjointSensitivity.coordJacobian (packedTangentStateMap g)
          (packStateEquiv n
            (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z),
              jetTotalDeriv F_q
                (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z))) *
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ packStateEquiv n
            (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
              jetTotalDeriv F_q
                (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))) Z := by
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  have h1 : (fun Z' ↦ packStateEquiv n ((g ∘ F_q) (res_vq Z'),
      jetTotalDeriv (g ∘ F_q) (res₁ Z'))) =ᶠ[𝓝 Z]
      packedTangentStateMap g ∘ (fun Z' ↦ packStateEquiv n
        (F_q (res_vq Z'), jetTotalDeriv F_q (res₁ Z'))) := by
    have hevF : ∀ᶠ Z' in 𝓝 Z, DifferentiableAt ℝ F_q (res_vq Z') :=
      (res_vq.continuous.continuousAt.eventually (hFq.eventually (by simp))).mono fun _ h ↦
        (h.of_le one_le_two).differentiableAt one_ne_zero
    have hevG : ∀ᶠ Z' in 𝓝 Z, DifferentiableAt ℝ g (F_q (res_vq Z')) :=
      ((((hFq.of_le one_le_two).differentiableAt one_ne_zero).continuousAt.comp
        res_vq.continuous.continuousAt).eventually (hg.eventually (by simp))).mono fun _ h ↦
        (h.of_le one_le_two).differentiableAt one_ne_zero
    filter_upwards [hevF, hevG] with Z' hF' hg'
    have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z') =
        res_vq Z' := by ext p; rfl
    have htd := tangentStateMap_jetTotalDeriv (g := g) (F_q := F_q) (Y := res₁ Z')
      (by rwa [hreq]) (by rwa [hreq])
    rw [hreq] at htd
    dsimp only [Function.comp_apply, packedTangentStateMap_def]
    rw [(packStateEquiv n).symm_apply_apply]
    exact congr_arg (packStateEquiv n) htd
  have hFq_d : DifferentiableAt ℝ F_q (res_vq Z) :=
    (hFq.of_le one_le_two).differentiableAt one_ne_zero
  have htd_c1 : ContDiffAt ℝ 1 (jetTotalDeriv F_q) (res₁ Z) := by
    have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
        res_vq Z := by ext p; rfl
    have h2 : ((1 : ℕ∞ω) + 1) = 2 := by norm_num
    have hFq11 : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) F_q
        (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z)) := by
      rw [h2, hreq]; exact hFq
    exact contDiffAt_jetTotalDeriv (n := 1) hFq11
  have hFqv_d : DifferentiableAt ℝ
      (fun Z' ↦ packStateEquiv n (F_q (res_vq Z'), jetTotalDeriv F_q (res₁ Z'))) Z :=
    (packStateEquiv n).differentiableAt.comp Z
      ((hFq_d.comp Z res_vq.differentiableAt).prodMk
        ((htd_c1.differentiableAt one_ne_zero).comp Z res₁.differentiableAt))
  rw [AdjointSensitivity.coordJacobian_congr h1]
  exact AdjointSensitivity.coordJacobian_comp hFqv_d
    (differentiableAt_packedTangentStateMap hg)

private lemma adaptedState_qBar_lt {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR2 : ∀ j : Fin (n - 1), 2 ≤ R j) (gLast : (Fin n → ℝ) → ℝ)
    {Zq : JetSpace 0 (subTwoIntMultiIndex R)} (hZq : Zq ∈ Ω_q) (j : Fin (n - 1)) :
    (adaptedConfigMap φ gLast ∘ F_q) Zq ⟨j.1, by omega⟩ =
      Zq ⟨j, 0, Nat.zero_le _, by
        have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega⟩ := by
  simp only [Function.comp_apply,
    adaptedConfigMap_apply_of_lt φ gLast (F_q Zq) (i := ⟨j.1, by omega⟩) j.2]
  exact hlag.leftInverse_configFlatOut_q Zq hZq j
    (by have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega)

private lemma coordJacobian_adaptedState_q_row {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR2 : ∀ j : Fin (n - 1), 2 ≤ R j) (gLast : (Fin n → ℝ) → ℝ)
    {Z : JetSpace 0 (subOneIntMultiIndex R)} (hZ : Z ∈ Ω_v) (j : Fin (n - 1)) :
    AdjointSensitivity.coordJacobian
        (fun Z' ↦ packStateEquiv n
          ((adaptedConfigMap φ gLast ∘ F_q)
            (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
            jetTotalDeriv (adaptedConfigMap φ gLast ∘ F_q)
              (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))) Z ⟨j.1, by omega⟩ =
      Pi.single ⟨j, 0, Nat.zero_le _, by
        have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩ (1 : ℝ) := by
  let p₀ : JetIdx 0 (subOneIntMultiIndex R) :=
    ⟨j, 0, Nat.zero_le _, by have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩
  have hev : (fun Z' ↦ packStateEquiv n
      ((adaptedConfigMap φ gLast ∘ F_q)
        (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
        jetTotalDeriv (adaptedConfigMap φ gLast ∘ F_q)
          (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z')) ⟨j.1, by omega⟩) =ᶠ[𝓝 Z]
      fun Z' ↦ Z' p₀ :=
    Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hZ) fun Z' hZ' ↦ by
      dsimp only
      rw [packStateEquiv_apply_of_lt (n := n) _ (k := ⟨j.1, by omega⟩) (by dsimp only; omega)]
      dsimp only
      rw [adaptedState_qBar_lt hlag hR2 gLast (hlag.mapsTo_qDomain hZ') j]
      rfl
  ext p
  rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
    ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]

private lemma coordJacobian_adaptedState_v_row {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR2 : ∀ j : Fin (n - 1), 2 ≤ R j) (gLast : (Fin n → ℝ) → ℝ)
    {Z : JetSpace 0 (subOneIntMultiIndex R)} (hZ : Z ∈ Ω_v) (j : Fin (n - 1)) :
    AdjointSensitivity.coordJacobian
        (fun Z' ↦ packStateEquiv n
          ((adaptedConfigMap φ gLast ∘ F_q)
            (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
            jetTotalDeriv (adaptedConfigMap φ gLast ∘ F_q)
              (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))) Z ⟨n + j.1, by omega⟩ =
      Pi.single ⟨j, 1, Nat.zero_le _, by
        have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩ (1 : ℝ) := by
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  let p₁ : JetIdx 0 (subOneIntMultiIndex R) :=
    ⟨j, 1, Nat.zero_le _, by have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩
  let q₀ : JetIdx 0 (subTwoIntMultiIndex R) :=
    ⟨j, 0, Nat.zero_le _, by have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega⟩
  have hev : (fun Z' ↦ packStateEquiv n
      ((adaptedConfigMap φ gLast ∘ F_q) (res_vq Z'),
        jetTotalDeriv (adaptedConfigMap φ gLast ∘ F_q) (res₁ Z')) ⟨n + j.1, by omega⟩) =ᶠ[𝓝 Z]
      fun Z' ↦ Z' p₁ :=
    Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hZ) fun Z' hZ' ↦ by
      dsimp only
      rw [packStateEquiv_apply_of_ge (n := n)
        ((adaptedConfigMap φ gLast ∘ F_q) (res_vq Z'),
          jetTotalDeriv (adaptedConfigMap φ gLast ∘ F_q) (res₁ Z'))
        (k := ⟨n + j.1, by omega⟩) (by simp)]
      dsimp only
      have hev_q :
          (fun Zq' ↦ (adaptedConfigMap φ gLast ∘ F_q) Zq' ⟨j.1, by omega⟩) =ᶠ[𝓝 (res_vq Z')]
            fun Zq' ↦ Zq' q₀ :=
        Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds (hlag.mapsTo_qDomain hZ'))
          fun Zq' hZq' ↦ adaptedState_qBar_lt hlag hR2 gLast hZq' j
      have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z') =
          res_vq Z' := by ext q; rfl
      have hidx_eq : (⟨n + j.1 - n, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left n j.1)
      rw [hidx_eq, jetTotalDeriv_apply, hreq, hev_q.fderiv_eq]
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀) (res_vq Z')
        (jetShiftCLM (subTwoIntMultiIndex R) (res₁ Z')) = Z' p₁
      rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, jetShiftCLM_apply]; rfl
  ext p
  rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
    ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]

/-- Every component of the flat parameterization order multi-index `R` of a minimally
underactuated Lagrangian control system satisfies `2 ≤ R j`. -/
theorem lagrangianFlatOrder_ge_two {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω) :
    ∀ j : Fin (n - 1), 2 ≤ R j := by
  let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
  let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
  have hZ₀ : Z₀ ∈ Ω_v := hlag.mapsTo_vDomain hY₀
  have hZ_q₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain hZ₀
  intro j; by_contra hlt2; push Not at hlt2
  let res_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_nat R)
  let sl₀ : JetSpace 0 (natToIntMultiIndex R) →L[ℝ] (Fin (n - 1) → ℝ) :=
    jetSliceCLM (0 : Fin (n - 1) → ℕ) le_rfl
      (fun k : Fin (n - 1) ↦ show ↑((0 : Fin (n - 1) → ℕ) k) ≤ natToIntMultiIndex R k by simp)
  let p₀ : JetIdx 0 (natToIntMultiIndex R) := ⟨j, 0, Nat.zero_le _, by simp⟩
  have hev : (fun Y ↦ φ (F_q (res_q Y)) j) =ᶠ[𝓝 Y₀] fun Y ↦ sl₀ Y j :=
    Filter.Eventually.mono (hlag.isOpen_jetDomain.mem_nhds hY₀) fun Y hY ↦
      congr_fun (hlag.leftInverse_configFlatOut Y hY) j
  have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
    (hlag.isOpen_qDomain.mem_nhds hZ_q₀)).differentiableAt (by simp)
  have hφ_d := (((contDiffOn_pi.mp hlag.contDiffOn_configFlatOut) j).contDiffAt
    (hlag.isOpen_configDomain.mem_nhds (hlag.mapsTo_configDomain _ hZ_q₀))).differentiableAt
    (by simp)
  have hlhs := (hφ_d.hasFDerivAt.comp (res_q Y₀) hFq_d.hasFDerivAt).comp Y₀ res_q.hasFDerivAt
  have hrhs := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) j).comp
    sl₀).hasFDerivAt (x := Y₀)
  have hev' : (((fun x ↦ φ x j) ∘ F_q) ∘ res_q) =ᶠ[𝓝 Y₀]
      ⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) j).comp sl₀) := hev
  have happ := DFunLike.congr_fun ((hlhs.congr_of_eventuallyEq hev'.symm).unique hrhs)
    (Pi.single p₀ 1)
  rw [ContinuousLinearMap.comp_apply, jetRestrict_single_of_gt (subTwoIntMultiIndex_le_nat R)
    j 0 (by simp) (by simp; omega), map_zero] at happ
  have hrhs_val :
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) j).comp sl₀)
        (Pi.single p₀ 1) = 1 := by
    change Pi.single (M := fun _ : JetIdx 0 (natToIntMultiIndex R) ↦ ℝ) p₀ (1 : ℝ) p₀ = 1
    exact Pi.single_eq_same p₀ 1
  rw [hrhs_val] at happ
  exact zero_ne_one happ

/-- Every Lagrangian flat configuration output `φ : ℝ^n → ℝ^{n-1}` is a smooth submersion
(`Function.Surjective (fderiv ℝ φ (F_q Z_q₀))`) at `F_q(Z_q₀)` for every flat jet `Y₀ ∈ Ω`. -/
theorem surjective_fderiv_configFlatOut_at_flatPoint {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω) :
    Function.Surjective
      (fderiv ℝ φ (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀))) := by
  have hR2 := lagrangianFlatOrder_ge_two hlag hY₀
  let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
  let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
  have hZ_q₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain (hlag.mapsTo_vDomain hY₀)
  have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
    (hlag.isOpen_qDomain.mem_nhds hZ_q₀)).differentiableAt (by simp)
  have hφ_d := (hlag.contDiffOn_configFlatOut.contDiffAt
    (hlag.isOpen_configDomain.mem_nhds (hlag.mapsTo_configDomain _ hZ_q₀))).differentiableAt
    (by simp)
  intro w
  let v : JetSpace 0 (subTwoIntMultiIndex R) :=
    ∑ j : Fin (n - 1), w j • Pi.single (⟨j, 0, Nat.zero_le _, by
      have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega⟩ :
      JetIdx 0 (subTwoIntMultiIndex R)) (1 : ℝ)
  refine ⟨fderiv ℝ F_q Z_q₀ v, ?_⟩
  have hcomp := (hφ_d.hasFDerivAt.comp Z_q₀ hFq_d.hasFDerivAt).fderiv
  change fderiv ℝ φ (F_q Z_q₀) (fderiv ℝ F_q Z_q₀ v) = w
  rw [← ContinuousLinearMap.comp_apply, ← hcomp]
  ext k
  have hev : (fun Zq ↦ φ (F_q Zq) k) =ᶠ[𝓝 Z_q₀]
      fun Zq ↦ Zq ⟨k, 0, Nat.zero_le _, by
        have := hR2 k; simp only [subTwoIntMultiIndex_apply]; omega⟩ :=
    Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds hZ_q₀) fun Zq hZq ↦
      hlag.leftInverse_configFlatOut_q Zq hZq k _
  have hpi : fderiv ℝ (fun Zq ↦ φ (F_q Zq)) Z_q₀ v k =
      fderiv ℝ (fun Zq ↦ φ (F_q Zq) k) Z_q₀ v := by
    have h1 : HasFDerivAt (fun Zq ↦ φ (F_q Zq)) (fderiv ℝ (fun Zq ↦ φ (F_q Zq)) Z_q₀) Z_q₀ :=
      (hφ_d.comp Z_q₀ hFq_d).hasFDerivAt
    have h2 : HasFDerivAt (fun Zq ↦ φ (F_q Zq) k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) k).comp
          (fderiv ℝ (fun Zq ↦ φ (F_q Zq)) Z_q₀)) Z_q₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) k).hasFDerivAt).comp
        Z_q₀ h1
    rw [h2.fderiv]; rfl
  change fderiv ℝ (fun Zq ↦ φ (F_q Zq)) Z_q₀ v k = w k
  rw [hpi, hev.fderiv_eq]
  let pr : JetSpace 0 (subTwoIntMultiIndex R) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
      ⟨k, 0, Nat.zero_le _, by have := hR2 k; simp only [subTwoIntMultiIndex_apply]; omega⟩
  change fderiv ℝ pr Z_q₀ v = w k
  rw [ContinuousLinearMap.fderiv]
  simp only [pr, ContinuousLinearMap.proj_apply, v, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [JetIdx.ext_iff, hj.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Acceleration transformation law along a flat parameterization under a local configuration
diffeomorphism `g : U₀ → V₀` (`gInv : V₀ → U₀`). -/
theorem transformedAccel_eq_jetTotalDeriv_of_curve {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {R : Fin m → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {g gInv : (Fin n → ℝ) → (Fin n → ℝ)} {U₀ V₀ : Set (Fin n → ℝ)}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hg : ContDiffOn ℝ ∞ g U₀) (hgInv : ContDiffOn ℝ ∞ gInv V₀)
    (hmaps : MapsTo g U₀ V₀) (hmapsInv : MapsTo gInv V₀ U₀)
    (hleft : ∀ x ∈ U₀, gInv (g x) = x) (hright : ∀ y ∈ V₀, g (gInv y) = y)
    {Y : JetSpace 0 (natToIntMultiIndex R)} (hY : Y ∈ Ω)
    (hFU : F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y) ∈ U₀) :
    let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
    let res₁_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
    let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
    let res₁_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_add_one_le R)
    let F_qBar := g ∘ F_q
    let F_vBar : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ) :=
      fun Z ↦ jetTotalDeriv F_qBar (res₁_q Z)
    jetTotalDeriv F_vBar (res₁_v Y) =
      transformedAccel g gInv (fun qvu ↦ f qvu.1 qvu.2.1 qvu.2.2)
        (F_qBar (res_vq (res_v Y)), F_vBar (res_v Y), F_u Y) := by
  let y := jetPolyCurve R Y
  have hy_cd : ContDiff ℝ ∞ y := contDiff_jetPolyCurve R Y
  have hy0 : jetProlong 0 (natToIntMultiIndex R) y 0 = Y :=
    jetProlong_jetPolyCurve_zero R Y
  let q := fun s ↦ F_q (jetProlong 0 (subTwoIntMultiIndex R) y s)
  let v := fun s ↦ F_v (jetProlong 0 (subOneIntMultiIndex R) y s)
  let u := fun s ↦ F_u (jetProlong 0 (natToIntMultiIndex R) y s)
  have hZ₀_v : jetProlong 0 (subOneIntMultiIndex R) y 0 ∈ Ω_v := by
    rw [← jetRestrict_jetProlong (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R), hy0]
    exact hlag.mapsTo_vDomain hY
  have hZ₀_q : jetProlong 0 (subTwoIntMultiIndex R) y 0 ∈ Ω_q := by
    rw [← jetRestrict_jetProlong (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)]
    exact hlag.mapsTo_qDomain hZ₀_v
  have hFq_d0 : DifferentiableAt ℝ F_q (jetProlong 0 (subTwoIntMultiIndex R) y 0) :=
    (hlag.contDiffOn_qParam.contDiffAt (hlag.isOpen_qDomain.mem_nhds hZ₀_q)).differentiableAt
      (by simp)
  have hFv_d0 : DifferentiableAt ℝ F_v (jetProlong 0 (subOneIntMultiIndex R) y 0) :=
    (hlag.contDiffOn_vParam.contDiffAt (hlag.isOpen_vDomain.mem_nhds hZ₀_v)).differentiableAt
      (by simp)
  have hq_hd : HasDerivAt q (v 0) 0 := by
    have hd := hasDerivAt_comp_jetProlong hy_cd hFq_d0
    have heq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
        (jetProlong 0 (subTwoIntMultiIndex R + 1) y 0) =
        jetProlong 0 (subTwoIntMultiIndex R) y 0 := jetRestrict_jetProlong _ _ _ _
    have hres_1 : jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R)
        (jetProlong 0 (subOneIntMultiIndex R) y 0) =
        jetProlong 0 (subTwoIntMultiIndex R + 1) y 0 := jetRestrict_jetProlong _ _ _ _
    rwa [← hres_1, ← hlag.velParam_eq_totalDeriv _ hZ₀_v] at hd
  have hv_hd : HasDerivAt v (f (q 0) (v 0) (u 0)) 0 := by
    have hd := hasDerivAt_comp_jetProlong hy_cd hFv_d0
    have hres_1 : jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R)
        (jetProlong 0 (natToIntMultiIndex R) y 0) =
        jetProlong 0 (subOneIntMultiIndex R + 1) y 0 := jetRestrict_jetProlong _ _ _ _
    rw [hy0] at hres_1
    have hdyn : jetTotalDeriv F_v (jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R) Y) =
        f (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)
            (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y)))
          (F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y)) (F_u Y) :=
      hlag.dynamics_compat Y hY
    have hres_v0 : jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)
        (jetProlong 0 (natToIntMultiIndex R) y 0) =
        jetProlong 0 (subOneIntMultiIndex R) y 0 := jetRestrict_jetProlong _ _ _ _
    have hres_q0 : jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)
        (jetProlong 0 (subOneIntMultiIndex R) y 0) =
        jetProlong 0 (subTwoIntMultiIndex R) y 0 := jetRestrict_jetProlong _ _ _ _
    rwa [← hres_1, hdyn, ← hy0, hres_v0, hres_q0] at hd
  have hq0_U : q 0 ∈ U₀ := by
    change F_q (jetProlong 0 (subTwoIntMultiIndex R) y 0) ∈ U₀
    rwa [← jetRestrict_jetProlong (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_nat R), hy0]
  have htan := (hasDerivAt_tangentStateMap (f := fun qvu ↦ f qvu.1 qvu.2.1 qvu.2.2) (u := u)
    hU₀ hV₀ hg hgInv hmaps hmapsInv hleft hright hq0_U hq_hd hv_hd).2
  let res₁_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  let F_vBar : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ) :=
    fun Z ↦ jetTotalDeriv (g ∘ F_q) (res₁_q Z)
  have htan_ev : (fun s ↦ F_vBar (jetProlong 0 (subOneIntMultiIndex R) y s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ (tangentStateMap g (q s, v s)).2 := by
    have hZ_cont : ContinuousAt (fun s ↦ jetProlong 0 (subOneIntMultiIndex R) y s) 0 :=
      continuousAt_pi.mpr fun p ↦
        ((contDiff_pi.mp hy_cd p.comp).continuous_iteratedDeriv p.order (by simp)).continuousAt
    have hq_cont : ContinuousAt q 0 :=
      (hFq_d0.continuousAt).comp (continuousAt_pi.mpr fun p ↦
        ((contDiff_pi.mp hy_cd p.comp).continuous_iteratedDeriv p.order (by simp)).continuousAt)
    have hev_Z : ∀ᶠ s in 𝓝 (0 : ℝ), jetProlong 0 (subOneIntMultiIndex R) y s ∈ Ω_v :=
      hZ_cont.preimage_mem_nhds (hlag.isOpen_vDomain.mem_nhds hZ₀_v)
    have hev_qU : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ U₀ :=
      hq_cont.preimage_mem_nhds (hU₀.mem_nhds hq0_U)
    filter_upwards [hev_Z, hev_qU] with s hsZ hsq
    have hsZ_q : jetProlong 0 (subTwoIntMultiIndex R) y s ∈ Ω_q := by
      rw [← jetRestrict_jetProlong (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)]
      exact hlag.mapsTo_qDomain hsZ
    have hF_d : DifferentiableAt ℝ F_q (jetProlong 0 (subTwoIntMultiIndex R) y s) :=
      (hlag.contDiffOn_qParam.contDiffAt (hlag.isOpen_qDomain.mem_nhds hsZ_q)).differentiableAt
        (by simp)
    have hg_d : DifferentiableAt ℝ g (q s) :=
      (hg.contDiffAt (hU₀.mem_nhds hsq)).differentiableAt (by simp)
    have hres_s : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
        (res₁_q (jetProlong 0 (subOneIntMultiIndex R) y s)) =
        jetProlong 0 (subTwoIntMultiIndex R) y s := by ext p; rfl
    have htd := tangentStateMap_jetTotalDeriv (g := g) (F_q := F_q)
      (Y := res₁_q (jetProlong 0 (subOneIntMultiIndex R) y s)) (by rwa [hres_s]) (by rwa [hres_s])
    have htan_s := congr_arg Prod.snd htd
    dsimp only at htan_s
    change jetTotalDeriv (g ∘ F_q) (res₁_q (jetProlong 0 (subOneIntMultiIndex R) y s)) = _
    rw [htan_s, hres_s]
    have hvel_s : jetTotalDeriv F_q (res₁_q (jetProlong 0 (subOneIntMultiIndex R) y s)) = v s :=
      (hlag.velParam_eq_totalDeriv _ hsZ).symm
    rw [hvel_s]
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
  let W_dom : Set (JetSpace 0 (subTwoIntMultiIndex R)) := Ω_q ∩ F_q ⁻¹' U₀
  have hW_open : IsOpen W_dom :=
    hlag.contDiffOn_qParam.continuousOn.isOpen_inter_preimage hlag.isOpen_qDomain hU₀
  have hFqBar_cd : ContDiffOn ℝ ∞ (g ∘ F_q) W_dom :=
    hg.comp (hlag.contDiffOn_qParam.mono Set.inter_subset_left) fun _ h ↦ h.2
  have hmaps_1 : MapsTo res₁_q (res_vq ⁻¹' W_dom)
      (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) ⁻¹' W_dom) :=
    fun Z hZ ↦ by
      have hcomp : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z) =
          res_vq Z := by ext p; rfl
      change jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z) ∈ W_dom
      rw [hcomp]; exact hZ
  have hFvBar_cd : ContDiffOn ℝ ∞ F_vBar (res_vq ⁻¹' W_dom) :=
    (contDiffOn_jetTotalDeriv hW_open hFqBar_cd).comp res₁_q.contDiff.contDiffOn hmaps_1
  have hZ₀_mem : jetProlong 0 (subOneIntMultiIndex R) y 0 ∈ res_vq ⁻¹' W_dom := by
    change res_vq (jetProlong 0 (subOneIntMultiIndex R) y 0) ∈ Ω_q ∩ F_q ⁻¹' U₀
    refine ⟨?_, ?_⟩
    · rw [show res_vq (jetProlong 0 (subOneIntMultiIndex R) y 0) =
          jetProlong 0 (subTwoIntMultiIndex R) y 0 from jetRestrict_jetProlong _ _ _ _]
      exact hZ₀_q
    · change q 0 ∈ U₀; exact hq0_U
  have hFvBar_d0 : DifferentiableAt ℝ F_vBar (jetProlong 0 (subOneIntMultiIndex R) y 0) :=
    (hFvBar_cd.contDiffAt ((hW_open.preimage res_vq.continuous).mem_nhds hZ₀_mem)).differentiableAt
      (by simp)
  have htd := hasDerivAt_comp_jetProlong hy_cd hFvBar_d0
  have htan' : HasDerivAt (fun s ↦ F_vBar (jetProlong 0 (subOneIntMultiIndex R) y s))
      (transformedAccel g gInv (fun qvu ↦ f qvu.1 qvu.2.1 qvu.2.2)
        ((tangentStateMap g (q 0, v 0)).1, (tangentStateMap g (q 0, v 0)).2, u 0)) 0 :=
    htan.congr_of_eventuallyEq htan_ev
  have heq_td := htd.unique htan'
  have hres₁_y0 : jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R) Y =
      jetProlong 0 (subOneIntMultiIndex R + 1) y 0 := by
    rw [← hy0]; exact jetRestrict_jetProlong _ _ _ _
  have hres_v_y0 : res_v Y = jetProlong 0 (subOneIntMultiIndex R) y 0 := by
    rw [← hy0]; exact jetRestrict_jetProlong _ _ _ _
  have hres_q_y0 : res_vq (res_v Y) = jetProlong 0 (subTwoIntMultiIndex R) y 0 := by
    rw [← hy0]; exact jetRestrict_jetProlong _ _ _ _
  have hFq_d0' : DifferentiableAt ℝ F_q (res_vq (res_v Y)) := by rwa [hres_q_y0]
  have hg_d0' : DifferentiableAt ℝ g (F_q (res_vq (res_v Y))) :=
    (hg.contDiffAt (hU₀.mem_nhds (by rwa [hres_q_y0]))).differentiableAt (by simp)
  have htan_0 : (g (F_q (res_vq (res_v Y))), F_vBar (res_v Y)) = tangentStateMap g (q 0, v 0) := by
    have hcomp_req : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
        (res₁_q (res_v Y)) = res_vq (res_v Y) := by ext p; rfl
    have htd_0 := tangentStateMap_jetTotalDeriv (g := g) (F_q := F_q) (Y := res₁_q (res_v Y))
      (by rwa [hcomp_req]) (by rwa [hcomp_req])
    rw [hcomp_req] at htd_0
    change ((g ∘ F_q) (res_vq (res_v Y)), F_vBar (res_v Y)) = _
    rw [htd_0, hres_q_y0, hres_v_y0]
    have hvel_0 : jetTotalDeriv F_q (res₁_q (jetProlong 0 (subOneIntMultiIndex R) y 0)) = v 0 :=
      (hlag.velParam_eq_totalDeriv _ hZ₀_v).symm
    rw [hvel_0]
  dsimp only at heq_td ⊢
  rw [hres₁_y0, heq_td, ← htan_0]
  dsimp only [u]
  rw [hy0]
  rfl

/-- Packed `2n`-vector state parameterization `(F_q(y_{[0, R-2]}), D_t F_q(y_{[0, R-1]}))` on
`JetSpace 0 (R - 1)`. -/
noncomputable def packedLagrangianStateParam {n m : ℕ} {R : Fin m → ℕ}
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) : Fin (2 * n) → ℝ :=
  packStateEquiv n
    (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z),
      jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z))

lemma packedLagrangianStateParam_def {n m : ℕ} {R : Fin m → ℕ}
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    packedLagrangianStateParam F_q Z =
      packStateEquiv n
        (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z),
          jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z)) := rfl

private lemma sum_ite_jetIdx_eq {n : ℕ} {R : Fin (n - 1) → ℕ}
    (hR_low : ∀ j : Fin (n - 1), (1 : ℤ) ≤ subOneIntMultiIndex R j)
    (α : ℕ) (hα : α ≤ 1) (f : JetIdx 0 (subOneIntMultiIndex R) → ℝ)
    (p : JetIdx 0 (subOneIntMultiIndex R)) :
    (∑ j : Fin (n - 1),
      if p = (⟨j, α, Nat.zero_le _, by
          have h1 := hR_low j; have _h2 : (α : ℤ) ≤ 1 := Nat.cast_le.mpr hα; omega⟩ :
          JetIdx 0 (subOneIntMultiIndex R))
      then f ⟨j, α, Nat.zero_le _, by
          have h1 := hR_low j; have _h2 : (α : ℤ) ≤ 1 := Nat.cast_le.mpr hα; omega⟩ else 0) =
      if p.order = α then f p else 0 := by
  by_cases hp : p.order = α
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single p.comp]
    · have heq : p = (⟨p.comp, α, Nat.zero_le _, by
          have h1 := hR_low p.comp; have _h2 : (α : ℤ) ≤ 1 := Nat.cast_le.mpr hα; omega⟩ :
          JetIdx 0 (subOneIntMultiIndex R)) := JetIdx.ext rfl hp
      split_ifs with h
      · exact congrArg f heq.symm
      · exact absurd heq h
    · intro j _ hj
      split_ifs with h
      · exact absurd (congrArg JetIdx.comp h).symm hj
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact absurd (congrArg JetIdx.order h) hp
    · rfl

/-- **Theorem 3 (`\label{thm_3}`, Order Bounds and Explicit Higher Derivatives given `R ≤ 4`)**:
for a minimally underactuated (`m = n - 1`, `2 ≤ n`) configuration-flat Lagrangian control system
with `∀ j, R j ≤ 4` (proved unconditionally from minimal flat order and full-rank input coupling in
`LagrangianOrderBound.lagrangianFlatOrder_bounds_and_explicit_derivs`):
(i) `2 ≤ R j ∧ R j ≤ 4` for every `j : Fin (n - 1)`;
(ii) `F_q` depends explicitly on `y^{j₀}_{[2]}` for at least one `j₀ : Fin (n - 1)`;
(iii) for every such `j₀`, `R j₀ = 4`, `y^{j₀}_{[3]}` appears explicitly in `F_v`, and
`y^{j₀}_{[4]}` appears explicitly in `F_u`. -/
theorem lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR_le4 : ∀ j : Fin (n - 1), R j ≤ 4)
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω) :
    let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
    let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
    (∀ j : Fin (n - 1), 2 ≤ R j ∧ R j ≤ 4) ∧
    (∃ (j₀ : Fin (n - 1)) (h4 : 4 ≤ R j₀) (i : Fin n),
      AdjointSensitivity.coordJacobian F_q Z_q₀ i
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∧
    (∀ (j₀ : Fin (n - 1)) (h4 : 4 ≤ R j₀),
      (∃ i : Fin n, AdjointSensitivity.coordJacobian F_q Z_q₀ i
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0) →
      R j₀ = 4 ∧
        (∃ i : Fin n, AdjointSensitivity.coordJacobian F_v Z₀ i
          ⟨j₀, 3, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∧
        (∃ k : Fin (n - 1), AdjointSensitivity.coordJacobian F_u Y₀ k
          ⟨j₀, 4, Nat.zero_le _, by simp; omega⟩ ≠ 0)) := by
  let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
  let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
  have hZ₀ : Z₀ ∈ Ω_v := hlag.mapsTo_vDomain hY₀
  have hZ_q₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain hZ₀
  have hge2 := lagrangianFlatOrder_ge_two hlag hY₀
  have hbounds : ∀ j : Fin (n - 1), 2 ≤ R j ∧ R j ≤ 4 := fun j ↦ ⟨hge2 j, hR_le4 j⟩
  refine ⟨hbounds, ?_, ?_⟩
  · by_contra hno; push Not at hno
    obtain ⟨U₀, _, gLast, _, hU₀_open, _, hq₀U₀, _, hg_cd, _, _, _, _, _, hg_reg⟩ :=
      exists_adaptedConfigDiffeo (show 1 ≤ n by omega) hlag.isOpen_configDomain
        (hlag.mapsTo_configDomain Z_q₀ hZ_q₀) hlag.contDiffOn_configFlatOut
        (surjective_fderiv_configFlatOut_at_flatPoint hlag hY₀)
    let g := adaptedConfigMap φ gLast
    let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
    let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
    let F_qv (Z : JetSpace 0 (subOneIntMultiIndex R)) : Fin (2 * n) → ℝ :=
      packStateEquiv n (F_q (res_vq Z), F_v Z)
    let F_qvBar (Z : JetSpace 0 (subOneIntMultiIndex R)) : Fin (2 * n) → ℝ :=
      packStateEquiv n ((g ∘ F_q) (res_vq Z), jetTotalDeriv (g ∘ F_q) (res₁ Z))
    have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
      (hlag.isOpen_qDomain.mem_nhds hZ_q₀)).differentiableAt (by simp)
    have hg_c2 : ContDiffAt ℝ 2 g (F_q Z_q₀) :=
      (hg_cd.contDiffAt (hU₀_open.mem_nhds hq₀U₀)).of_le (by simp)
    have hg_d := (hg_c2.of_le one_le_two).differentiableAt one_ne_zero
    have hev_U₀ : ∀ᶠ Z in 𝓝 Z₀, F_q (res_vq Z) ∈ U₀ :=
      (hFq_d.continuousAt.comp res_vq.continuous.continuousAt).preimage_mem_nhds
        (hU₀_open.mem_nhds hq₀U₀)
    have hbar_eq : F_qvBar =ᶠ[𝓝 Z₀] packedTangentStateMap g ∘ F_qv := by
      filter_upwards [hlag.isOpen_vDomain.mem_nhds hZ₀, hev_U₀] with Z hZ hZU₀
      have hFqZ := (hlag.contDiffOn_qParam.contDiffAt
        (hlag.isOpen_qDomain.mem_nhds (hlag.mapsTo_qDomain hZ))).differentiableAt (by simp)
      have hgZ := (hg_cd.contDiffAt (hU₀_open.mem_nhds hZU₀)).differentiableAt (by simp)
      have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
          res_vq Z := by ext p; rfl
      have htd := tangentStateMap_jetTotalDeriv (g := g) (F_q := F_q) (Y := res₁ Z)
        (by rwa [hreq]) (by rwa [hreq])
      rw [hreq] at htd
      simp only [F_qvBar, F_qv, Function.comp_apply, packedTangentStateMap_def,
        (packStateEquiv n).symm_apply_apply, hlag.velParam_eq_totalDeriv Z hZ]
      exact congr_arg (packStateEquiv n) htd
    have hFqv_d : DifferentiableAt ℝ F_qv Z₀ :=
      (packStateEquiv n).differentiableAt.comp Z₀
        ((hFq_d.comp Z₀ res_vq.differentiableAt).prodMk
          ((hlag.contDiffOn_vParam.contDiffAt (hlag.isOpen_vDomain.mem_nhds hZ₀)).differentiableAt
            (by simp)))
    have hJbar_comp : AdjointSensitivity.coordJacobian F_qvBar Z₀ =
        AdjointSensitivity.coordJacobian (packedTangentStateMap g) (F_qv Z₀) *
          AdjointSensitivity.coordJacobian F_qv Z₀ := by
      rw [AdjointSensitivity.coordJacobian_congr hbar_eq]
      exact AdjointSensitivity.coordJacobian_comp hFqv_d
        (differentiableAt_packedTangentStateMap hg_c2)
    have hT_unit :
        IsUnit (AdjointSensitivity.coordJacobian (packedTangentStateMap g) (F_qv Z₀)) := by
      change IsUnit (AdjointSensitivity.coordJacobian (packedTangentStateMap g)
        (packStateEquiv n (F_q Z_q₀, F_v Z₀)))
      rw [isUnit_coordJacobian_packedTangentStateMap_iff (F_v Z₀) hg_c2]
      exact hg_reg (F_q Z_q₀) hq₀U₀
    have hJbar_li : LinearIndependent ℝ
        (fun r : Fin (2 * n) ↦ AdjointSensitivity.coordJacobian F_qvBar Z₀ r) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hvec : Matrix.vecMul c (AdjointSensitivity.coordJacobian F_qvBar Z₀) = 0 :=
        funext fun p ↦ by simpa [Matrix.vecMul, dotProduct] using congr_fun hc p
      rw [hJbar_comp, ← Matrix.vecMul_vecMul] at hvec
      have hli0 := Fintype.linearIndependent_iff.mp (hlag.fullRowRank_stateParam Z₀ hZ₀)
        (Matrix.vecMul c (AdjointSensitivity.coordJacobian (packedTangentStateMap g) (F_qv Z₀)))
        (funext fun p ↦ by simpa [Matrix.vecMul, dotProduct] using congr_fun hvec p)
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hT_unit
      have hc0 : Matrix.vecMul (Matrix.vecMul c
          (AdjointSensitivity.coordJacobian (packedTangentStateMap g) (F_qv Z₀)))
          (AdjointSensitivity.coordJacobian (packedTangentStateMap g) (F_qv Z₀))⁻¹ = 0 := by
        rw [funext hli0]; exact Matrix.zero_vecMul _
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one] at hc0
      exact fun r ↦ congr_fun hc0 r
    let rLast : Fin (2 * n) := ⟨n - 1, by omega⟩
    have hrow_q := coordJacobian_adaptedState_q_row hlag hge2 gLast hZ₀
    have hrow_v := coordJacobian_adaptedState_v_row hlag hge2 gLast hZ₀
    have hrow_last0 : ∀ p : JetIdx 0 (subOneIntMultiIndex R), 2 ≤ p.order →
        AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast p = 0 := by
      intro p hp2
      have hev : (fun Z ↦ F_qvBar Z rLast) =ᶠ[𝓝 Z₀]
          fun Z ↦ (g ∘ F_q) (res_vq Z) ⟨n - 1, by omega⟩ :=
        Filter.Eventually.of_forall fun Z ↦
          packStateEquiv_apply_of_lt _ (k := rLast) (by simp [rLast]; omega)
      rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq]
      have hcomp := ((differentiableAt_pi.mp (hg_d.comp Z_q₀ hFq_d))
        ⟨n - 1, by omega⟩).hasFDerivAt.comp Z₀ res_vq.hasFDerivAt
      change fderiv ℝ ((fun x ↦ (g ∘ F_q) x ⟨n - 1, by omega⟩) ∘ res_vq) Z₀ (Pi.single p 1) = 0
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      by_cases hp3 : 3 ≤ p.order
      · rw [jetRestrict_single_of_gt (subTwoIntMultiIndex_le_subOne R) p.comp p.order p.order_le
          (by have := hR_le4 p.comp; simp; omega), map_zero]
      · have hp2' : p.order = 2 := by omega
        by_cases h4 : 4 ≤ R p.comp
        · let p₂ : JetIdx 0 (subOneIntMultiIndex R) :=
            ⟨p.comp, 2, Nat.zero_le _, by simp; omega⟩
          have hp_eq : p = p₂ := JetIdx.ext rfl hp2'
          rw [hp_eq, jetRestrict_single_of_le (subTwoIntMultiIndex_le_subOne R) p.comp 2
            (by simp; omega) (by simp; omega), ← AdjointSensitivity.coordJacobian_apply,
            AdjointSensitivity.coordJacobian_comp hFq_d hg_d, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [hno p.comp h4 i, mul_zero]
        · rw [jetRestrict_single_of_gt (subTwoIntMultiIndex_le_subOne R) p.comp p.order p.order_le
            (by simp; omega), map_zero]
    let J := AdjointSensitivity.coordJacobian F_qvBar Z₀
    have hR_low : ∀ j : Fin (n - 1), (1 : ℤ) ≤ subOneIntMultiIndex R j := fun j ↦ by
      have := hge2 j; simp only [subOneIntMultiIndex_apply]; omega
    let c : Fin (2 * n) → ℝ := fun r ↦
      if r = rLast then -1
      else if h1 : r.1 < n - 1 then J rLast ⟨⟨r.1, h1⟩, 0, Nat.zero_le _, by
        have := hR_low ⟨r.1, h1⟩; omega⟩
      else if h2 : n ≤ r.1 ∧ r.1 < n + (n - 1) then J rLast ⟨⟨r.1 - n, by omega⟩,
        1, Nat.zero_le _, by have := hR_low ⟨r.1 - n, by omega⟩; omega⟩
      else 0
    have hsum0 : ∑ r : Fin (2 * n), c r • J r = 0 := by
      ext p; rw [Finset.sum_apply]
      let eR : Fin (n - 1) ⊕ Fin (n - 1) ↪ Fin (2 * n) :=
        ⟨Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨n + j.1, by omega⟩), fun a b hab ↦ by
          rcases a with j | j <;> rcases b with k | k <;>
            simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
          · congr 1; exact Fin.ext (by simp at hab; omega)
          · exfalso; simp [Fin.ext_iff] at hab; omega
          · exfalso; simp [Fin.ext_iff] at hab; omega
          · congr 1; exact Fin.ext (by simp at hab; omega)⟩
      let rLastVel : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
      have hrLastVel_mem : rLastVel ∈ Finset.univ.erase rLast :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, rLastVel, rLast]; omega, Finset.mem_univ _⟩
      have hmap : Finset.univ.map eR = (Finset.univ.erase rLast).erase rLastVel := by
        ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        refine ⟨?_, fun hr ↦ ?_⟩
        · rintro ⟨j | j, rfl⟩
          · refine ⟨fun h ↦ ?_, fun h ↦ ?_, trivial⟩
            · have hv := congrArg Fin.val h; change j.1 = 2 * n - 1 at hv; omega
            · have hv := congrArg Fin.val h; change j.1 = n - 1 at hv; omega
          · refine ⟨fun h ↦ ?_, fun h ↦ ?_, trivial⟩
            · have hv := congrArg Fin.val h; change n + j.1 = 2 * n - 1 at hv; omega
            · have hv := congrArg Fin.val h; change n + j.1 = n - 1 at hv; omega
        · by_cases h1 : r.1 < n - 1
          · exact ⟨Sum.inl ⟨r.1, h1⟩, Fin.ext rfl⟩
          · have hr_ne1 : r.1 ≠ n - 1 := fun heq ↦ hr.2.1 (Fin.ext heq)
            have hr_ne2 : r.1 ≠ 2 * n - 1 := fun heq ↦ hr.1 (Fin.ext heq)
            have hn2 : 2 ≤ n := hn
            have hr_lt : r.1 < 2 * n := r.2
            exact ⟨Sum.inr ⟨r.1 - n, by omega⟩,
              Fin.ext (by change n + (r.1 - n) = r.1; omega)⟩
      have hc_vel : c rLastVel = 0 := by
        have hn2 : 2 ≤ n := hn
        simp only [c, rLastVel, rLast, Fin.ext_iff]
        split_ifs with h1 h2 h3
        · omega
        · omega
        · rcases h3 with ⟨_, h3b⟩; omega
        · rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast),
        ← Finset.add_sum_erase _ _ hrLastVel_mem, ← hmap, Finset.sum_map,
        Fintype.sum_sum_type]
      have hcl : c rLast = -1 := by simp [c]
      have hcq : ∀ j : Fin (n - 1), c ⟨j.1, by omega⟩ =
          J rLast ⟨j, 0, Nat.zero_le _, by have := hR_low j; omega⟩ := fun j ↦ by
        have hj2 := j.2
        have hne : (⟨j.1, by omega⟩ : Fin (2 * n)) ≠ rLast := by simp [Fin.ext_iff, rLast]; omega
        simp [c, hne, j.2]
      have hcv : ∀ j : Fin (n - 1), c ⟨n + j.1, by omega⟩ =
          J rLast ⟨j, 1, Nat.zero_le _, by have := hR_low j; omega⟩ := fun j ↦ by
        have hne : (⟨n + j.1, by omega⟩ : Fin (2 * n)) ≠ rLast := by
          simp [Fin.ext_iff, rLast]; omega
        simp [c, hne, show ¬ (n + j.1 < n - 1) by omega, show n ≤ n + j.1 ∧ n + j.1 < n + (n - 1)
          by omega, show n + j.1 - n = j.1 by omega]
      change c rLast * J rLast p + (c rLastVel * J rLastVel p +
        ((∑ j : Fin (n - 1), c ⟨j.1, by omega⟩ * J ⟨j.1, by omega⟩ p) +
          (∑ j : Fin (n - 1), c ⟨n + j.1, by omega⟩ * J ⟨n + j.1, by omega⟩ p))) = 0
      simp only [hcl, hc_vel, zero_mul, zero_add, hcq, hcv]
      dsimp only [J]
      have hrow_q' : ∀ j : Fin (n - 1),
          AdjointSensitivity.coordJacobian F_qvBar Z₀ ⟨j.1, by omega⟩ p =
            (Pi.single (⟨j, 0, Nat.zero_le _, by have := hR_low j; omega⟩ :
              JetIdx 0 (subOneIntMultiIndex R)) (1 : ℝ) :
              JetSpace 0 (subOneIntMultiIndex R)) p := fun j ↦ congr_fun (hrow_q j) p
      have hrow_v' : ∀ j : Fin (n - 1),
          AdjointSensitivity.coordJacobian F_qvBar Z₀ ⟨n + j.1, by omega⟩ p =
            (Pi.single (⟨j, 1, Nat.zero_le _, by have := hR_low j; omega⟩ :
              JetIdx 0 (subOneIntMultiIndex R)) (1 : ℝ) :
              JetSpace 0 (subOneIntMultiIndex R)) p := fun j ↦ congr_fun (hrow_v j) p
      simp only [hrow_q', hrow_v']
      have hsum_q : (∑ j : Fin (n - 1),
          AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast
            ⟨j, 0, Nat.zero_le _, by have := hR_low j; omega⟩ *
          (Pi.single (⟨j, 0, Nat.zero_le _, by have := hR_low j; omega⟩ :
            JetIdx 0 (subOneIntMultiIndex R)) (1 : ℝ) :
            JetSpace 0 (subOneIntMultiIndex R)) p) =
          if p.order = 0 then AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast p else 0 := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
        exact sum_ite_jetIdx_eq hR_low 0 zero_le_one
          (fun q ↦ AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast q) p
      have hsum_v : (∑ j : Fin (n - 1),
          AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast
            ⟨j, 1, Nat.zero_le _, by have := hR_low j; omega⟩ *
          (Pi.single (⟨j, 1, Nat.zero_le _, by have := hR_low j; omega⟩ :
            JetIdx 0 (subOneIntMultiIndex R)) (1 : ℝ) :
            JetSpace 0 (subOneIntMultiIndex R)) p) =
          if p.order = 1 then AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast p else 0 := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
        exact sum_ite_jetIdx_eq hR_low 1 le_rfl
          (fun q ↦ AdjointSensitivity.coordJacobian F_qvBar Z₀ rLast q) p
      rw [hsum_q, hsum_v]
      by_cases hp0 : p.order = 0
      · simp [hp0]
      · by_cases hp1 : p.order = 1
        · simp [hp1]
        · rw [hrow_last0 p (by omega)]; simp [hp0, hp1]
    have h0 := Fintype.linearIndependent_iff.mp hJbar_li c hsum0 rLast
    rw [show c rLast = -1 by simp [c]] at h0; norm_num at h0
  · intro j₀ h4 ⟨i, hi_ne⟩
    have hR4 : R j₀ = 4 := le_antisymm (hR_le4 j₀) h4
    have hv3 : AdjointSensitivity.coordJacobian F_v Z₀ i
        ⟨j₀, 3, Nat.zero_le _, by simp; omega⟩ ≠ 0 := by
      have htop := coordJacobian_lagrangianVel_top hlag hZ₀ i j₀ (by omega)
      have hidx1 : (⟨j₀, 3, Nat.zero_le _, by simp; omega⟩ :
          JetIdx 0 (subOneIntMultiIndex R)) =
          ⟨j₀, R j₀ - 1, Nat.zero_le _, by simp; omega⟩ :=
        JetIdx.ext rfl (by dsimp only; omega)
      have hidx2 : (⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ :
          JetIdx 0 (subTwoIntMultiIndex R)) =
          ⟨j₀, R j₀ - 2, Nat.zero_le _, by simp; omega⟩ :=
        JetIdx.ext rfl (by dsimp only; omega)
      rw [hidx1, htop]; rwa [hidx2] at hi_ne
    refine ⟨hR4, ⟨i, hv3⟩, ?_⟩
    let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
    let res_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_nat R)
    let res_v1 := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_add_one_le R)
    have hcomp_v : jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res_v1 Y₀) =
        Z₀ := by ext p; rfl
    have hFv_c2 : ContDiffAt ℝ 2 (fun Z' ↦ F_v Z' i)
        (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res_v1 Y₀)) := by
      rw [hcomp_v]; exact (((contDiffOn_pi.mp hlag.contDiffOn_vParam) i).contDiffAt
        (hlag.isOpen_vDomain.mem_nhds hZ₀)).of_le (by simp)
    have htop_v := coordJacobian_jetTotalDeriv_top (B := subOneIntMultiIndex R)
      hFv_c2 j₀ 3 (by simp; omega)
    rw [hcomp_v] at htop_v
    have htd_v_d : DifferentiableAt ℝ (fun W' ↦ jetTotalDeriv F_v W' i) (res_v1 Y₀) := by
      have htd_cd := contDiffOn_jetTotalDeriv hlag.isOpen_vDomain hlag.contDiffOn_vParam
      exact ((contDiffOn_pi.mp htd_cd) i).contDiffAt
        ((hlag.isOpen_vDomain.preimage
          (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R))).continuous).mem_nhds
          (by change jetRestrict _ _ (res_v1 Y₀) ∈ Ω_v; rw [hcomp_v]; exact hZ₀))
        |>.differentiableAt (by simp)
    have hev_dyn : ((fun W' ↦ jetTotalDeriv F_v W' i) ∘ res_v1) =ᶠ[𝓝 Y₀]
        (fun qvu : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ f qvu.1 qvu.2.1 qvu.2.2 i) ∘
          (fun Y ↦ (F_q (res_q Y), F_v (res_v Y), F_u Y)) :=
      Filter.Eventually.mono (hlag.isOpen_jetDomain.mem_nhds hY₀) fun Y hY ↦
        congr_fun (hlag.dynamics_compat Y hY) i
    have hFu_d : DifferentiableAt ℝ F_u Y₀ :=
      (hlag.contDiffOn_uParam.contDiffAt (hlag.isOpen_jetDomain.mem_nhds hY₀)).differentiableAt
        (by simp)
    have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
      (hlag.isOpen_qDomain.mem_nhds hZ_q₀)).differentiableAt (by simp)
    have hFv_d := (hlag.contDiffOn_vParam.contDiffAt
      (hlag.isOpen_vDomain.mem_nhds hZ₀)).differentiableAt (by simp)
    have hf_d : DifferentiableAt ℝ
        (fun qvu : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ f qvu.1 qvu.2.1 qvu.2.2 i)
        (F_q Z_q₀, F_v Z₀, F_u Y₀) :=
      ((differentiableAt_pi.mp (hlag.contDiff_accel.differentiable (by simp) _)) i)
    have hlhs := htd_v_d.hasFDerivAt.comp Y₀ res_v1.hasFDerivAt
    have hrhs := hf_d.hasFDerivAt.comp Y₀
      ((hFq_d.hasFDerivAt.comp Y₀ res_q.hasFDerivAt).prodMk
        ((hFv_d.hasFDerivAt.comp Y₀ res_v.hasFDerivAt).prodMk hFu_d.hasFDerivAt))
    let q₄ : JetIdx 0 (natToIntMultiIndex R) := ⟨j₀, 4, Nat.zero_le _, by simp; omega⟩
    have happ := DFunLike.congr_fun ((hlhs.congr_of_eventuallyEq hev_dyn.symm).unique hrhs)
      (Pi.single q₄ 1)
    rw [ContinuousLinearMap.comp_apply, jetRestrict_single_of_le (subOneIntMultiIndex_add_one_le R)
      j₀ 4 (by simp; omega) (by simp; omega), ← AdjointSensitivity.coordJacobian_apply] at happ
    have hidx4 : (⟨j₀, 4, Nat.zero_le _, by simp; omega⟩ :
        JetIdx 0 (subOneIntMultiIndex R + 1)) =
        ⟨j₀, 3 + 1, Nat.zero_le _,
          succ_jet_bound ⟨j₀, 3, Nat.zero_le _, by simp; omega⟩⟩ := rfl
    rw [hidx4, htop_v] at happ
    by_contra hno_u; push Not at hno_u
    have hFu_zero : fderiv ℝ F_u Y₀ (Pi.single q₄ 1) = 0 := by
      ext k
      rw [fderiv_pi (differentiableAt_pi.mp hFu_d), ContinuousLinearMap.pi_apply]
      have hk := hno_u k
      rw [AdjointSensitivity.coordJacobian_apply] at hk
      exact hk
    have hres_q_single : res_q (Pi.single q₄ 1) = 0 :=
      jetRestrict_single_of_gt (subTwoIntMultiIndex_le_nat R) j₀ 4 (by simp; omega) (by simp; omega)
    have hres_v_single : res_v (Pi.single q₄ 1) = 0 :=
      jetRestrict_single_of_gt (subOneIntMultiIndex_le_nat R) j₀ 4 (by simp; omega) (by simp; omega)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hres_q_single, hres_v_single,
      map_zero, map_zero, hFu_zero, ← Prod.zero_eq_mk, ← Prod.zero_eq_mk, map_zero] at happ
    exact hv3 happ

end LagrangianFlatness

/-! ### 3. Lagrangian Quasi-Static Feedback Jacobian (Theorem 4) -/

section LagrangianFeedback

/-- **`2n × #κ` Lagrangian Feedback Jacobian**: partial Jacobian of
`(F_q, D_t F_q)` with respect to `y_{[0, κ - 1]}` when `κ ≤ R`. -/
noncomputable def lagrangianFeedbackJacobian {n m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    Matrix (Fin (2 * n)) (JetIdx 0 (subOneIntMultiIndex κ)) ℝ :=
  partialJacLower hκ (packedLagrangianStateParam F_q) Z

lemma lagrangianFeedbackJacobian_def {n m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    lagrangianFeedbackJacobian hκ F_q Z = partialJacLower hκ (packedLagrangianStateParam F_q) Z :=
  rfl

@[simp, grind =] theorem lagrangianFeedbackJacobian_apply {n m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R))
    (r : Fin (2 * n)) (p : JetIdx 0 (subOneIntMultiIndex κ)) :
    lagrangianFeedbackJacobian hκ F_q Z r p =
      AdjointSensitivity.coordJacobian (packedLagrangianStateParam F_q) Z r
        ⟨p.comp, p.order, p.lower_le,
          le_trans p.order_le (subOneIntMultiIndex_le_of_le hκ p.comp)⟩ := rfl

/-- Square `2n × 2n` Lagrangian feedback Jacobian when `κ ≤ R` and
`multiIndexWeight κ = 2 * n`. -/
noncomputable def squareLagrangianFeedbackJacobian {n m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (hweight : multiIndexWeight κ = 2 * n)
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  squarePartialJacLower hκ hweight (packedLagrangianStateParam F_q) Z

lemma squareLagrangianFeedbackJacobian_def {n m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (hweight : multiIndexWeight κ = 2 * n)
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    squareLagrangianFeedbackJacobian hκ hweight F_q Z =
      squarePartialJacLower hκ hweight (packedLagrangianStateParam F_q) Z := rfl

/-- **Theorem 4**:
for a flat Lagrangian control system with `κ ≤ R` and `#κ = 2n`:
(a) linear independence of the differentials `dq, dv, dφ_{[κ]}, dφ_{[κ+1]}, …` is equivalent to
invertibility (`IsUnit`) of `squareLagrangianFeedbackJacobian hκ hweight F_q Z`;
(b) when `squareLagrangianFeedbackJacobian hκ hweight F_q Z₀` is invertible at
`Z₀ = Y₀|_{[0, R-1]}` (`Y₀ ∈ Ω`), the local Implicit Function Theorem produces
`y_{[0, κ-1]} = ψ(q, v, w_{[0, R-κ-1]})` and the quasi-static feedback law
`u = α(q, v, w_{[0, R-κ]}) := F_u(ψ(q, v, w_{[0, R-κ-1]}), w_{[0, R-κ]})`. -/
theorem lagrangian_quasiStaticFeedback_iff {n m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = 2 * n)
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {Y₀ : JetSpace 0 (natToIntMultiIndex R)}
    (hΩ_q : IsOpen Ω_q) (hΩ_v : IsOpen Ω_v) (hΩ : IsOpen Ω)
    (hmaps_q : MapsTo (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)) Ω_v Ω_q)
    (hmaps_v : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_v)
    (hFq : ContDiffOn ℝ ∞ F_q Ω_q) (hFu : ContDiffOn ℝ ∞ F_u Ω) (hY₀ : Y₀ ∈ Ω) :
    (∀ (B_ext : Fin m → ℤ) (hRB : subOneIntMultiIndex R ≤ B_ext)
        (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B_ext j) (Y_ext : JetSpace 0 B_ext),
      jetRestrict le_rfl hRB Y_ext ∈ Ω_v →
      (LinearIndependent ℝ
          (fun r : Fin (2 * n) ⊕ JetIdx κ B_ext ↦
            extendedFeedbackJacobian κ B_ext hRB
              (packedLagrangianStateParam F_q) Y_ext r) ↔
        IsUnit (squareLagrangianFeedbackJacobian hκ hweight F_q
          (jetRestrict le_rfl hRB
            ((jetSplitCLE κ B_ext hκB).symm (jetSplitCLE κ B_ext hκB Y_ext)))))) ∧
    (IsUnit (squareLagrangianFeedbackJacobian hκ hweight F_q
        (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀)) →
      ∃ (W_qv : Set ((Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)))
        (W_full : Set ((Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subIntMultiIndex R κ)))
        (ψ : (Fin n → ℝ) → (Fin n → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
          JetSpace 0 (subOneIntMultiIndex κ))
        (α : (Fin n → ℝ) → (Fin n → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin m → ℝ)),
        let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
        let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
        let q₀ := F_q Z_q₀
        let v₀ := jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z₀)
        let Y_low₀ := (jetSplitNatCLE R κ hκ Y₀).1
        let W₀ := (jetSplitNatCLE R κ hκ Y₀).2
        let W_low₀ := (jetSplitSubOneCLE R κ hκ Z₀).2
        IsOpen W_qv ∧ IsOpen W_full ∧ (q₀, v₀, W_low₀) ∈ W_qv ∧ (q₀, v₀, W₀) ∈ W_full ∧
        ψ q₀ v₀ W_low₀ = Y_low₀ ∧ α q₀ v₀ W₀ = F_u Y₀ ∧
        (∀ (q v : Fin n → ℝ) (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ)),
          (q, v, W_low) ∈ W_qv →
          (jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low) ∈ Ω_v ∧
            F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)
              ((jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low))) = q ∧
            jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R)
              ((jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low))) = v) ∧
        (∀ (q v : Fin n → ℝ) (W : JetSpace 0 (subIntMultiIndex R κ)),
          (q, v, W) ∈ W_full →
          (jetSplitNatCLE R κ hκ).symm
            (ψ q v (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W) ∈ Ω ∧
          α q v W = F_u ((jetSplitNatCLE R κ hκ).symm
            (ψ q v (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W)))) := by
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  have htd_cd : ContDiffOn ℝ ∞ (fun Z ↦ jetTotalDeriv F_q (res₁ Z)) Ω_v :=
    (contDiffOn_jetTotalDeriv hΩ_q hFq).comp res₁.contDiff.contDiffOn fun Z hZ ↦ by
      have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
          res_vq Z := by ext p; rfl
      change jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) ∈ Ω_q
      rw [hreq]; exact hmaps_q hZ
  have hFpv_cd : ContDiffOn ℝ ∞ (packedLagrangianStateParam F_q) Ω_v :=
    (packStateEquiv n).contDiff.comp_contDiffOn
      ((hFq.comp res_vq.contDiff.contDiffOn hmaps_q).prodMk htd_cd)
  refine ⟨fun B_ext hRB hκB Y_ext hY_ext ↦ ?_, fun hreg ↦ ?_⟩
  · rw [squareLagrangianFeedbackJacobian_def, (jetSplitCLE κ B_ext hκB).symm_apply_apply]
    exact linearIndependent_extendedFeedbackJacobian_iff hκ hweight B_ext hRB hκB
      ((hFpv_cd.contDiffAt (hΩ_v.mem_nhds hY_ext)).differentiableAt (by simp))
  obtain ⟨_, W_xw, W_full₀, ψ₀, α₀, _, hWxw_open, hWfull_open, _, hmem_xw, hmem_full, _, _,
    hψ₀, hα₀, hψ_spec, _, hα_spec⟩ :=
    exists_quasiStaticFeedbackLaw hκ hweight hΩ_v hΩ hmaps_v hFpv_cd hFu hY₀ hreg
  let embQvw (qvw : (Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)) :
      (Fin (2 * n) → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ) :=
    (packStateEquiv n (qvw.1, qvw.2.1), qvw.2.2)
  let embQvW (qvW : (Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subIntMultiIndex R κ)) :
      (Fin (2 * n) → ℝ) × JetSpace 0 (subIntMultiIndex R κ) :=
    (packStateEquiv n (qvW.1, qvW.2.1), qvW.2.2)
  have hemb1 : Continuous embQvw :=
    ((packStateEquiv n).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  have hemb2 : Continuous embQvW :=
    ((packStateEquiv n).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  refine ⟨embQvw ⁻¹' W_xw, embQvW ⁻¹' W_full₀,
    fun q v W_low ↦ ψ₀ (packStateEquiv n (q, v)) W_low,
    fun q v W ↦ α₀ (packStateEquiv n (q, v)) W,
    hWxw_open.preimage hemb1, hWfull_open.preimage hemb2, hmem_xw, hmem_full, hψ₀, hα₀,
    fun q v W_low hqvw ↦ ?_, fun q v W hqvW ↦ (hα_spec (packStateEquiv n (q, v)) W hqvW).2⟩
  obtain ⟨_, hmem_v, hpack⟩ := hψ_spec (packStateEquiv n (q, v)) W_low hqvw
  refine ⟨hmem_v, ?_, ?_⟩
  · have h1 := congr_arg (fun x ↦ ((packStateEquiv n).symm x).1) hpack
    simpa [packedLagrangianStateParam] using h1
  · have h2 := congr_arg (fun x ↦ ((packStateEquiv n).symm x).2) hpack
    simpa [packedLagrangianStateParam] using h2

end LagrangianFeedback

end Papers.arxiv_2310_13371

