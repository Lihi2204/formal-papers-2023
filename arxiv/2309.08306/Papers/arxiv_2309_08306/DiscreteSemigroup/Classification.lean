/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08306.DiscreteSemigroup.ModelSpaceDichotomy
public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Hitt

import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic

/-!
# Classification of Nearly Invariant Subspaces for Discrete Automorphism Semigroups

This module formalizes Theorem 2.8 and Theorem 2.9 of Y. Liang and J. R. Partington,
*Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 221–240), under standard Lean axioms.

## Main declarations

- **Hitt pullback stability and nonvanishing necessity**:
  - `Papers.arxiv_2309_08306.range_toeplitz_map_diskAutomorphismCompositionEquiv`,
    `Papers.arxiv_2309_08306.isNearlyInvariant_second_of_hitt`,
    `Papers.arxiv_2309_08306.not_isNearlyInvariant_second_of_hitt_zero`:
    transport of Beurling ranges and Hitt subspaces across disc automorphisms.
- **Single-automorphism classification**:
  - `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_single_iff`:
    complete two-branch characterization of closed nearly $T_\psi^{-1}$-invariant subspaces of
    $H^2(\mathbb{D})$ via Hitt's model-space branch $C_\psi(\mathrm{ran}\,\Phi)$ ($u_0(0) \neq 0$)
    and the forward-invariant Beurling branch $\mathrm{ran}\,T_{\varphi \circ \psi}$
    ($\varphi(0) \neq 0$).
  - `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_single_modelSpace_branch_iff`,
    `Papers.arxiv_2309_08306.map_hitt_range_specific_form`:
    sharp single-branch characterization when $M$ is not a nonzero $T_\psi$-invariant subspace and
    explicit two-case formula $(u_0 \circ \psi) K_{z(\theta \circ \psi)/\psi}$ ($\theta(0) = 0$)
    versus $(1 - \bar{a} z)(u_0 \circ \psi) K_{\theta \circ \psi}$ ($\theta(0) \neq 0$).
- **Two-automorphism semigroup classification**:
  - `Papers.arxiv_2309_08306.isNearlyInvariant_semigroup_two_iff`,
    `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_semigroup_two_iff`,
  - `isClosed_and_isNearlyInvariant_semigroup_two_modelSpace_branch_iff`:
    exact characterization for $\{T_{\psi_1^m \psi_2^n}^{-1} : m, n \in \mathbb{N}\}$ via
    simultaneous nonvanishing at $0$ and $\psi_1(a_2)$.
  - `Papers.arxiv_2309_08306.exists_nearlyInvariant_first_not_second_of_ne`:
    non-redundancy witness when $a_1 \neq a_2$.

## Source correspondence

- `main.tex`, Subsection 2.1 (lines 221–240):
  - `\label{thm Tpsi}` (Theorem 2.8, line 221):
    `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_single_iff`,
    `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_single_modelSpace_branch_iff`,
    `Papers.arxiv_2309_08306.map_hitt_range_specific_form`.
  - `\label{discrete}` (Theorem 2.9, line 231):
    `Papers.arxiv_2309_08306.isNearlyInvariant_semigroup_two_iff`,
    `Papers.arxiv_2309_08306.isClosed_and_isNearlyInvariant_semigroup_two_iff`,
    `isClosed_and_isNearlyInvariant_semigroup_two_modelSpace_branch_iff`,
    `Papers.arxiv_2309_08306.exists_nearlyInvariant_first_not_second_of_ne`.

## Formalization notes

1. In Theorems 2.8 and 2.9 (`main.tex`, lines 221–240), Hitt's decomposition $M = u K_\theta$
   includes the $K = H^2(\mathbb{D})$ ($\theta = 0$) forward-invariant Beurling branch
   $M = \mathrm{ran}\,T_{\varphi \circ \psi_1}$ ($\varphi$ inner, $\varphi(0) \neq 0$) in addition
   to the proper model-space branch $K = K_\theta$ ($\theta$ inner). Both branches are included in
   `isClosed_and_isNearlyInvariant_single_iff` and
   `isClosed_and_isNearlyInvariant_semigroup_two_iff`, while the model-space branch alone holds
   iff $M$ is not a nonzero $T_{\psi_1}$-invariant subspace
   (`isClosed_and_isNearlyInvariant_single_modelSpace_branch_iff`; see also
   `Papers.arxiv_2309_08306.beurling_counterexample_not_modelSpace_hitt_branch`).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open Hardy OperatorTheory TauCeti

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self]

private lemma one_sub_conj_a_mul_ne_zero (a : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a.1 * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz (mem_ball_zero_iff.mp a.2)

private lemma one_sub_norm_a_sq_ne_zero (a : Metric.ball (0 : ℂ) 1) :
    ((1 - ‖a.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
  have hpos : 0 < 1 - ‖a.1‖ ^ 2 := by nlinarith [norm_nonneg a.1]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma mul_diskFunction_cancel_left {u x y : HardySpace} (hu : u ≠ 0)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      u.diskFunction z * x.diskFunction z = u.diskFunction z * y.diskFunction z) : x = y := by
  rw [← sub_eq_zero]
  refine (HardySpace.eqOn_diskFunction_zero_iff (x - y)).mp ?_
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rcases (u.analyticOnNhd_diskFunction 0 h0).eventually_eq_zero_or_eventually_ne_zero with
    hu_zero | hu_ne
  · exact absurd ((HardySpace.eqOn_diskFunction_zero_iff u).mp
      (u.analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected h0 hu_zero)) hu
  · have hxy_nhdsne : (x - y).diskFunction =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [hu_ne, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)]
        with z huz hz
      rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]
      exact sub_eq_zero.mpr (mul_left_cancel₀ huz (h z hz))
    rcases ((x - y).analyticOnNhd_diskFunction 0 h0).eventually_eq_zero_or_eventually_ne_zero
      with hxy_zero | hxy_ne
    · exact (x - y).analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected h0 hxy_zero
    · exfalso
      obtain ⟨z, hz1, hz2⟩ := (hxy_nhdsne.and hxy_ne).exists
      exact hz2 hz1

private lemma diskAutomorphism_one_comp_diskAutomorphism
    (u₁ u₂ : Circle) (a₁ a₂ : Metric.ball (0 : ℂ) 1) :
    ∃ γ : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskAutomorphism u₂ a₂ z =
        (γ : ℂ) *
          diskAutomorphism 1
            ⟨diskAutomorphism u₁ a₁ a₂.1, mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2⟩
            (diskAutomorphism u₁ a₁ z) := by
  have hd12 : 1 - starRingEnd ℂ a₁.1 * a₂.1 ≠ 0 :=
    one_sub_conj_a_mul_ne_zero a₁ (mem_ball_zero_iff.mp a₂.2).le
  have hd21 : 1 - a₁.1 * starRingEnd ℂ a₂.1 ≠ 0 := by
    intro h0
    apply hd12
    have h0' := congrArg (starRingEnd ℂ) h0
    simpa using h0'
  have hnorm_ratio : ‖(1 - starRingEnd ℂ a₁.1 * a₂.1) / (1 - a₁.1 * starRingEnd ℂ a₂.1)‖ = 1 := by
    have hconj : starRingEnd ℂ (1 - starRingEnd ℂ a₁.1 * a₂.1) =
        1 - a₁.1 * starRingEnd ℂ a₂.1 := by
      simp
    rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hd12)]
  let q : Circle :=
    ⟨(1 - starRingEnd ℂ a₁.1 * a₂.1) / (1 - a₁.1 * starRingEnd ℂ a₂.1),
      mem_sphere_zero_iff_norm.mpr hnorm_ratio⟩
  refine ⟨-(u₂ * u₁⁻¹ * q), fun z hz ↦ ?_⟩
  have hdz1 : 1 - starRingEnd ℂ a₁.1 * z ≠ 0 :=
    one_sub_conj_a_mul_ne_zero a₁ (mem_ball_zero_iff.mp hz).le
  have hdz2 : 1 - starRingEnd ℂ a₂.1 * z ≠ 0 :=
    one_sub_conj_a_mul_ne_zero a₂ (mem_ball_zero_iff.mp hz).le
  let w₁ : Metric.ball (0 : ℂ) 1 :=
    ⟨diskAutomorphism u₁ a₁ a₂.1, mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2⟩
  rw [diskAutomorphism_def u₂ a₂ z, diskAutomorphism_def 1 w₁ _, Circle.coe_one, one_mul]
  have hw1_val : w₁.1 = (u₁ : ℂ) * ((a₁.1 - a₂.1) / (1 - starRingEnd ℂ a₁.1 * a₂.1)) :=
    diskAutomorphism_def u₁ a₁ a₂.1
  have hψ1_val : diskAutomorphism u₁ a₁ z =
      (u₁ : ℂ) * ((a₁.1 - z) / (1 - starRingEnd ℂ a₁.1 * z)) :=
    diskAutomorphism_def u₁ a₁ z
  have hu1 : starRingEnd ℂ (u₁ : ℂ) * (u₁ : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]; norm_num
  have hu2 : (u₁ : ℂ) * (u₁⁻¹ : Circle) = 1 := by
    rw [Circle.coe_inv_eq_conj, Complex.mul_conj', Circle.norm_coe]; norm_num
  have hsq : starRingEnd ℂ a₁.1 * a₁.1 = 1 - ((1 - ‖a₁.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have hnum : w₁.1 - diskAutomorphism u₁ a₁ z =
      (u₁ : ℂ) * ((1 - ‖a₁.1‖ ^ 2 : ℝ) : ℂ) * (z - a₂.1) /
        ((1 - starRingEnd ℂ a₁.1 * a₂.1) * (1 - starRingEnd ℂ a₁.1 * z)) := by
    rw [hw1_val, hψ1_val, ← mul_sub, div_sub_div _ _ hd12 hdz1, ← mul_div_assoc]
    congr 1
    linear_combination (u₁ : ℂ) * (a₂.1 - z) * hsq
  have hden : 1 - starRingEnd ℂ w₁.1 * diskAutomorphism u₁ a₁ z =
      ((1 - ‖a₁.1‖ ^ 2 : ℝ) : ℂ) * (1 - starRingEnd ℂ a₂.1 * z) /
        ((1 - a₁.1 * starRingEnd ℂ a₂.1) * (1 - starRingEnd ℂ a₁.1 * z)) := by
    rw [hw1_val, hψ1_val, map_mul, map_div₀, map_sub, map_sub, map_one, map_mul,
      starRingEnd_self_apply]
    have hmul_u : (starRingEnd ℂ (u₁ : ℂ) * ((starRingEnd ℂ a₁.1 - starRingEnd ℂ a₂.1) /
        (1 - a₁.1 * starRingEnd ℂ a₂.1))) *
        ((u₁ : ℂ) * ((a₁.1 - z) / (1 - starRingEnd ℂ a₁.1 * z))) =
        ((starRingEnd ℂ a₁.1 - starRingEnd ℂ a₂.1) * (a₁.1 - z)) /
          ((1 - a₁.1 * starRingEnd ℂ a₂.1) * (1 - starRingEnd ℂ a₁.1 * z)) := by
      calc (starRingEnd ℂ (u₁ : ℂ) * ((starRingEnd ℂ a₁.1 - starRingEnd ℂ a₂.1) /
              (1 - a₁.1 * starRingEnd ℂ a₂.1))) *
            ((u₁ : ℂ) * ((a₁.1 - z) / (1 - starRingEnd ℂ a₁.1 * z)))
          = (starRingEnd ℂ (u₁ : ℂ) * (u₁ : ℂ)) *
              (((starRingEnd ℂ a₁.1 - starRingEnd ℂ a₂.1) / (1 - a₁.1 * starRingEnd ℂ a₂.1)) *
                ((a₁.1 - z) / (1 - starRingEnd ℂ a₁.1 * z))) := by ring
        _ = ((starRingEnd ℂ a₁.1 - starRingEnd ℂ a₂.1) * (a₁.1 - z)) /
              ((1 - a₁.1 * starRingEnd ℂ a₂.1) * (1 - starRingEnd ℂ a₁.1 * z)) := by
            rw [hu1, one_mul, div_mul_div_comm]
    rw [hmul_u, one_sub_div (mul_ne_zero hd21 hdz1)]
    congr 1
    linear_combination (starRingEnd ℂ a₂.1 * z - 1) * hsq
  rw [hnum, hden]
  have h1a : ((1 - ‖a₁.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_sub_norm_a_sq_ne_zero a₁
  have hquot :
      ((u₁ : ℂ) * ((1 - ‖a₁.1‖ ^ 2 : ℝ) : ℂ) * (z - a₂.1) /
          ((1 - starRingEnd ℂ a₁.1 * a₂.1) * (1 - starRingEnd ℂ a₁.1 * z))) /
        (((1 - ‖a₁.1‖ ^ 2 : ℝ) : ℂ) * (1 - starRingEnd ℂ a₂.1 * z) /
          ((1 - a₁.1 * starRingEnd ℂ a₂.1) * (1 - starRingEnd ℂ a₁.1 * z))) =
      -((u₁ : ℂ) * ((1 - a₁.1 * starRingEnd ℂ a₂.1) / (1 - starRingEnd ℂ a₁.1 * a₂.1)) *
        ((a₂.1 - z) / (1 - starRingEnd ℂ a₂.1 * z))) := by
    generalize (u₁ : ℂ) = c₁
    have hnum_rhs :
        c₁ * ((1 - a₁.1 * starRingEnd ℂ a₂.1) / (1 - starRingEnd ℂ a₁.1 * a₂.1)) *
            ((a₂.1 - z) / (1 - starRingEnd ℂ a₂.1 * z)) =
          (c₁ * ((1 - a₁.1 * starRingEnd ℂ a₂.1) * (a₂.1 - z))) /
            ((1 - starRingEnd ℂ a₁.1 * a₂.1) * (1 - starRingEnd ℂ a₂.1 * z)) := by
      rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc]
    rw [div_div_div_eq, hnum_rhs, ← neg_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd12 hdz1) (mul_ne_zero h1a hdz2))
        (mul_ne_zero hd12 hdz2)]
    ring
  rw [hquot]
  have hγ_coe : ((-(u₂ * u₁⁻¹ * q) : Circle) : ℂ) =
      -((u₂ : ℂ) * (u₁⁻¹ : Circle) *
        ((1 - starRingEnd ℂ a₁.1 * a₂.1) / (1 - a₁.1 * starRingEnd ℂ a₂.1))) := by
    rw [Circle.coe_neg, Circle.coe_mul, Circle.coe_mul]
  rw [hγ_coe]
  have hq_inv :
      ((1 - starRingEnd ℂ a₁.1 * a₂.1) / (1 - a₁.1 * starRingEnd ℂ a₂.1)) *
        ((1 - a₁.1 * starRingEnd ℂ a₂.1) / (1 - starRingEnd ℂ a₁.1 * a₂.1)) = 1 :=
    (div_mul_div_cancel₀ hd21).trans (div_self hd12)
  linear_combination
    -((u₂ : ℂ) * ((a₂.1 - z) / (1 - starRingEnd ℂ a₂.1 * z))) * hu2 -
      (u₂ : ℂ) * ((u₁ : ℂ) * (u₁⁻¹ : Circle)) * ((a₂.1 - z) / (1 - starRingEnd ℂ a₂.1 * z)) *
        hq_inv

/-- Precomposition along $\psi = \psi_{u, a}$ maps the Beurling range $\mathrm{ran}\,T_\varphi$ to
$\mathrm{ran}\,T_{\varphi \circ \psi}$ for every inner multiplier $\varphi$. -/
theorem range_toeplitz_map_diskAutomorphismCompositionEquiv
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ) :
    ((toeplitz φ).range).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (toeplitz (compDiskAutomorphismLinf u a φ)).range := by
  have hcomp_alg := compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra u a
    hφ.mem_hardyMultiplierAlgebra
  have hcomm (g : HardySpace) :
      diskAutomorphismCompositionEquiv u a (toeplitz φ g) =
        toeplitz (compDiskAutomorphismLinf u a φ) (diskAutomorphismCompositionEquiv u a g) :=
    ext_diskFunction fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hψz := mapsTo_ball_diskAutomorphism u a hz
      rw [diskFunction_diskAutomorphismCompositionEquiv u a _ hz,
        diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra g (mem_ball_zero_iff.mp hψz),
        diskFunction_toeplitz_apply hcomp_alg _ hz1,
        diskFunction_toeplitz_compDiskAutomorphismLinf u a hφ.mem_hardyMultiplierAlgebra hz,
        diskFunction_diskAutomorphismCompositionEquiv u a g hz]
  ext f
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨diskAutomorphismCompositionEquiv u a g, (hcomm g).symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨toeplitz φ ((diskAutomorphismCompositionEquiv u a).symm h),
      ⟨(diskAutomorphismCompositionEquiv u a).symm h, rfl⟩, ?_⟩
    change diskAutomorphismCompositionEquiv u a
      (toeplitz φ ((diskAutomorphismCompositionEquiv u a).symm h)) =
      toeplitz (compDiskAutomorphismLinf u a φ) h
    rw [hcomm, ContinuousLinearEquiv.apply_symm_apply]

private lemma isClosed_map_diskAutomorphismCompositionEquiv_iff
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (N : Submodule ℂ HardySpace) :
    IsClosed
        ((N.map (diskAutomorphismCompositionEquiv u a).toLinearMap : Submodule ℂ HardySpace) :
          Set HardySpace) ↔
      IsClosed (N : Set HardySpace) := by
  let e := diskAutomorphismCompositionEquiv u a
  have himg : ((N.map e.toLinearMap : Submodule ℂ HardySpace) : Set HardySpace) =
      e.toHomeomorph '' (N : Set HardySpace) := by
    ext x; simp [e]
  rw [himg, e.toHomeomorph.isClosed_image]

private lemma isNearlyInvariant_map_diskAutomorphismCompositionEquiv_iff
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (N : Submodule ℂ HardySpace) :
    IsNearlyBackwardShiftInvariant N ↔
      IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u a))
        (N.map (diskAutomorphismCompositionEquiv u a).toLinearMap) := by
  rw [isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift, hardyShift_def]
  exact isNearlyInvariant_map_iff_of_conj (diskAutomorphismCompositionEquiv u a)
    (compositionOp_toeplitz_fourierLp_one_inv_eq u a).2 N

private lemma hardyBasis_repr_eq_diskFunction_zero_adjoint_pow (y : HardySpace) (n : ℕ) :
    hardyBasis.repr y n = (((ContinuousLinearMap.adjoint hardyShift) ^ n) y).diskFunction 0 := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_apply_eq_self, HardySpace.diskFunction_apply_zero,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, ← hardyBasis_repr]
  | succ m ih =>
    rw [← hardyBasis_repr_adjoint_hardyShift, ih, ← mul_apply_eq_comp, ← pow_succ]

/-- Sufficiency of nonvanishing at $\psi_1(a_2)$ for near $T_{\psi_2}^{-1}$-invariance of a
pulled-back Hitt subspace $C_{\psi_1}(\mathrm{ran}\,\Phi)$. -/
theorem isNearlyInvariant_second_of_hitt
    {u₁ u₂ : Circle} {a₁ a₂ : Metric.ball (0 : ℂ) 1}
    {K : Submodule ℂ HardySpace}
    (hK_near : ∀ w : Metric.ball (0 : ℂ) 1,
      IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier 1 w)) K)
    {u₀ : HardySpace}
    (hu₀_w : u₀.diskFunction (diskAutomorphism u₁ a₁ a₂.1) ≠ 0)
    (Φ : K →ₗᵢ[ℂ] HardySpace)
    (hΦ : ∀ (k : K) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) :
    IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u₂ a₂))
      ((LinearMap.range Φ.toLinearMap).map
        (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap) := by
  let C₁ := diskAutomorphismCompositionEquiv u₁ a₁
  let w₁ : Metric.ball (0 : ℂ) 1 :=
    ⟨diskAutomorphism u₁ a₁ a₂.1, mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2⟩
  obtain ⟨γ, hγ⟩ := diskAutomorphism_one_comp_diskAutomorphism u₁ u₂ a₁ a₂
  rw [isNearlyInvariant_iff]
  rintro g ⟨_, ⟨k, rfl⟩, hgk⟩
  change C₁ (Φ k) = toeplitz (diskAutomorphismMultiplier u₂ a₂) g at hgk
  have hka : (C₁ (Φ k)).diskFunction a₂.1 = 0 := by
    rw [hgk, diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u₂ a₂).mem_hardyMultiplierAlgebra g
        (mem_ball_zero_iff.mp a₂.2),
      diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ a₂.2,
      diskAutomorphism_apply_center, zero_mul]
  rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ _ a₂.2,
    hΦ k _ (mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2)] at hka
  have hkw : (k : HardySpace).diskFunction w₁.1 = 0 :=
    (mul_eq_zero.mp hka).resolve_left hu₀_w
  obtain ⟨h, hh⟩ :=
    (mem_range_toeplitz_diskAutomorphismMultiplier_iff 1 w₁ (k : HardySpace)).mpr hkw
  change toeplitz (diskAutomorphismMultiplier 1 w₁) h = (k : HardySpace) at hh
  have hh_mem : h ∈ K :=
    (isNearlyInvariant_iff.mp (hK_near w₁)) h (hh ▸ k.2)
  let h' : K := (starRingEnd ℂ (γ : ℂ)) • ⟨h, hh_mem⟩
  refine ⟨Φ h', ⟨h', rfl⟩, ?_⟩
  change C₁ (Φ h') = g
  let ψ1w : HardySpace := toeplitz (diskAutomorphismMultiplier 1 w₁) (hardyBasis 0)
  have hψ1w_ne : ψ1w ≠ 0 := by
    intro h0
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier
      (isInnerMultiplier_diskAutomorphismMultiplier 1 w₁) (hardyBasis 0)
    dsimp only [ψ1w] at h0
    rw [h0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  have hsymm_eq : C₁.symm g = Φ h' := by
    refine mul_diskFunction_cancel_left hψ1w_ne fun ζ hζ ↦ ?_
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    let z : ℂ := diskAutomorphismInv u₁ a₁ ζ
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_diskAutomorphismInv u₁ a₁ hζ
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hψ1z : diskAutomorphism u₁ a₁ z = ζ :=
      diskAutomorphism_comp_inv u₁ a₁ hζ1.le
    have hfg := congrArg (fun f : HardySpace ↦ f.diskFunction z) hgk
    rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (Φ k) hz,
      hΦ k _ (by rw [hψ1z]; exact hζ),
      ← hh, diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier 1 w₁).mem_hardyMultiplierAlgebra h
        (by rw [hψ1z]; exact hζ1),
      diskFunction_toeplitz_diskAutomorphismMultiplier 1 w₁ (by rw [hψ1z]; exact hζ),
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u₂ a₂).mem_hardyMultiplierAlgebra g hz1,
      diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ hz, hγ z hz, hψ1z] at hfg
    have hsymm_z : (C₁.symm g).diskFunction ζ = g.diskFunction z := by
      have hg_eq : g = C₁ (C₁.symm g) := (C₁.apply_symm_apply g).symm
      have hg_z := congrArg (fun f : HardySpace ↦ f.diskFunction z) hg_eq
      rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (C₁.symm g) hz, hψ1z] at hg_z
      exact hg_z.symm
    dsimp only [ψ1w]
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 w₁ hζ, hsymm_z,
      hΦ h' ζ hζ, Submodule.coe_smul, HardySpace.diskFunction_smul]
    have hγu : (γ : ℂ) * starRingEnd ℂ (γ : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination -starRingEnd ℂ (γ : ℂ) * hfg -
      diskAutomorphism 1 w₁ ζ * g.diskFunction z * hγu
  calc C₁ (Φ h') = C₁ (C₁.symm g) := congrArg C₁ hsymm_eq.symm
    _ = g := C₁.apply_symm_apply g

private lemma exists_diskFunction_zero_ne_zero_of_nearlyBackwardShiftInvariant
    {N : Submodule ℂ HardySpace} (hN_inv : IsNearlyBackwardShiftInvariant N) (hN_ne : N ≠ ⊥) :
    ∃ f ∈ N, f.diskFunction 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hN_ne
  rw [eq_bot_iff]
  intro f hf
  have hiter : ∀ n : ℕ, ∃ g ∈ N, (hardyShift ^ n) g = f := by
    intro n
    induction n generalizing f with
    | zero => exact ⟨f, hf, by simp⟩
    | succ m ih =>
      obtain ⟨f₁, hf₁⟩ := (mem_range_hardyShift_iff f).mpr (hall f hf)
      change hardyShift f₁ = f at hf₁
      have hf₁N : f₁ ∈ N :=
        (isNearlyInvariant_iff.mp
          ((isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift N).mp hN_inv))
          f₁ (hf₁ ▸ hf)
      obtain ⟨g, hgN, hgf₁⟩ := ih hf₁N
      refine ⟨g, hgN, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hgf₁, hf₁]
  have hadj_S (x : HardySpace) : ContinuousLinearMap.adjoint hardyShift (hardyShift x) = x := by
    apply hardyBasis.repr.injective; ext k
    rw [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_apply_apply,
      HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k]
    exact ({ toLinearMap := hardyShift.toLinearMap, norm_map' := norm_hardyShift_apply } :
      HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map _ _
  have hadj_n : ∀ (k : ℕ) (x : HardySpace),
      ((ContinuousLinearMap.adjoint hardyShift) ^ k) ((hardyShift ^ (k + 1)) x) =
        hardyShift x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ m ihm =>
      intro x
      rw [pow_succ (ContinuousLinearMap.adjoint hardyShift) m, mul_apply_eq_comp,
        pow_succ' hardyShift (m + 1), mul_apply_eq_comp, hadj_S, ihm]
  apply Submodule.mem_bot ℂ |>.mpr
  apply hardyBasis.repr.injective; ext n
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
  obtain ⟨g, -, rfl⟩ := hiter (n + 1)
  have hrepr := congrArg (fun x : HardySpace ↦ x.diskFunction 0) (hadj_n n g)
  rw [← hardyBasis_repr_eq_diskFunction_zero_adjoint_pow,
    diskFunction_hardyShift _ (by simp : ‖(0 : ℂ)‖ < 1), zero_mul] at hrepr
  exact hrepr

/-- Necessity of nonvanishing at $\psi_1(a_2)$: if $u_0(\psi_1(a_2)) = 0$, $K$ is nearly
$T_{b_{\psi_1(a_2)}}^{-1}$-invariant, and $M = C_{\psi_1}(\mathrm{ran}\,\Phi) \neq \bot$, then $M$
is not nearly $T_{\psi_2}^{-1}$-invariant. -/
theorem not_isNearlyInvariant_second_of_hitt_zero
    {u₁ u₂ : Circle} {a₁ a₂ : Metric.ball (0 : ℂ) 1}
    {K : Submodule ℂ HardySpace}
    (hK_near : IsNearlyInvariant
      (toeplitz (diskAutomorphismMultiplier 1
        ⟨diskAutomorphism u₁ a₁ a₂.1, mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2⟩)) K)
    {u₀ : HardySpace}
    (hu₀_0 : u₀.diskFunction 0 ≠ 0)
    (hu₀_w : u₀.diskFunction (diskAutomorphism u₁ a₁ a₂.1) = 0)
    (Φ : K →ₗᵢ[ℂ] HardySpace)
    (hΦ : ∀ (k : K) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z)
    (hM_ne : ((LinearMap.range Φ.toLinearMap).map
      (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap) ≠ ⊥) :
    ¬ IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u₂ a₂))
        ((LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap) := by
  intro hinv
  let C₁ := diskAutomorphismCompositionEquiv u₁ a₁
  let w₁ : Metric.ball (0 : ℂ) 1 :=
    ⟨diskAutomorphism u₁ a₁ a₂.1, mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2⟩
  let Cw := diskAutomorphismCompositionEquiv 1 w₁
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    apply hM_ne
    rw [eq_bot_iff]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hk0 : (k : HardySpace) = 0 := Submodule.mem_bot ℂ |>.mp (hbot ▸ k.2)
    have hkeq : k = 0 := Subtype.ext hk0
    simp [hkeq]
  let N' : Submodule ℂ HardySpace := K.map Cw.symm.toLinearMap
  have hN'_map : N'.map Cw.toLinearMap = K := by
    rw [← Submodule.map_comp]
    have hid : Cw.toLinearMap.comp Cw.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ Cw.apply_symm_apply x
    rw [hid, Submodule.map_id]
  have hN'_ne : N' ≠ ⊥ := fun hbot ↦ hK_ne (by rw [← hN'_map, hbot, Submodule.map_bot])
  have hN'_inv : IsNearlyBackwardShiftInvariant N' :=
    (isNearlyInvariant_map_diskAutomorphismCompositionEquiv_iff 1 w₁ N').mpr
      (hN'_map.symm ▸ hK_near)
  obtain ⟨g₀, ⟨k₀', hk₀'_mem, hgk₀⟩, hg₀_0⟩ :=
    exists_diskFunction_zero_ne_zero_of_nearlyBackwardShiftInvariant hN'_inv hN'_ne
  let k₀ : K := ⟨k₀', hk₀'_mem⟩
  have hk₀_w : (k₀ : HardySpace).diskFunction w₁.1 ≠ 0 := by
    change Cw.symm k₀' = g₀ at hgk₀
    rw [← hgk₀,
      diskFunction_diskAutomorphismCompositionEquiv_symm 1 w₁ k₀' (mem_ball_self zero_lt_one)]
      at hg₀_0
    have hinv0 : diskAutomorphismInv 1 w₁ 0 = w₁.1 := by simp [diskAutomorphismInv_def]
    rwa [hinv0] at hg₀_0
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_0 (by rw [h0, HardySpace.diskFunction_zero])
  have hu₀_comp_ne : C₁ u₀ ≠ 0 := fun h0 ↦ hu₀_ne (C₁.injective (h0.trans (map_zero C₁).symm))
  let f₀ : HardySpace := C₁ (Φ k₀)
  have hf₀_mem : f₀ ∈ (LinearMap.range Φ.toLinearMap).map C₁.toLinearMap := ⟨Φ k₀, ⟨k₀, rfl⟩, rfl⟩
  have hf₀_a₂ : f₀.diskFunction a₂.1 = 0 := by
    rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ _ a₂.2,
      hΦ k₀ _ (mapsTo_ball_diskAutomorphism u₁ a₁ a₂.2), hu₀_w, zero_mul]
  obtain ⟨g, hg⟩ := (mem_range_toeplitz_diskAutomorphismMultiplier_iff u₂ a₂ f₀).mpr hf₀_a₂
  change toeplitz (diskAutomorphismMultiplier u₂ a₂) g = f₀ at hg
  have hg_mem : g ∈ (LinearMap.range Φ.toLinearMap).map C₁.toLinearMap :=
    (isNearlyInvariant_iff.mp hinv) g (hg ▸ hf₀_mem)
  obtain ⟨_, ⟨k₁, rfl⟩, hgk₁⟩ := hg_mem
  change C₁ (Φ k₁) = g at hgk₁
  have heq_k :
      C₁ (k₀ : HardySpace) =
        toeplitz (diskAutomorphismMultiplier u₂ a₂) (C₁ (k₁ : HardySpace)) := by
    refine mul_diskFunction_cancel_left hu₀_comp_ne fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hψ1z := mapsTo_ball_diskAutomorphism u₁ a₁ hz
    have hfg := congrArg (fun f : HardySpace ↦ f.diskFunction z) hg
    dsimp only [f₀, C₁] at hfg
    rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (Φ k₀) hz, hΦ k₀ _ hψ1z,
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u₂ a₂).mem_hardyMultiplierAlgebra g hz1,
      diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ hz, ← hgk₁,
      diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (Φ k₁) hz, hΦ k₁ _ hψ1z] at hfg
    dsimp only [C₁]
    rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ u₀ hz,
      diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (k₀ : HardySpace) hz, ← hfg,
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u₂ a₂).mem_hardyMultiplierAlgebra _ hz1,
      diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ hz,
      diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (k₁ : HardySpace) hz]
    ring
  have hev := congrArg (fun f : HardySpace ↦ f.diskFunction a₂.1) heq_k
  dsimp only [C₁] at hev
  rw [diskFunction_diskAutomorphismCompositionEquiv u₁ a₁ (k₀ : HardySpace) a₂.2,
    diskFunction_toeplitz_apply
      (isInnerMultiplier_diskAutomorphismMultiplier u₂ a₂).mem_hardyMultiplierAlgebra _
      (mem_ball_zero_iff.mp a₂.2),
    diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ a₂.2,
    diskAutomorphism_apply_center, zero_mul] at hev
  exact hk₀_w hev

private lemma isClosed_range_hitt_map_compositionOp
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {K : Submodule ℂ HardySpace} (hK_closed : IsClosed (K : Set HardySpace))
    (Φ : K →ₗᵢ[ℂ] HardySpace) :
    IsClosed (((LinearMap.range Φ.toLinearMap).map
      (diskAutomorphismCompositionEquiv u a).toLinearMap : Submodule ℂ HardySpace) :
      Set HardySpace) := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  rw [isClosed_map_diskAutomorphismCompositionEquiv_iff]
  exact Φ.isometry.isClosedEmbedding.isClosed_range

private lemma isClosed_range_toeplitz_compDiskAutomorphism
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {φ : LinfT} (hφ : IsInnerMultiplier φ) :
    IsClosed (((toeplitz (compDiskAutomorphismLinf u a φ)).range : Submodule ℂ HardySpace) :
      Set HardySpace) :=
  isClosed_range_toeplitz_of_isInnerMultiplier (isInnerMultiplier_compDiskAutomorphismLinf u a hφ)

/-! ### Single-automorphism classification (Theorem 2.8) -/

/-- Complete two-branch classification of closed nearly $T_\psi^{-1}$-invariant subspaces
$M \subseteq H^2(\mathbb{D})$ for a single disc automorphism $\psi = \psi_{u, a}$:
either $M = C_\psi(\mathrm{ran}\,\Phi)$ for a linear isometry $\Phi : K_\theta \to_{\mathrm{li}}
H^2(\mathbb{D})$ realizing multiplication by $u_0 \in H^2(\mathbb{D})$ with $u_0(0) \neq 0$
(where $\theta$ is inner), or $M = \mathrm{ran}\,T_{\varphi \circ \psi}$ for an inner multiplier
$\varphi$ with $\varphi(0) \neq 0$ (the $K = H^2(\mathbb{D})$ forward-invariant Beurling
branch). -/
theorem isClosed_and_isNearlyInvariant_single_iff
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace) :
    IsClosed (M : Set HardySpace) ∧
        IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u a)) M ↔
      (∃ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
          (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace),
        IsInnerMultiplier θ ∧
        u₀.diskFunction 0 ≠ 0 ∧
        (∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) ∧
        M = (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u a).toLinearMap) ∨
      (∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier φ ∧
        (toeplitz φ (hardyBasis 0)).diskFunction 0 ≠ 0 ∧
        M = (toeplitz (compDiskAutomorphismLinf u a φ)).range) := by
  let C := diskAutomorphismCompositionEquiv u a
  constructor
  · rintro ⟨hM_closed, hM_inv⟩
    let N : Submodule ℂ HardySpace := M.map C.symm.toLinearMap
    have hNM : N.map C.toLinearMap = M := by
      rw [← Submodule.map_comp]
      have hid : C.toLinearMap.comp C.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ C.apply_symm_apply x
      rw [hid, Submodule.map_id]
    have hN_closed : IsClosed (N : Set HardySpace) := by
      rwa [← isClosed_map_diskAutomorphismCompositionEquiv_iff u a N, hNM]
    have hN_inv : IsNearlyBackwardShiftInvariant N :=
      (isNearlyInvariant_map_diskAutomorphismCompositionEquiv_iff u a N).mpr (hNM.symm ▸ hM_inv)
    by_cases hN_bot : N = ⊥
    · left
      let Φ0 : modelSpace (1 : LinfT) →ₗᵢ[ℂ] HardySpace :=
        (modelSpace (1 : LinfT)).subtypeₗᵢ
      refine ⟨1, hardyBasis 0, Φ0, isInnerMultiplier_one, ?_, ?_, ?_⟩
      · rw [HardySpace.diskFunction_hardyBasis, pow_zero]; exact one_ne_zero
      · intro k z hz
        rw [HardySpace.diskFunction_hardyBasis, pow_zero, one_mul]; rfl
      · rw [← hNM, hN_bot, Submodule.map_bot]
        have hran0 : LinearMap.range Φ0.toLinearMap = ⊥ := by
          rw [eq_bot_iff]
          rintro _ ⟨k, rfl⟩
          have hk0 : (k : HardySpace) = 0 := Submodule.mem_bot ℂ |>.mp (modelSpace_one ▸ k.2)
          exact Submodule.mem_bot ℂ |>.mpr hk0
        rw [hran0, Submodule.map_bot]
    · have : CompleteSpace N := hN_closed.completeSpace_coe
      let R : Submodule ℂ HardySpace :=
        N ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
      have hR_closed : IsClosed (R : Set HardySpace) :=
        hN_closed.inter (isometry_hardyShift.isClosedEmbedding.isClosed_range)
      have : CompleteSpace R := hR_closed.completeSpace_coe
      have hR_ne_N : R ≠ N := by
        intro hRN
        obtain ⟨f, hfN, hf0⟩ :=
          exists_diskFunction_zero_ne_zero_of_nearlyBackwardShiftInvariant hN_inv hN_bot
        have hfR : f ∈ R := hRN.symm ▸ hfN
        exact hf0 ((mem_range_hardyShift_iff f).mp hfR.2)
      have horth_nontriv : N ⊓ Rᗮ ≠ ⊥ := by
        intro hbot
        apply hR_ne_N
        refine le_antisymm inf_le_left fun f hf ↦ ?_
        have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := R) f
        have hqR : Rᗮ.starProjection f ∈ Rᗮ := Submodule.starProjection_apply_mem Rᗮ f
        have hqN : Rᗮ.starProjection f = f - R.starProjection f := by
          rw [eq_sub_iff_add_eq, add_comm]; exact hsplit
        have hqN_mem : Rᗮ.starProjection f ∈ N := by
          rw [hqN]
          exact N.sub_mem hf ((Submodule.starProjection_apply_mem R f).1)
        have hq0 : Rᗮ.starProjection f = 0 :=
          Submodule.mem_bot ℂ |>.mp (hbot ▸ ⟨hqN_mem, hqR⟩)
        rw [hq0, add_zero] at hsplit
        exact hsplit ▸ Submodule.starProjection_apply_mem R f
      obtain ⟨v, hv_mem⟩ : ∃ v ∈ N ⊓ Rᗮ, v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply horth_nontriv
        rw [eq_bot_iff]
        exact fun x hx ↦ Submodule.mem_bot ℂ |>.mpr (hall x hx)
      let u₀ : HardySpace := ((‖v‖ : ℂ)⁻¹) • v
      have hu₀N : u₀ ∈ N := N.smul_mem _ hv_mem.1.1
      have hu₀_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_mem.2)]
      have hu₀_orth : ∀ f ∈ R, ⟪u₀, f⟫_ℂ = 0 := by
        intro f hf
        dsimp only [u₀]
        rw [inner_smul_left,
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal R v).mp hv_mem.1.2 f hf), mul_zero]
      obtain ⟨K, hK_closed, hK_inv, _, Φ, hΦ_ran, hΦ_disk, _, _, hK_dich⟩ :=
        exists_hitt_factorization hN_closed hN_inv hu₀N hu₀_norm hu₀_orth
      have hu₀_0 : u₀.diskFunction 0 ≠ 0 := by
        intro h0
        have hu₀R : u₀ ∈ R := ⟨hu₀N, (mem_range_hardyShift_iff u₀).mpr h0⟩
        have hinner := hu₀_orth u₀ hu₀R
        rw [inner_self_eq_zero] at hinner
        have : ‖u₀‖ = 0 := by rw [hinner, norm_zero]
        linarith [hu₀_norm]
      rcases hK_dich with rfl | ⟨θ, hθ, rfl⟩
      · right
        have hN_invS : ∀ f ∈ N, hardyShift f ∈ N := by
          intro f hf
          rw [← hΦ_ran] at hf ⊢
          obtain ⟨k, rfl⟩ := hf
          refine ⟨⟨hardyShift (k : HardySpace), Submodule.mem_top⟩,
            ext_diskFunction fun z hz ↦ ?_⟩
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          simp only [LinearIsometry.coe_toLinearMap]
          rw [hΦ_disk ⟨hardyShift (k : HardySpace), Submodule.mem_top⟩ z hz,
            diskFunction_hardyShift _ hz1, diskFunction_hardyShift _ hz1, hΦ_disk k z hz]
          ring
        obtain ⟨φ, hφ, hφ_ran⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant
          N hN_bot hN_closed hN_invS
        refine ⟨φ, hφ, ?_, ?_⟩
        · intro hφ0
          have hN_le : N ≤ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) := by
            rw [← hφ_ran]
            rintro _ ⟨g, rfl⟩
            simp only [ContinuousLinearMap.coe_coe]
            rw [mem_range_hardyShift_iff,
              diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra g
                (by simp : ‖(0 : ℂ)‖ < 1),
              hφ0, zero_mul]
          exact hR_ne_N (le_antisymm inf_le_left (le_inf le_rfl hN_le))
        · rw [← hNM, ← hφ_ran, range_toeplitz_map_diskAutomorphismCompositionEquiv u a hφ]
      · left
        refine ⟨θ, u₀, Φ, hθ, hu₀_0, hΦ_disk, ?_⟩
        rw [← hNM, hΦ_ran]
  · rintro (⟨θ, u₀, Φ, hθ, hu₀_0, hΦ_disk, rfl⟩ | ⟨φ, hφ, hφ0, rfl⟩)
    · refine ⟨isClosed_range_hitt_map_compositionOp u a (isClosed_modelSpace θ) Φ, ?_⟩
      rw [← isNearlyInvariant_map_diskAutomorphismCompositionEquiv_iff]
      exact (isNearlyBackwardShiftInvariant_of_hitt_factorization hu₀_0
        (isClosed_modelSpace θ)
        (fun k hk ↦ adjoint_hardyShift_mapsTo_modelSpace hθ.mem_hardyMultiplierAlgebra hk)
        Φ hΦ_disk).2
    · refine ⟨isClosed_range_toeplitz_compDiskAutomorphism u a hφ, ?_⟩
      rw [← range_toeplitz_map_diskAutomorphismCompositionEquiv u a hφ,
        ← isNearlyInvariant_map_diskAutomorphismCompositionEquiv_iff,
        isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift]
      rw [isNearlyInvariant_iff]
      rintro g ⟨h, hh⟩
      change toeplitz φ h = hardyShift g at hh
      have hh0 : h.diskFunction 0 = 0 := by
        have hev := congrArg (fun f : HardySpace ↦ f.diskFunction 0) hh
        rw [diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra h
            (by simp : ‖(0 : ℂ)‖ < 1),
          diskFunction_hardyShift _ (by simp : ‖(0 : ℂ)‖ < 1), zero_mul] at hev
        exact (mul_eq_zero.mp hev).resolve_left hφ0
      obtain ⟨h₁, hh₁⟩ := (mem_range_hardyShift_iff h).mpr hh0
      change hardyShift h₁ = h at hh₁
      have hcomm : hardyShift (toeplitz φ h₁) = hardyShift g := by
        rw [← hh, ← hh₁]
        exact ext_diskFunction fun z hz ↦ by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [diskFunction_hardyShift _ hz1,
            diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra h₁ hz1,
            diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra (hardyShift h₁) hz1,
            diskFunction_hardyShift _ hz1]
          ring
      exact ⟨h₁, isometry_hardyShift.injective hcomm⟩

/-- Sharp single-branch characterization for a single disc automorphism: when $M$ is not a nonzero
$T_\psi$-invariant subspace, $M$ is closed and nearly $T_\psi^{-1}$-invariant if and only if
it lies in Hitt's model-space branch $C_\psi(\mathrm{ran}\,\Phi)$ with $u_0(0) \neq 0$. -/
theorem isClosed_and_isNearlyInvariant_single_modelSpace_branch_iff
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace)
    (hnot_inv : M = ⊥ ∨ ¬ ∀ f ∈ M, toeplitz (diskAutomorphismMultiplier u a) f ∈ M) :
    IsClosed (M : Set HardySpace) ∧
        IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u a)) M ↔
      ∃ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
        (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace),
        IsInnerMultiplier θ ∧
        u₀.diskFunction 0 ≠ 0 ∧
        (∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) ∧
        M = (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u a).toLinearMap := by
  rw [isClosed_and_isNearlyInvariant_single_iff]
  refine ⟨fun h ↦ h.resolve_right ?_, fun h ↦ Or.inl h⟩
  rintro ⟨φ, hφ, _, rfl⟩
  have hϑ := isInnerMultiplier_compDiskAutomorphismLinf u a hφ
  rcases hnot_inv with hbot | hnot
  · have he0 : toeplitz (compDiskAutomorphismLinf u a φ) (hardyBasis 0) ∈
        (⊥ : Submodule ℂ HardySpace) := hbot ▸ ⟨hardyBasis 0, rfl⟩
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ (hardyBasis 0)
    rw [Submodule.mem_bot ℂ |>.mp he0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  · apply hnot
    rintro _ ⟨g, rfl⟩
    refine ⟨toeplitz (diskAutomorphismMultiplier u a) g, ?_⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      toeplitz_comp_of_analytic _ _
        ((mem_hardyMultiplierAlgebra_iff _).mp
          (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra),
      toeplitz_comp_of_analytic _ _
        ((mem_hardyMultiplierAlgebra_iff _).mp hϑ.mem_hardyMultiplierAlgebra),
      mul_comm]

/-- Explicit Toeplitz-kernel and two-case model-space representation of the pulled-back Hitt
subspace $C_\psi(\mathrm{ran}\,\Phi) =
(u_0 \circ \psi)\,\ker T_{(\bar{\theta} \circ \psi)\psi / z}$:
it equals $(u_0 \circ \psi)\,K_{z(\theta \circ \psi)/\psi}$ when $\theta(0) = 0$ and
$(1 - \bar{a} z)(u_0 \circ \psi)\,K_{\theta \circ \psi}$ in general (in particular when
$\theta(0) \neq 0$). -/
theorem map_hitt_range_specific_form
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (u₀ : HardySpace) (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace)
    (hΦ : ∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) :
    (∀ f : HardySpace,
      f ∈ (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u a).toLinearMap ↔
        ∃ h ∈ (toeplitz (star (compDiskAutomorphismLinf u a θ) * diskAutomorphismMultiplier u a *
            fourierLp (T := 1) ∞ (-1))).ker,
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            f.diskFunction z =
              u₀.diskFunction (diskAutomorphism u a z) * h.diskFunction z) ∧
    ((toeplitz θ (hardyBasis 0)).diskFunction 0 = 0 →
      ∃ η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier η ∧
        compDiskAutomorphismLinf u a θ = diskAutomorphismMultiplier u a * η ∧
        ∀ f : HardySpace,
          f ∈ (LinearMap.range Φ.toLinearMap).map
              (diskAutomorphismCompositionEquiv u a).toLinearMap ↔
            ∃ h ∈ modelSpace (fourierLp (T := 1) ∞ 1 * η),
              ∀ z ∈ Metric.ball (0 : ℂ) 1,
                f.diskFunction z =
                  u₀.diskFunction (diskAutomorphism u a z) * h.diskFunction z) ∧
    (∀ f : HardySpace,
      f ∈ (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u a).toLinearMap ↔
        ∃ g ∈ modelSpace (compDiskAutomorphismLinf u a θ),
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            f.diskFunction z =
              (1 - starRingEnd ℂ a.1 * z) * u₀.diskFunction (diskAutomorphism u a z) *
                g.diskFunction z) := by
  let C := diskAutomorphismCompositionEquiv u a
  have h1 : ∀ f : HardySpace,
      f ∈ (LinearMap.range Φ.toLinearMap).map C.toLinearMap ↔
        ∃ h ∈ (modelSpace θ).map C.toLinearMap,
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            f.diskFunction z = u₀.diskFunction (diskAutomorphism u a z) * h.diskFunction z := by
    intro f
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨C (k : HardySpace), ⟨(k : HardySpace), k.2, rfl⟩, fun z hz ↦ ?_⟩
      change (C (Φ k)).diskFunction z = _
      rw [diskFunction_diskAutomorphismCompositionEquiv u a (Φ k) hz,
        hΦ k _ (mapsTo_ball_diskAutomorphism u a hz),
        diskFunction_diskAutomorphismCompositionEquiv u a (k : HardySpace) hz]
    · rintro ⟨_, ⟨k₀, hk₀, rfl⟩, hf⟩
      refine ⟨Φ ⟨k₀, hk₀⟩, ⟨⟨k₀, hk₀⟩, rfl⟩, ext_diskFunction fun z hz ↦ ?_⟩
      change (C (Φ ⟨k₀, hk₀⟩)).diskFunction z = f.diskFunction z
      rw [diskFunction_diskAutomorphismCompositionEquiv u a _ hz,
        hΦ ⟨k₀, hk₀⟩ _ (mapsTo_ball_diskAutomorphism u a hz), hf z hz]
      exact congrArg (u₀.diskFunction (diskAutomorphism u a z) * ·)
        (diskFunction_diskAutomorphismCompositionEquiv u a k₀ hz).symm
  refine ⟨fun f ↦ ?_, fun h0 ↦ ?_, fun f ↦ ?_⟩
  · rw [h1 f, map_diskAutomorphismCompositionEquiv_modelSpace u a θ]
  · obtain ⟨η, hη, hmul, hmap_eq⟩ :=
      exists_mul_eq_and_map_modelSpace_of_diskFunction_zero_eq_zero u a hθ h0
    refine ⟨η, hη, hmul, fun f ↦ ?_⟩
    rw [h1 f, hmap_eq]
  · rw [h1 f, map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ]
    have hm_disk (g : HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) g).diskFunction z =
          (1 - starRingEnd ℂ a.1 * z) * g.diskFunction z := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [map_sub, map_smul, ← hardyShift_def,
        show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
        toeplitz_algebraMap, one_smul, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        HardySpace.diskFunction_sub _ _ hz1, HardySpace.diskFunction_smul,
        diskFunction_hardyShift _ hz1]
      ring
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hf⟩
      refine ⟨g, hg, fun z hz ↦ ?_⟩
      rw [hf z hz]
      change _ * (toeplitz _ g).diskFunction z = _
      rw [hm_disk g hz]
      ring
    · rintro ⟨g, hg, hf⟩
      refine ⟨toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) g, ⟨g, hg, rfl⟩,
        fun z hz ↦ ?_⟩
      rw [hf z hz, hm_disk g hz]
      ring

/-! ### Two-automorphism semigroup classification -/

/-- Near invariance under all words $\{T_{\psi_1^m \psi_2^n}^{-1} : m, n \in \mathbb{N}\}$ is
equivalent to simultaneous near invariance under $T_{\psi_1}^{-1}$ and $T_{\psi_2}^{-1}$. -/
theorem isNearlyInvariant_semigroup_two_iff
    (u₁ u₂ : Circle) (a₁ a₂ : Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace) :
    (∀ m n : ℕ, IsNearlyInvariant
        (((toeplitz (diskAutomorphismMultiplier u₁ a₁)) ^ m).comp
          ((toeplitz (diskAutomorphismMultiplier u₂ a₂)) ^ n)) M) ↔
      IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u₁ a₁)) M ∧
      IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u₂ a₂)) M := by
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · have h10 := hall 1 0
      simpa using h10
    · have h01 := hall 0 1
      simpa using h01
  · rintro ⟨h1, h2⟩ m n
    exact isNearlyInvariant_comp (isNearlyInvariant_pow h1 m) (isNearlyInvariant_pow h2 n)

/-- Complete two-branch classification of closed subspaces $M \subseteq H^2(\mathbb{D})$ that are
nearly $\{T_{\psi_1^m \psi_2^n}^{-1} : m, n \in \mathbb{N}\}$-invariant for two disc
automorphisms $\psi_1 = \psi_{u_1, a_1}$ and $\psi_2 = \psi_{u_2, a_2}$: the multiplier $u_0$
(respectively $\varphi$) must not vanish at either $0$ or $\psi_1(a_2)$. -/
theorem isClosed_and_isNearlyInvariant_semigroup_two_iff
    (u₁ u₂ : Circle) (a₁ a₂ : Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace) :
    IsClosed (M : Set HardySpace) ∧
        (∀ m n : ℕ, IsNearlyInvariant
          (((toeplitz (diskAutomorphismMultiplier u₁ a₁)) ^ m).comp
            ((toeplitz (diskAutomorphismMultiplier u₂ a₂)) ^ n)) M) ↔
      (∃ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
          (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace),
        IsInnerMultiplier θ ∧
        u₀.diskFunction 0 ≠ 0 ∧
        u₀.diskFunction (diskAutomorphism u₁ a₁ a₂.1) ≠ 0 ∧
        (∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) ∧
        M = (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap) ∨
      (∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier φ ∧
        (toeplitz φ (hardyBasis 0)).diskFunction 0 ≠ 0 ∧
        (toeplitz φ (hardyBasis 0)).diskFunction (diskAutomorphism u₁ a₁ a₂.1) ≠ 0 ∧
        M = (toeplitz (compDiskAutomorphismLinf u₁ a₁ φ)).range) := by
  rw [isNearlyInvariant_semigroup_two_iff]
  constructor
  · rintro ⟨hM_closed, hM1, hM2⟩
    rcases (isClosed_and_isNearlyInvariant_single_iff u₁ a₁ M).mp ⟨hM_closed, hM1⟩ with
      ⟨θ, u₀, Φ, hθ, hu₀_0, hΦ_disk, rfl⟩ | ⟨φ, hφ, hφ0, rfl⟩
    · by_cases hM_bot :
          ((LinearMap.range Φ.toLinearMap).map
            (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap) = ⊥
      · left
        let Φ0 : modelSpace (1 : LinfT) →ₗᵢ[ℂ] HardySpace :=
          (modelSpace (1 : LinfT)).subtypeₗᵢ
        refine ⟨1, hardyBasis 0, Φ0, isInnerMultiplier_one, ?_, ?_, ?_, ?_⟩
        · rw [HardySpace.diskFunction_hardyBasis, pow_zero]; exact one_ne_zero
        · rw [HardySpace.diskFunction_hardyBasis, pow_zero]; exact one_ne_zero
        · intro k z hz; rw [HardySpace.diskFunction_hardyBasis, pow_zero, one_mul]; rfl
        · rw [hM_bot]
          have hran0 : LinearMap.range Φ0.toLinearMap = ⊥ := by
            rw [eq_bot_iff]
            rintro _ ⟨k, rfl⟩
            exact Submodule.mem_bot ℂ |>.mpr (Submodule.mem_bot ℂ |>.mp (modelSpace_one ▸ k.2))
          rw [hran0, Submodule.map_bot]
      · left
        have hu₀_w : u₀.diskFunction (diskAutomorphism u₁ a₁ a₂.1) ≠ 0 :=
          fun hw0 ↦ not_isNearlyInvariant_second_of_hitt_zero
            (isNearlyInvariant_toeplitz_modelSpace
              (isInnerMultiplier_diskAutomorphismMultiplier 1 _) θ)
            hu₀_0 hw0 Φ hΦ_disk hM_bot hM2
        exact ⟨θ, u₀, Φ, hθ, hu₀_0, hu₀_w, hΦ_disk, rfl⟩
    · right
      let Φφ : (⊤ : Submodule ℂ HardySpace) →ₗᵢ[ℂ] HardySpace :=
        { toLinearMap := (toeplitz φ).toLinearMap.domRestrict ⊤
          norm_map' := fun k ↦ norm_toeplitz_apply_eq_of_isInnerMultiplier hφ k.1 }
      have hΦφ_disk : ∀ (k : (⊤ : Submodule ℂ HardySpace)) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φφ k).diskFunction z =
            (toeplitz φ (hardyBasis 0)).diskFunction z * (k : HardySpace).diskFunction z :=
        fun k z hz ↦ diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra k.1
          (mem_ball_zero_iff.mp hz)
      have hran_eq : (LinearMap.range Φφ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap =
          (toeplitz (compDiskAutomorphismLinf u₁ a₁ φ)).range := by
        rw [← range_toeplitz_map_diskAutomorphismCompositionEquiv u₁ a₁ hφ]
        congr 1
        ext x
        simp [Φφ]
      have hM_ne : ((LinearMap.range Φφ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap) ≠ ⊥ := by
        rw [hran_eq]
        intro hbot
        have he0 : toeplitz (compDiskAutomorphismLinf u₁ a₁ φ) (hardyBasis 0) ∈
            (⊥ : Submodule ℂ HardySpace) := hbot ▸ ⟨hardyBasis 0, rfl⟩
        have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier
          (isInnerMultiplier_compDiskAutomorphismLinf u₁ a₁ hφ) (hardyBasis 0)
        rw [Submodule.mem_bot ℂ |>.mp he0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
        exact zero_ne_one hnorm
      have hφ_w : (toeplitz φ (hardyBasis 0)).diskFunction (diskAutomorphism u₁ a₁ a₂.1) ≠ 0 :=
        fun hw0 ↦ not_isNearlyInvariant_second_of_hitt_zero
          (by rw [isNearlyInvariant_iff]; intro _ _; exact Submodule.mem_top)
          hφ0 hw0 Φφ hΦφ_disk hM_ne (hran_eq.symm ▸ hM2)
      exact ⟨φ, hφ, hφ0, hφ_w, rfl⟩
  · rintro (⟨θ, u₀, Φ, hθ, hu₀_0, hu₀_w, hΦ_disk, rfl⟩ | ⟨φ, hφ, hφ0, hφ_w, rfl⟩)
    · have h1 := (isClosed_and_isNearlyInvariant_single_iff u₁ a₁ _).mpr
        (Or.inl ⟨θ, u₀, Φ, hθ, hu₀_0, hΦ_disk, rfl⟩)
      exact ⟨h1.1, h1.2, isNearlyInvariant_second_of_hitt
        (fun w ↦ isNearlyInvariant_toeplitz_modelSpace
          (isInnerMultiplier_diskAutomorphismMultiplier 1 w) θ) hu₀_w Φ hΦ_disk⟩
    · have h1 := (isClosed_and_isNearlyInvariant_single_iff u₁ a₁ _).mpr
        (Or.inr ⟨φ, hφ, hφ0, rfl⟩)
      let Φφ : (⊤ : Submodule ℂ HardySpace) →ₗᵢ[ℂ] HardySpace :=
        { toLinearMap := (toeplitz φ).toLinearMap.domRestrict ⊤
          norm_map' := fun k ↦ norm_toeplitz_apply_eq_of_isInnerMultiplier hφ k.1 }
      have hΦφ_disk : ∀ (k : (⊤ : Submodule ℂ HardySpace)) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φφ k).diskFunction z =
            (toeplitz φ (hardyBasis 0)).diskFunction z * (k : HardySpace).diskFunction z :=
        fun k z hz ↦ diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra k.1
          (mem_ball_zero_iff.mp hz)
      have hran_eq : (LinearMap.range Φφ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap =
          (toeplitz (compDiskAutomorphismLinf u₁ a₁ φ)).range := by
        rw [← range_toeplitz_map_diskAutomorphismCompositionEquiv u₁ a₁ hφ]
        congr 1; ext x; simp [Φφ]
      refine ⟨h1.1, h1.2, ?_⟩
      rw [← hran_eq]
      exact isNearlyInvariant_second_of_hitt
        (fun _ ↦ by rw [isNearlyInvariant_iff]; intro _ _; exact Submodule.mem_top)
        hφ_w Φφ hΦφ_disk

/-- Sharp single-branch characterization for two-generator automorphism semigroups when $M$ is not
a nonzero $T_{\psi_1}$-invariant subspace. -/
theorem isClosed_and_isNearlyInvariant_semigroup_two_modelSpace_branch_iff
    (u₁ u₂ : Circle) (a₁ a₂ : Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace)
    (hnot_inv : M = ⊥ ∨ ¬ ∀ f ∈ M, toeplitz (diskAutomorphismMultiplier u₁ a₁) f ∈ M) :
    IsClosed (M : Set HardySpace) ∧
        (∀ m n : ℕ, IsNearlyInvariant
          (((toeplitz (diskAutomorphismMultiplier u₁ a₁)) ^ m).comp
            ((toeplitz (diskAutomorphismMultiplier u₂ a₂)) ^ n)) M) ↔
      ∃ (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u₀ : HardySpace)
        (Φ : modelSpace θ →ₗᵢ[ℂ] HardySpace),
        IsInnerMultiplier θ ∧
        u₀.diskFunction 0 ≠ 0 ∧
        u₀.diskFunction (diskAutomorphism u₁ a₁ a₂.1) ≠ 0 ∧
        (∀ (k : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
          (Φ k).diskFunction z = u₀.diskFunction z * (k : HardySpace).diskFunction z) ∧
        M = (LinearMap.range Φ.toLinearMap).map
          (diskAutomorphismCompositionEquiv u₁ a₁).toLinearMap := by
  rw [isClosed_and_isNearlyInvariant_semigroup_two_iff]
  refine ⟨fun h ↦ h.resolve_right ?_, fun h ↦ Or.inl h⟩
  rintro ⟨φ, hφ, _, _, rfl⟩
  have hϑ := isInnerMultiplier_compDiskAutomorphismLinf u₁ a₁ hφ
  rcases hnot_inv with hbot | hnot
  · have he0 : toeplitz (compDiskAutomorphismLinf u₁ a₁ φ) (hardyBasis 0) ∈
        (⊥ : Submodule ℂ HardySpace) := hbot ▸ ⟨hardyBasis 0, rfl⟩
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ (hardyBasis 0)
    rw [Submodule.mem_bot ℂ |>.mp he0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  · apply hnot
    rintro _ ⟨g, rfl⟩
    refine ⟨toeplitz (diskAutomorphismMultiplier u₁ a₁) g, ?_⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      toeplitz_comp_of_analytic _ _
        ((mem_hardyMultiplierAlgebra_iff _).mp
          (isInnerMultiplier_diskAutomorphismMultiplier u₁ a₁).mem_hardyMultiplierAlgebra),
      toeplitz_comp_of_analytic _ _
        ((mem_hardyMultiplierAlgebra_iff _).mp hϑ.mem_hardyMultiplierAlgebra),
      mul_comm]

/-- Non-redundancy witness for distinct centers $a_1 \neq a_2$: when $a_1 \neq a_2$, the
one-dimensional subspace $\mathbb{C} \cdot \psi_2$ is closed and nearly
$T_{\psi_1}^{-1}$-invariant (and not $T_{\psi_1}$-invariant), yet fails to be nearly
$T_{\psi_2}^{-1}$-invariant. -/
theorem exists_nearlyInvariant_first_not_second_of_ne
    (u₁ u₂ : Circle) {a₁ a₂ : Metric.ball (0 : ℂ) 1} (ha : a₁ ≠ a₂) :
    ∃ M : Submodule ℂ HardySpace,
      IsClosed (M : Set HardySpace) ∧
      M ≠ ⊥ ∧
      (¬ ∀ f ∈ M, toeplitz (diskAutomorphismMultiplier u₁ a₁) f ∈ M) ∧
      IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u₁ a₁)) M ∧
      ¬ IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u₂ a₂)) M := by
  let ψ₂ : HardySpace := toeplitz (diskAutomorphismMultiplier u₂ a₂) (hardyBasis 0)
  let M : Submodule ℂ HardySpace := Submodule.span ℂ {ψ₂}
  have hψ₂_ne : ψ₂ ≠ 0 := by
    intro h0
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier
      (isInnerMultiplier_diskAutomorphismMultiplier u₂ a₂) (hardyBasis 0)
    dsimp only [ψ₂] at h0
    rw [h0, norm_zero, hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  have hψ₂_a₁ : ψ₂.diskFunction a₁.1 ≠ 0 := by
    dsimp only [ψ₂]
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ a₁.2, diskAutomorphism_def]
    refine mul_ne_zero (by rw [← norm_ne_zero_iff, Circle.norm_coe]; exact one_ne_zero)
      (div_ne_zero (sub_ne_zero.mpr fun h ↦ ha (Subtype.ext h.symm))
        (one_sub_conj_a_mul_ne_zero a₂ (mem_ball_zero_iff.mp a₁.2).le))
  refine ⟨M, Submodule.isClosed_of_finiteDimensional M, ?_, ?_, ?_, ?_⟩
  · intro hbot
    exact hψ₂_ne (Submodule.mem_bot ℂ |>.mp (hbot ▸ Submodule.mem_span_singleton_self ψ₂))
  · intro hinv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hinv ψ₂ (Submodule.mem_span_singleton_self ψ₂))
    have hc_a₁ := congrArg (fun f : HardySpace ↦ f.diskFunction a₁.1) hc
    rw [HardySpace.diskFunction_smul,
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u₁ a₁).mem_hardyMultiplierAlgebra _
        (mem_ball_zero_iff.mp a₁.2),
      diskFunction_toeplitz_diskAutomorphismMultiplier u₁ a₁ a₁.2,
      diskAutomorphism_apply_center, zero_mul] at hc_a₁
    have hc0 : c = 0 := (mul_eq_zero.mp hc_a₁).resolve_right hψ₂_a₁
    rw [hc0, zero_smul] at hc
    have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier
      (isInnerMultiplier_diskAutomorphismMultiplier u₁ a₁) ψ₂
    rw [← hc, norm_zero] at hnorm
    exact hψ₂_ne (norm_eq_zero.mp hnorm.symm)
  · rw [isNearlyInvariant_toeplitz_diskAutomorphismMultiplier_iff_adjoint]
    rintro f hf hfa₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [HardySpace.diskFunction_smul] at hfa₁
    have hc0 : c = 0 := (mul_eq_zero.mp hfa₁).resolve_right hψ₂_a₁
    rw [hc0, zero_smul, map_zero]
    exact M.zero_mem
  · intro hinv
    have he0_mem : hardyBasis 0 ∈ M :=
      (isNearlyInvariant_iff.mp hinv) (hardyBasis 0) (Submodule.mem_span_singleton_self ψ₂)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he0_mem
    have ha₂ := congrArg (fun f : HardySpace ↦ f.diskFunction a₂.1) hc
    dsimp only [ψ₂] at ha₂
    rw [HardySpace.diskFunction_smul,
      diskFunction_toeplitz_diskAutomorphismMultiplier u₂ a₂ a₂.2,
      diskAutomorphism_apply_center, mul_zero,
      HardySpace.diskFunction_hardyBasis, pow_zero] at ha₂
    exact zero_ne_one ha₂

end Papers.arxiv_2309_08306
