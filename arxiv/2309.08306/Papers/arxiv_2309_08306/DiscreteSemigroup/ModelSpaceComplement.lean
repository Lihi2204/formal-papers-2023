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

public import Papers.arxiv_2309_08306.DiscreteSemigroup.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic

/-!
# Complementary Subspace $K_{z(\theta \circ \psi)} \ominus C_\psi(K_\theta)$ (Eq. 2.2 & Prop. 2.6)

This module formalizes Equation (2.2) and Proposition 2.6 of Y. Liang and J. R. Partington,
*Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 194–211), under standard Lean axioms.

## Main declarations

- **Complementary line and strict inclusion**:
  - `Papers.arxiv_2309_08306.isInnerMultiplier_fourierLp_one`,
    `Papers.arxiv_2309_08306.complementaryQuotient`,
    `Papers.arxiv_2309_08306.complementaryQuotient_def`,
    `Papers.arxiv_2309_08306.hardyShift_sub_smul_complementaryQuotient`,
    `Papers.arxiv_2309_08306.diskFunction_complementaryQuotient`,
    `Papers.arxiv_2309_08306.complementaryQuotient_ne_zero`:
    the nonzero quotient $q(z) = (z(\theta \circ \psi)(z) - a\,\theta(0)) / (z - a)$ spanning
    $K_{z(\theta \circ \psi)} \ominus C_\psi(K_\theta)$.
  - `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace_eq_and_lt`:
    strict submodule inclusion $C_\psi(K_\theta) = (1 - \bar{a} z) K_{\theta \circ \psi} <
    K_{z(\theta \circ \psi)}$.
  - `Papers.arxiv_2309_08306.complementaryMultiplier`,
    `Papers.arxiv_2309_08306.complementaryMultiplier_def`,
    `Papers.arxiv_2309_08306.complementaryMultiplier_mul_diskAutomorphismMultiplier`,
    `Papers.arxiv_2309_08306.complementaryMultiplier_mem_hardyMultiplierAlgebra`,
    `Papers.arxiv_2309_08306.compDiskAutomorphismLinf_fourierLp_one`,
    `Papers.arxiv_2309_08306.modelSpace_diskAutomorphismMultiplier_eq_span_reproducingKernel`,
    `Papers.arxiv_2309_08306.inf_orthogonal_map_modelSpace_eq_span_and_map_modelSpace`:
    orthogonal decomposition
    $C_\psi(K_\theta) \sqcup \mathbb{C} \cdot q = K_{z(\theta \circ \psi)}$
    and identification with $((z(\theta \circ \psi) - a\,\theta(0)) / \psi) K_\psi$.

## Source correspondence

- `main.tex`, Subsection 2.1 (lines 194–211):
  - `\label{CbK}` (Eq. 2.2, line 194):
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace_eq_and_lt`.
  - `\label{prop sub}` (Proposition 2.6, line 207):
    `Papers.arxiv_2309_08306.complementaryQuotient`,
    `Papers.arxiv_2309_08306.complementaryMultiplier`,
    `Papers.arxiv_2309_08306.inf_orthogonal_map_modelSpace_eq_span_and_map_modelSpace`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open Hardy OperatorTheory TauCeti

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, smul_eq_mul, mul_one]

private lemma one_sub_conj_a_mul_ne_zero (a : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a.1 * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz (mem_ball_zero_iff.mp a.2)

private lemma one_sub_norm_a_sq_pos (a : Metric.ball (0 : ℂ) 1) :
    0 < 1 - ‖a.1‖ ^ 2 := by
  have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
  nlinarith [norm_nonneg a.1]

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

private lemma one_sub_conj_smul_fourierLp_mem (a : Metric.ball (0 : ℂ) 1) :
    (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1 : LinfT) ∈ hardyMultiplierAlgebra :=
  hardyMultiplierAlgebra.sub_mem hardyMultiplierAlgebra.one_mem
    (hardyMultiplierAlgebra.smul_mem
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) _)

private lemma toeplitz_one_sub_conj_smul_eq (a : Metric.ball (0 : ℂ) 1) :
    toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) =
      ContinuousLinearMap.id ℂ HardySpace - starRingEnd ℂ a.1 • hardyShift := by
  rw [map_sub, map_smul, hardyShift_def,
    show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap, one_smul]

private lemma weightMultiplier_mul_one_sub (a : Metric.ball (0 : ℂ) 1) :
    weightMultiplier a * (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) =
      algebraMap ℂ LinfT (Real.sqrt (1 - ‖a.1‖ ^ 2)) := by
  refine eq_of_eqOn_diskFunction_toeplitz
    (hardyMultiplierAlgebra.mul_mem (weightMultiplier_mem_hardyMultiplierAlgebra a)
      (one_sub_conj_smul_fourierLp_mem a))
    (Subalgebra.algebraMap_mem hardyMultiplierAlgebra _) fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - starRingEnd ℂ a.1 * z ≠ 0 := one_sub_conj_a_mul_ne_zero a hz1.le
  rw [← toeplitz_comp_of_analytic (weightMultiplier a) _
      ((mem_hardyMultiplierAlgebra_iff _).mp (one_sub_conj_smul_fourierLp_mem a)),
    ContinuousLinearMap.comp_apply,
    diskFunction_toeplitz_apply (weightMultiplier_mem_hardyMultiplierAlgebra a) _ hz1,
    diskFunction_toeplitz_weightMultiplier a hz, toeplitz_one_sub_conj_smul_eq,
    sub_apply, ContinuousLinearMap.id_apply, smul_apply, HardySpace.diskFunction_sub _ _ hz1,
    HardySpace.diskFunction_smul, diskFunction_hardyShift _ hz1,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, toeplitz_algebraMap, smul_apply,
    ContinuousLinearMap.id_apply, HardySpace.diskFunction_smul,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, div_mul_cancel₀ _ hden]

private lemma one_sub_comp_toeplitz_weightMultiplier
    (a : Metric.ball (0 : ℂ) 1) (g : HardySpace) :
    (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ •
        toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)
          (toeplitz (weightMultiplier a) g) = g := by
  have hsqrt : (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic _ _
      ((mem_hardyMultiplierAlgebra_iff _).mp (weightMultiplier_mem_hardyMultiplierAlgebra a)),
    mul_comm, weightMultiplier_mul_one_sub, toeplitz_algebraMap, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]

private lemma toeplitz_weightMultiplier_comp_one_sub
    (a : Metric.ball (0 : ℂ) 1) (g : HardySpace) :
    (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ •
        toeplitz (weightMultiplier a)
          (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) g) = g := by
  have hsqrt : (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic _ _
      ((mem_hardyMultiplierAlgebra_iff _).mp (one_sub_conj_smul_fourierLp_mem a)),
    weightMultiplier_mul_one_sub, toeplitz_algebraMap, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]

/-- The coordinate multiplier $e_1 = \mathrm{fourierLp}\,\infty\,1$ is an inner multiplier on
`TauCeti.HardySpace`. -/
theorem isInnerMultiplier_fourierLp_one :
    IsInnerMultiplier (fourierLp (T := 1) ∞ 1) := by
  simpa using isInnerMultiplier_fourierLp_natCast 1

private lemma reproducingKernel_eq_smul_toeplitz_weightMultiplier (a : Metric.ball (0 : ℂ) 1) :
    HardySpace.reproducingKernel a =
      (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ • toeplitz (weightMultiplier a) (hardyBasis 0) :=
  ext_diskFunction fun z hz ↦ by
    have hsqrt : (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'
    rw [HardySpace.diskFunction_smul,
      diskFunction_toeplitz_apply (weightMultiplier_mem_hardyMultiplierAlgebra a) _
        (mem_ball_zero_iff.mp hz),
      diskFunction_toeplitz_weightMultiplier a hz, HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, HardySpace.diskFunction_reproducingKernel a (mem_ball_zero_iff.mp hz),
      div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]

/-! ### Complementary line $K_{z(\theta \circ \psi)} \ominus C_\psi(K_\theta)$ and strict
inclusion -/

/-- The canonical nonzero complementary quotient
$q(z) = \frac{z(\theta \circ \psi)(z) - a\,\theta(0)}{z - a} \in K_{z(\theta \circ \psi)}$
spanning $K_{z(\theta \circ \psi)} \ominus C_\psi(K_\theta)$. -/
def complementaryQuotient (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) : HardySpace :=
  (modelSpaceConjugation
      (isInnerMultiplier_fourierLp_one.mul (isInnerMultiplier_compDiskAutomorphismLinf u a hθ))
    ⟨modelSpaceKernel (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) a,
      modelSpaceKernel_mem_modelSpace
        (isInnerMultiplier_fourierLp_one.mul
          (isInnerMultiplier_compDiskAutomorphismLinf u a hθ)) a⟩ :
    HardySpace)

/-- Explicit definition of `Papers.arxiv_2309_08306.complementaryQuotient` via the model-space
conjugation applied to the reproducing kernel at $a$. -/
theorem complementaryQuotient_def (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    complementaryQuotient u a hθ =
      (modelSpaceConjugation
          (isInnerMultiplier_fourierLp_one.mul
            (isInnerMultiplier_compDiskAutomorphismLinf u a hθ))
        ⟨modelSpaceKernel (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) a,
          modelSpaceKernel_mem_modelSpace
            (isInnerMultiplier_fourierLp_one.mul
              (isInnerMultiplier_compDiskAutomorphismLinf u a hθ)) a⟩ :
        HardySpace) :=
  (rfl)

/-- Shift identity $(S - a I)\,q = T_{z(\theta \circ \psi)} e_0 - a\,\theta(0)\,e_0$
characterizing `Papers.arxiv_2309_08306.complementaryQuotient`. -/
theorem hardyShift_sub_smul_complementaryQuotient (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    hardyShift (complementaryQuotient u a hθ) - a.1 • complementaryQuotient u a hθ =
      toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) (hardyBasis 0) -
        (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) • hardyBasis 0 := by
  have h := hardyShift_sub_smul_modelSpaceConjugation_reproducingKernel
    (isInnerMultiplier_fourierLp_one.mul (isInnerMultiplier_compDiskAutomorphismLinf u a hθ)) a
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  rw [complementaryQuotient_def, h]
  congr 2
  have hcomp_alg := compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra u a
    hθ.mem_hardyMultiplierAlgebra
  rw [← toeplitz_comp_of_analytic (fourierLp (T := 1) ∞ 1) (compDiskAutomorphismLinf u a θ)
      ((mem_hardyMultiplierAlgebra_iff _).mp hcomp_alg),
    ContinuousLinearMap.comp_apply, ← hardyShift_def,
    diskFunction_hardyShift _ (mem_ball_zero_iff.mp a.2),
    diskFunction_toeplitz_compDiskAutomorphismLinf u a hθ.mem_hardyMultiplierAlgebra a.2,
    diskAutomorphism_apply_center]

/-- Analytic disk-function formula for `Papers.arxiv_2309_08306.complementaryQuotient` away from
$a$: $F_q(z) = \frac{z\,F_{\theta}(\psi(z)) - a\,F_{\theta}(0)}{z - a}$. -/
theorem diskFunction_complementaryQuotient (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hza : z ≠ a.1) :
    (complementaryQuotient u a hθ).diskFunction z =
      (z * (toeplitz θ (hardyBasis 0)).diskFunction (diskAutomorphism u a z) -
          a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) / (z - a.1) := by
  have h := diskFunction_eq_div_sub_of_hardyShift_sub_smul_eq hz hza
    (hardyShift_sub_smul_complementaryQuotient u a hθ)
  have hcomp_alg := compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra u a
    hθ.mem_hardyMultiplierAlgebra
  rw [h, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), HardySpace.diskFunction_smul,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
    ← toeplitz_comp_of_analytic (fourierLp (T := 1) ∞ 1) (compDiskAutomorphismLinf u a θ)
      ((mem_hardyMultiplierAlgebra_iff _).mp hcomp_alg),
    ContinuousLinearMap.comp_apply, ← hardyShift_def,
    diskFunction_hardyShift _ (mem_ball_zero_iff.mp hz),
    diskFunction_toeplitz_compDiskAutomorphismLinf u a hθ.mem_hardyMultiplierAlgebra hz]

/-- `Papers.arxiv_2309_08306.complementaryQuotient u a hθ` is nonzero for every disc
automorphism and every inner multiplier $\theta$. -/
theorem complementaryQuotient_ne_zero (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    complementaryQuotient u a hθ ≠ 0 := by
  intro hq0
  have hshift := hardyShift_sub_smul_complementaryQuotient u a hθ
  rw [hq0, map_zero, smul_zero, sub_zero] at hshift
  have heq := sub_eq_zero.mp hshift.symm
  have hnorm_lhs : ‖toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)
      (hardyBasis 0)‖ = 1 := by
    rw [norm_toeplitz_apply_eq_of_isInnerMultiplier
      (isInnerMultiplier_fourierLp_one.mul
        (isInnerMultiplier_compDiskAutomorphismLinf u a hθ))]
    exact hardyBasis.orthonormal.1 0
  have hnorm_rhs : ‖(a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) •
      (hardyBasis 0 : HardySpace)‖ < 1 := by
    rw [norm_smul, hardyBasis.orthonormal.1 0, mul_one, norm_mul]
    have hθ0 : ‖(toeplitz θ (hardyBasis 0)).diskFunction 0‖ ≤ 1 := by
      have hle := norm_diskFunction_toeplitz_hardyBasis_zero_le hθ.mem_hardyMultiplierAlgebra
        (mem_ball_self zero_lt_one)
      rwa [hθ.norm_eq_one] at hle
    calc ‖a.1‖ * ‖(toeplitz θ (hardyBasis 0)).diskFunction 0‖
        ≤ ‖a.1‖ * 1 := mul_le_mul_of_nonneg_left hθ0 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact mem_ball_zero_iff.mp a.2
  rw [heq] at hnorm_lhs
  exact (hnorm_lhs ▸ hnorm_rhs).false

private lemma toeplitz_hardyShift_comm {m : LinfT} (hm : m ∈ hardyMultiplierAlgebra)
    (g : HardySpace) :
    toeplitz m (hardyShift g) = hardyShift (toeplitz m g) :=
  ext_diskFunction fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [diskFunction_toeplitz_apply hm (hardyShift g) hz1,
      diskFunction_hardyShift g hz1,
      diskFunction_hardyShift (toeplitz m g) hz1,
      diskFunction_toeplitz_apply hm g hz1]
    ring

private lemma one_sub_mem_modelSpace_mul (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : LinfT} (hθ : IsInnerMultiplier θ) {g : HardySpace}
    (hg : g ∈ modelSpace (compDiskAutomorphismLinf u a θ)) :
    toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) g ∈
      modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) := by
  have hϑ := isInnerMultiplier_compDiskAutomorphismLinf u a hθ
  rw [mem_modelSpace_iff] at hg ⊢
  intro h
  have hmul : toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) h =
      hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) h) := by
    rw [← toeplitz_comp_of_analytic _ _ ((mem_hardyMultiplierAlgebra_iff _).mp
        hϑ.mem_hardyMultiplierAlgebra),
      ContinuousLinearMap.comp_apply, hardyShift_def]
  rw [toeplitz_one_sub_conj_smul_eq, sub_apply, ContinuousLinearMap.id_apply, smul_apply, hmul,
    inner_sub_right, inner_smul_right]
  have h1 : ⟪hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) h), g⟫_ℂ = 0 := by
    rw [← toeplitz_hardyShift_comm hϑ.mem_hardyMultiplierAlgebra h]
    exact hg (hardyShift h)
  have h2 : ⟪hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) h), hardyShift g⟫_ℂ = 0 := by
    let S_iso : HardySpace →ₗᵢ[ℂ] HardySpace :=
      { toLinearMap := hardyShift.toLinearMap, norm_map' := norm_hardyShift_apply }
    have hS : ⟪hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) h), hardyShift g⟫_ℂ =
        ⟪toeplitz (compDiskAutomorphismLinf u a θ) h, g⟫_ℂ := S_iso.inner_map_map _ _
    rw [hS]
    exact hg h
  rw [h1, h2, mul_zero, sub_zero]

private lemma modelSpaceConjugation_one_sub_eq (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (g : modelSpace (compDiskAutomorphismLinf u a θ)) :
    ((modelSpaceConjugation
        (isInnerMultiplier_fourierLp_one.mul
          (isInnerMultiplier_compDiskAutomorphismLinf u a hθ))
        ⟨toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) (g : HardySpace),
          one_sub_mem_modelSpace_mul u a hθ g.2⟩ :
        modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)) : HardySpace) =
      hardyShift ((modelSpaceConjugation (isInnerMultiplier_compDiskAutomorphismLinf u a hθ) g :
          modelSpace (compDiskAutomorphismLinf u a θ)) : HardySpace) -
        a.1 • ((modelSpaceConjugation (isInnerMultiplier_compDiskAutomorphismLinf u a hθ) g :
          modelSpace (compDiskAutomorphismLinf u a θ)) : HardySpace) := by
  set hϑ := isInnerMultiplier_compDiskAutomorphismLinf u a hθ
  set hΘ := isInnerMultiplier_fourierLp_one.mul hϑ
  set cg := modelSpaceConjugation hϑ g
  set fg : modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) :=
    ⟨toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) (g : HardySpace),
      one_sub_mem_modelSpace_mul u a hθ g.2⟩
  apply Subtype.ext
  apply Lp.ext
  have hfg_l2 : ((fg : HardySpace) : L2T) =
      ((g : HardySpace) : L2T) - starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 •
        ((g : HardySpace) : L2T)) := by
    change (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) (g : HardySpace) : L2T) = _
    rw [toeplitz_one_sub_conj_smul_eq, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply]
  rw [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply]
  filter_upwards [coeFn_modelSpaceConjugation_apply hΘ fg,
    coeFn_modelSpaceConjugation_apply hϑ g,
    Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) (compDiskAutomorphismLinf u a θ),
    coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_sub ((g : HardySpace) : L2T)
      (starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • ((g : HardySpace) : L2T))),
    Lp.coeFn_smul (starRingEnd ℂ a.1) (fourierLp (T := 1) ∞ 1 • ((g : HardySpace) : L2T)),
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) ((g : HardySpace) : L2T),
    Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 • ((cg : HardySpace) : L2T))
      (a.1 • ((cg : HardySpace) : L2T)),
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) ((cg : HardySpace) : L2T),
    Lp.coeFn_smul a.1 ((cg : HardySpace) : L2T)]
    with t hcΘ hcϑ hmul hf1 hg_sub hg_smul hg_f1 hr_sub hr_f1 hr_smul
  have hfg_t : ((fg : HardySpace) : L2T) t =
      ((g : HardySpace) : L2T) t - starRingEnd ℂ a.1 * (fourier (T := 1) 1 t *
        ((g : HardySpace) : L2T) t) := by
    have ht := congrFun (congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) hfg_l2) t
    rwa [hg_sub, Pi.sub_apply, hg_smul, Pi.smul_apply, smul_eq_mul, hg_f1, Pi.smul_apply',
      smul_eq_mul, hf1] at ht
  have hf_toC : (AddCircle.toCircle t : ℂ) = fourier (T := 1) 1 t := by
    rw [fourier_apply, one_zsmul]
  have hunit : fourier (T := 1) 1 t * starRingEnd ℂ (fourier (T := 1) 1 t) = 1 := by
    rw [fourier_apply, one_zsmul, Complex.mul_conj', Circle.norm_coe]; norm_num
  rw [hcΘ, hmul, Pi.mul_apply, hf1, hfg_t, hr_sub, Pi.sub_apply, hr_f1, Pi.smul_apply',
    smul_eq_mul, hf1, hr_smul, Pi.smul_apply, smul_eq_mul, hcϑ, hf_toC]
  simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  linear_combination
    compDiskAutomorphismLinf u a θ t * starRingEnd ℂ (((g : HardySpace) : L2T) t) *
      (-a.1 * starRingEnd ℂ (fourier (T := 1) 1 t)) * hunit

private lemma mem_map_compositionOp_modelSpace_iff_inner_complementaryQuotient
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) {θ : LinfT} (hθ : IsInnerMultiplier θ)
    {x : HardySpace}
    (hx : x ∈ modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)) :
    x ∈ (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap ↔
      ⟪complementaryQuotient u a hθ, x⟫_ℂ = 0 := by
  set hϑ := isInnerMultiplier_compDiskAutomorphismLinf u a hθ
  set hΘ := isInnerMultiplier_fourierLp_one.mul hϑ
  set k_a : modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) :=
    ⟨modelSpaceKernel (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) a,
      modelSpaceKernel_mem_modelSpace hΘ a⟩
  have hinner_eq (y : modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)) :
      ⟪complementaryQuotient u a hθ, (y : HardySpace)⟫_ℂ =
        starRingEnd ℂ ((modelSpaceConjugation hΘ y : HardySpace).diskFunction a.1) := by
    change ⟪modelSpaceConjugation hΘ k_a, y⟫_ℂ = _
    conv_lhs => rw [← modelSpaceConjugation_modelSpaceConjugation hΘ y]
    rw [inner_modelSpaceConjugation]
    exact congrArg (starRingEnd ℂ)
      (inner_modelSpaceKernel (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) a
        (modelSpaceConjugation hΘ y).2)
  rw [map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [hinner_eq ⟨_, hx⟩]
    have hconj := modelSpaceConjugation_one_sub_eq u a hθ ⟨g, hg⟩
    change starRingEnd ℂ ((modelSpaceConjugation hΘ
      ⟨toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) g, hx⟩ :
      HardySpace).diskFunction a.1) = 0
    rw [hconj, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp a.2),
      diskFunction_hardyShift _ (mem_ball_zero_iff.mp a.2), HardySpace.diskFunction_smul,
      sub_self, map_zero]
  · intro horth
    rw [hinner_eq ⟨x, hx⟩, map_eq_zero] at horth
    obtain ⟨h, hh_eq, -⟩ := exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero
      (modelSpaceConjugation hΘ ⟨x, hx⟩ : HardySpace) a.2 horth
    have hh_mem : h ∈ modelSpace (compDiskAutomorphismLinf u a θ) := by
      rw [mem_modelSpace_iff]
      intro η
      generalize hξ_def :
        (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ • toeplitz (weightMultiplier a) η = ξ
      have hξ : η = ξ - (starRingEnd ℂ a.1) • hardyShift ξ := by
        have h1 := one_sub_comp_toeplitz_weightMultiplier a η
        rw [toeplitz_one_sub_conj_smul_eq a,
          sub_apply, ContinuousLinearMap.id_apply, smul_apply,
          smul_sub, smul_comm _ (starRingEnd ℂ a.1), ← hardyShift.map_smul, hξ_def] at h1
        exact h1.symm
      have hΘξ : ⟪hardyShift h - a.1 • h,
          toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) ξ⟫_ℂ = 0 := by
        rw [hh_eq]
        exact inner_eq_zero_symm.mp
          ((mem_modelSpace_iff _ _).mp (modelSpaceConjugation hΘ ⟨x, hx⟩).2 ξ)
      have hmul : toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) ξ =
          hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) ξ) := by
        rw [← toeplitz_comp_of_analytic _ _
            ((mem_hardyMultiplierAlgebra_iff _).mp hϑ.mem_hardyMultiplierAlgebra),
          ContinuousLinearMap.comp_apply, hardyShift_def]
      have hcomm : toeplitz (compDiskAutomorphismLinf u a θ) (hardyShift ξ) =
          hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) ξ) :=
        toeplitz_hardyShift_comm hϑ.mem_hardyMultiplierAlgebra ξ
      let S_iso : HardySpace →ₗᵢ[ℂ] HardySpace :=
        { toLinearMap := hardyShift.toLinearMap, norm_map' := norm_hardyShift_apply }
      have hS_inn : ⟪hardyShift h, hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) ξ)⟫_ℂ =
          ⟪h, toeplitz (compDiskAutomorphismLinf u a θ) ξ⟫_ℂ :=
        S_iso.inner_map_map h (toeplitz (compDiskAutomorphismLinf u a θ) ξ)
      rw [hmul, inner_sub_left, inner_smul_left, hS_inn] at hΘξ
      refine inner_eq_zero_symm.mp ?_
      rw [hξ, map_sub, ContinuousLinearMap.map_smul, hcomm, inner_sub_right, inner_smul_right]
      exact hΘξ
    let g := modelSpaceConjugation hϑ ⟨h, hh_mem⟩
    refine ⟨(g : HardySpace), g.2, ?_⟩
    have hconj := modelSpaceConjugation_one_sub_eq u a hθ g
    rw [modelSpaceConjugation_modelSpaceConjugation] at hconj
    change (⟨toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) (g : HardySpace),
      one_sub_mem_modelSpace_mul u a hθ g.2⟩ :
      modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)).1 =
      (⟨x, hx⟩ : modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)).1
    congr 1
    apply (modelSpaceConjugation hΘ).injective
    apply Subtype.ext
    rw [hconj, hh_eq]

/-- For every disc automorphism $\psi = \psi_{u, a}$ and every inner multiplier $\theta$,
$C_\psi(K_\theta) = (1 - \bar{a} z) K_{\theta \circ \psi}$ and
$C_\psi(K_\theta) < K_{z(\theta \circ \psi)}$ holds strictly. -/
theorem map_diskAutomorphismCompositionEquiv_modelSpace_eq_and_lt
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (modelSpace (compDiskAutomorphismLinf u a θ)).map
        (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)).toLinearMap ∧
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap <
      modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) := by
  refine ⟨map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ, lt_of_le_of_ne ?_ ?_⟩
  · rw [map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ]
    rintro _ ⟨g, hg, rfl⟩
    exact one_sub_mem_modelSpace_mul u a hθ hg
  · intro heq
    have hq_mem : complementaryQuotient u a hθ ∈
        modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) := by
      rw [complementaryQuotient_def]; exact Subtype.prop _
    have hq_in : complementaryQuotient u a hθ ∈
        (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap := heq ▸ hq_mem
    have h0 := (mem_map_compositionOp_modelSpace_iff_inner_complementaryQuotient u a hθ hq_mem).mp
      hq_in
    exact complementaryQuotient_ne_zero u a hθ (inner_self_eq_zero.mp h0)

/-- The analytic boundary multiplier
$m(t) = (e_1(t)\,(\theta \circ \psi)(t) - a\,\theta(0))\,\overline{\psi(t)}$ realizing
$\frac{z(\theta \circ \psi) - a\,\theta(0)}{\psi}$ on `TauCeti.HardySpace`. -/
def complementaryMultiplier (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
    algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
      (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)) *
    star (diskAutomorphismMultiplier u a)

/-- Explicit formula for `Papers.arxiv_2309_08306.complementaryMultiplier`. -/
theorem complementaryMultiplier_def (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    complementaryMultiplier u a θ =
      (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
        algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
           (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)) *
        star (diskAutomorphismMultiplier u a) :=
  (rfl)

/-- Algebraic identity $m \cdot \psi = z(\theta \circ \psi) - a\,\theta(0)$ in
$L^\infty(\mathbb{T})$. -/
theorem complementaryMultiplier_mul_diskAutomorphismMultiplier
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    complementaryMultiplier u a θ * diskAutomorphismMultiplier u a =
      fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
        algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
          (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) := by
  have hunit : star (diskAutomorphismMultiplier u a) * diskAutomorphismMultiplier u a = 1 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_mul (star (diskAutomorphismMultiplier u a))
        (diskAutomorphismMultiplier u a),
      Lp.coeFn_star (diskAutomorphismMultiplier u a),
      (isInnerMultiplier_diskAutomorphismMultiplier u a).ae_norm_eq_one,
      (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1)] with t h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, Pi.star_apply, RCLike.star_def, Complex.conj_mul', h3, h4,
      Pi.one_apply]
    norm_num
  rw [complementaryMultiplier_def, mul_assoc, hunit, mul_one]

/-- For inner $\theta$, `Papers.arxiv_2309_08306.complementaryMultiplier u a θ` belongs to
`TauCeti.hardyMultiplierAlgebra`. -/
theorem complementaryMultiplier_mem_hardyMultiplierAlgebra
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    complementaryMultiplier u a θ ∈ hardyMultiplierAlgebra := by
  generalize hq_def : complementaryQuotient u a hθ = q
  set w : HardySpace := (-starRingEnd ℂ (u : ℂ)) •
    toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) q
  have hae : (complementaryMultiplier u a θ : UnitAddCircle → ℂ) =ᵐ[μT]
      ((w : HardySpace) : L2T) := by
    have hshift := congrArg (fun g : HardySpace ↦ (g : L2T))
      (hardyShift_sub_smul_complementaryQuotient u a hθ)
    rw [hq_def] at hshift
    have hΘ_alg := (isInnerMultiplier_fourierLp_one.mul
      (isInnerMultiplier_compDiskAutomorphismLinf u a hθ)).mem_hardyMultiplierAlgebra
    rw [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply, Submodule.coe_sub,
      Submodule.coe_smul] at hshift
    have hw_eq : (w : L2T) = (-starRingEnd ℂ (u : ℂ)) •
        ((q : L2T) - starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • (q : L2T))) := by
      dsimp only [w]
      rw [Submodule.coe_smul, toeplitz_one_sub_conj_smul_eq, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply, Submodule.coe_sub, Submodule.coe_smul,
        coe_hardyShift_apply]
    have halg_ae :
        (algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) :
          UnitAddCircle → ℂ) =ᵐ[μT]
          fun _ ↦ a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      filter_upwards [Lp.coeFn_smul (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)
        (1 : LinfT), (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1)]
        with s hs1 hs2
      rw [hs1, Pi.smul_apply, hs2, Pi.one_apply, smul_eq_mul, mul_one]
    filter_upwards [Lp.coeFn_mul
        (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
          algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0))
        (star (diskAutomorphismMultiplier u a)),
      Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)
        (algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)),
      coe_toeplitz_hardyBasis_zero_ae hΘ_alg,
      Lp.coeFn_sub (toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)
          (hardyBasis 0) : L2T)
        ((a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) • (hardyBasis 0 : L2T)),
      Lp.coeFn_smul (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) (hardyBasis 0 : L2T),
      coeFn_fourierLp (T := 1) 2 0,
      Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 • (q : L2T)) (a.1 • (q : L2T)),
      Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (q : L2T),
      Lp.coeFn_smul a.1 (q : L2T),
      coeFn_fourierLp (T := 1) ∞ 1,
      Lp.coeFn_star (diskAutomorphismMultiplier u a),
      coeFn_diskAutomorphismMultiplier_ae u a,
      Lp.coeFn_smul (-starRingEnd ℂ (u : ℂ))
        ((q : L2T) - starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • (q : L2T))),
      Lp.coeFn_sub (q : L2T) (starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • (q : L2T))),
      Lp.coeFn_smul (starRingEnd ℂ a.1) (fourierLp (T := 1) ∞ 1 • (q : L2T)),
      halg_ae]
      with t hm hsub hΘ0 hR_sub hR_smul he0 hL_sub hqf1 hqa hf1 hstar hψ hw1 hw2 hw3 halg_t
    have hshift_t := congrFun (congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) hshift) t
    rw [hL_sub, Pi.sub_apply, hqf1, Pi.smul_apply', smul_eq_mul, hf1, hqa, Pi.smul_apply,
      smul_eq_mul, hR_sub, Pi.sub_apply, hΘ0, hR_smul, Pi.smul_apply, smul_eq_mul,
      coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, he0, fourier_zero, mul_one] at hshift_t
    have hw_t := congrFun (congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) hw_eq) t
    rw [hw1, Pi.smul_apply, smul_eq_mul, hw2, Pi.sub_apply, hw3, Pi.smul_apply, smul_eq_mul,
      hqf1, Pi.smul_apply', smul_eq_mul, hf1] at hw_t
    have hsub' : (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
        algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)) t =
        fourier (T := 1) 1 t * (q : L2T) t - a.1 * (q : L2T) t := by
      rw [hsub, Pi.sub_apply, halg_t, ← hshift_t]
    rw [complementaryMultiplier_def, hm, Pi.mul_apply, hsub', hstar, Pi.star_apply,
      RCLike.star_def, hψ, hw_t]
    have hf_toC : fourier (T := 1) 1 t = toC t := by rw [fourier_apply, one_zsmul]
    rw [hf_toC]
    have hψ_unit : starRingEnd ℂ (diskAutomorphism u a (toC t)) *
        diskAutomorphism u a (toC t) = 1 := by
      rw [Complex.conj_mul', norm_diskAutomorphism_of_norm_eq_one u a (Circle.norm_coe _)]
      norm_num
    have hψ_ne : diskAutomorphism u a (toC t) ≠ 0 :=
      fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hψ_unit; exact hψ_unit.symm)
    have hden : 1 - starRingEnd ℂ a.1 * toC t ≠ 0 :=
      one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le
    have hu1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; norm_num
    refine mul_right_cancel₀ hψ_ne ?_
    generalize (q : L2T) t = qt
    calc (toC t * qt - a.1 * qt) *
            starRingEnd ℂ (diskAutomorphism u a (toC t)) * diskAutomorphism u a (toC t)
        = (toC t - a.1) * qt *
            (starRingEnd ℂ (diskAutomorphism u a (toC t)) *
              diskAutomorphism u a (toC t)) := by ring
      _ = (toC t - a.1) * qt := by rw [hψ_unit, mul_one]
      _ = (-starRingEnd ℂ (u : ℂ) * (qt - starRingEnd ℂ a.1 * (toC t * qt))) *
            ((u : ℂ) * ((a.1 - toC t) / (1 - starRingEnd ℂ a.1 * toC t))) := by
          rw [div_eq_mul_inv, mul_comm (starRingEnd ℂ a.1) (toC t)]
          have hden' : 1 - toC t * starRingEnd ℂ a.1 ≠ 0 := by rwa [mul_comm]
          generalize hinvD : (1 - toC t * starRingEnd ℂ a.1)⁻¹ = invD
          have hD : (1 - toC t * starRingEnd ℂ a.1) * invD = 1 := by
            rw [← hinvD]; exact mul_inv_cancel₀ hden'
          linear_combination
            qt * (a.1 - toC t) * (starRingEnd ℂ (u : ℂ) * (u : ℂ)) * hD +
              (a.1 - toC t) * qt * hu1
      _ = (-starRingEnd ℂ (u : ℂ) * (qt - starRingEnd ℂ a.1 * (toC t * qt))) *
            diskAutomorphism u a (toC t) := by rw [diskAutomorphism_def]
  rw [mem_hardyMultiplierAlgebra_iff]
  intro n hn
  rw [fourierCoeff_congr_ae hae]
  exact HardySpace.fourierCoeff_eq_zero w hn

/-- Precomposition of the coordinate multiplier $e_1$ with $\psi_{u, a}$ in $L^\infty(\mathbb{T})$
equals the disc automorphism multiplier $\psi_{u, a}$. -/
theorem compDiskAutomorphismLinf_fourierLp_one (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    compDiskAutomorphismLinf u a (fourierLp (T := 1) ∞ 1) = diskAutomorphismMultiplier u a := by
  have hf1 : fourierLp (T := 1) ∞ 1 ∈ hardyMultiplierAlgebra :=
    (fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one
  refine eq_of_eqOn_diskFunction_toeplitz
    (compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra u a hf1)
    (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra fun z hz ↦ ?_
  rw [diskFunction_toeplitz_compDiskAutomorphismLinf u a hf1 hz, ← hardyShift_def,
    diskFunction_hardyShift _ (mem_ball_zero_iff.mp (mapsTo_ball_diskAutomorphism u a hz)),
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
    diskFunction_toeplitz_diskAutomorphismMultiplier u a hz]

/-- For every disc automorphism $\psi = \psi_{u, a}$, the model space $K_\psi$ is the
one-dimensional subspace spanned by the reproducing kernel $k_a(z) = (1 - \bar{a} z)^{-1}$. -/
theorem modelSpace_diskAutomorphismMultiplier_eq_span_reproducingKernel
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    modelSpace (diskAutomorphismMultiplier u a) =
      Submodule.span ℂ {HardySpace.reproducingKernel a} := by
  have hk_eq : weightedCompositionOp u a (hardyBasis 0) =
      (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) • HardySpace.reproducingKernel a :=
    ext_diskFunction fun z hz ↦ by
      rw [diskFunction_weightedCompositionOp u a _ hz, HardySpace.diskFunction_hardyBasis,
        pow_zero, mul_one, HardySpace.diskFunction_smul,
        HardySpace.diskFunction_reproducingKernel a (mem_ball_zero_iff.mp hz), div_eq_mul_inv]
  have hsqrt : (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'
  rw [← compDiskAutomorphismLinf_fourierLp_one u a]
  let e := weightedCompositionModelSpaceEquiv u a isInnerMultiplier_fourierLp_one
  have he0 : modelSpace (fourierLp (T := 1) ∞ 1) = Submodule.span ℂ {hardyBasis 0} := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, modelSpace_fourierLp_natCast 1]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rfl
    · rintro rfl
      exact ⟨⟨0, zero_lt_one⟩, rfl⟩
  ext g
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hg
    have hf0_mem : (e.symm ⟨g, hg⟩ : HardySpace) ∈ Submodule.span ℂ {hardyBasis 0} :=
      he0 ▸ (e.symm ⟨g, hg⟩).2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf0_mem
    refine ⟨c * (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ), ?_⟩
    have hg_eq : g = weightedCompositionOp u a (e.symm ⟨g, hg⟩ : HardySpace) := by
      rw [← coe_weightedCompositionModelSpaceEquiv_apply u a isInnerMultiplier_fourierLp_one]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩).symm
    rw [hg_eq, ← hc, map_smul, hk_eq, smul_smul]
  · rintro ⟨c, rfl⟩
    have he0_mem : hardyBasis 0 ∈ modelSpace (fourierLp (T := 1) ∞ 1) :=
      he0 ▸ Submodule.mem_span_singleton_self _
    have hwe0 : weightedCompositionOp u a (hardyBasis 0) ∈
        modelSpace (compDiskAutomorphismLinf u a (fourierLp (T := 1) ∞ 1)) :=
      coe_weightedCompositionModelSpaceEquiv_apply u a isInnerMultiplier_fourierLp_one
        ⟨hardyBasis 0, he0_mem⟩ ▸ (e ⟨hardyBasis 0, he0_mem⟩).2
    have hka_mem : HardySpace.reproducingKernel a ∈
        modelSpace (compDiskAutomorphismLinf u a (fourierLp (T := 1) ∞ 1)) := by
      have : HardySpace.reproducingKernel a =
          (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ • weightedCompositionOp u a (hardyBasis 0) := by
        rw [hk_eq, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hwe0
    exact Submodule.smul_mem _ _ hka_mem

private lemma toeplitz_complementaryMultiplier_hardyBasis_zero_eq
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : LinfT} (hθ : IsInnerMultiplier θ) :
    toeplitz (complementaryMultiplier u a θ) (hardyBasis 0) =
      (-starRingEnd ℂ (u : ℂ)) •
        toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)
          (complementaryQuotient u a hθ) := by
  have hm_alg := complementaryMultiplier_mem_hardyMultiplierAlgebra u a hθ
  have hshift_q := hardyShift_sub_smul_complementaryQuotient u a hθ
  have hΘ_alg := (isInnerMultiplier_fourierLp_one.mul
    (isInnerMultiplier_compDiskAutomorphismLinf u a hθ)).mem_hardyMultiplierAlgebra
  generalize complementaryQuotient u a hθ = q at hshift_q ⊢
  set w : HardySpace := (-starRingEnd ℂ (u : ℂ)) •
    toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) q
  apply Subtype.ext
  apply Lp.ext
  have hshift := congrArg (fun g : HardySpace ↦ (g : L2T)) hshift_q
  rw [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply, Submodule.coe_sub,
    Submodule.coe_smul] at hshift
  have hw_eq : (w : L2T) = (-starRingEnd ℂ (u : ℂ)) •
      ((q : L2T) - starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • (q : L2T))) := by
    dsimp only [w]
    rw [Submodule.coe_smul, toeplitz_one_sub_conj_smul_eq, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply, Submodule.coe_sub, Submodule.coe_smul,
      coe_hardyShift_apply]
  have halg_ae :
      (algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) :
        UnitAddCircle → ℂ) =ᵐ[μT]
        fun _ ↦ a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    filter_upwards [Lp.coeFn_smul (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)
      (1 : LinfT), (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1)]
      with s hs1 hs2
    rw [hs1, Pi.smul_apply, hs2, Pi.one_apply, smul_eq_mul, mul_one]
  filter_upwards [coe_toeplitz_hardyBasis_zero_ae hm_alg,
    Lp.coeFn_mul
      (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
        algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0))
      (star (diskAutomorphismMultiplier u a)),
    Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)
      (algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)),
    coe_toeplitz_hardyBasis_zero_ae hΘ_alg,
    Lp.coeFn_sub (toeplitz (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)
        (hardyBasis 0) : L2T)
      ((a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) • (hardyBasis 0 : L2T)),
    Lp.coeFn_smul (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) (hardyBasis 0 : L2T),
    coeFn_fourierLp (T := 1) 2 0,
    Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 • (q : L2T)) (a.1 • (q : L2T)),
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (q : L2T),
    Lp.coeFn_smul a.1 (q : L2T),
    coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_star (diskAutomorphismMultiplier u a),
    coeFn_diskAutomorphismMultiplier_ae u a,
    Lp.coeFn_smul (-starRingEnd ℂ (u : ℂ))
      ((q : L2T) - starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • (q : L2T))),
    Lp.coeFn_sub (q : L2T) (starRingEnd ℂ a.1 • (fourierLp (T := 1) ∞ 1 • (q : L2T))),
    Lp.coeFn_smul (starRingEnd ℂ a.1) (fourierLp (T := 1) ∞ 1 • (q : L2T)),
    halg_ae]
    with t hm0 hm hsub hΘ0 hR_sub hR_smul he0 hL_sub hqf1 hqa hf1 hstar hψ hw1 hw2 hw3 halg_t
  rw [hm0]
  have hshift_t := congrFun (congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) hshift) t
  rw [hL_sub, Pi.sub_apply, hqf1, Pi.smul_apply', smul_eq_mul, hf1, hqa, Pi.smul_apply,
    smul_eq_mul, hR_sub, Pi.sub_apply, hΘ0, hR_smul, Pi.smul_apply, smul_eq_mul,
    coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, he0, fourier_zero, mul_one] at hshift_t
  have hw_t := congrFun (congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) hw_eq) t
  rw [hw1, Pi.smul_apply, smul_eq_mul, hw2, Pi.sub_apply, hw3, Pi.smul_apply, smul_eq_mul,
    hqf1, Pi.smul_apply', smul_eq_mul, hf1] at hw_t
  have hsub' : (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ -
      algebraMap ℂ LinfT (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)) t =
      fourier (T := 1) 1 t * (q : L2T) t - a.1 * (q : L2T) t := by
    rw [hsub, Pi.sub_apply, halg_t, ← hshift_t]
  rw [complementaryMultiplier_def, hm, Pi.mul_apply, hsub', hstar, Pi.star_apply,
    RCLike.star_def, hψ, hw_t]
  have hf_toC : fourier (T := 1) 1 t = toC t := by rw [fourier_apply, one_zsmul]
  rw [hf_toC]
  have hψ_unit : starRingEnd ℂ (diskAutomorphism u a (toC t)) *
      diskAutomorphism u a (toC t) = 1 := by
    rw [Complex.conj_mul', norm_diskAutomorphism_of_norm_eq_one u a (Circle.norm_coe _)]
    norm_num
  have hψ_ne : diskAutomorphism u a (toC t) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hψ_unit; exact hψ_unit.symm)
  have hden : 1 - starRingEnd ℂ a.1 * toC t ≠ 0 :=
    one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le
  have hu1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]; norm_num
  refine mul_right_cancel₀ hψ_ne ?_
  generalize (q : L2T) t = qt
  calc (toC t * qt - a.1 * qt) *
          starRingEnd ℂ (diskAutomorphism u a (toC t)) * diskAutomorphism u a (toC t)
      = (toC t - a.1) * qt *
          (starRingEnd ℂ (diskAutomorphism u a (toC t)) *
            diskAutomorphism u a (toC t)) := by ring
    _ = (toC t - a.1) * qt := by rw [hψ_unit, mul_one]
    _ = (-starRingEnd ℂ (u : ℂ) * (qt - starRingEnd ℂ a.1 * (toC t * qt))) *
          ((u : ℂ) * ((a.1 - toC t) / (1 - starRingEnd ℂ a.1 * toC t))) := by
        rw [div_eq_mul_inv, mul_comm (starRingEnd ℂ a.1) (toC t)]
        have hden' : 1 - toC t * starRingEnd ℂ a.1 ≠ 0 := by rwa [mul_comm]
        generalize hinvD : (1 - toC t * starRingEnd ℂ a.1)⁻¹ = invD
        have hD : (1 - toC t * starRingEnd ℂ a.1) * invD = 1 := by
          rw [← hinvD]; exact mul_inv_cancel₀ hden'
        linear_combination
          qt * (a.1 - toC t) * (starRingEnd ℂ (u : ℂ) * (u : ℂ)) * hD +
            (a.1 - toC t) * qt * hu1
    _ = (-starRingEnd ℂ (u : ℂ) * (qt - starRingEnd ℂ a.1 * (toC t * qt))) *
          diskAutomorphism u a (toC t) := by rw [diskAutomorphism_def]

private lemma complementaryMultiplier_image_modelSpace_eq_span
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : LinfT} (hθ : IsInnerMultiplier θ) :
    Submodule.span ℂ {complementaryQuotient u a hθ} =
      (modelSpace (diskAutomorphismMultiplier u a)).map
        (toeplitz (complementaryMultiplier u a θ)).toLinearMap := by
  have hm_alg := complementaryMultiplier_mem_hardyMultiplierAlgebra u a hθ
  have hm_ka : toeplitz (complementaryMultiplier u a θ) (HardySpace.reproducingKernel a) =
      (-starRingEnd ℂ (u : ℂ)) • complementaryQuotient u a hθ := by
    have hcomm : toeplitz (complementaryMultiplier u a θ)
        (toeplitz (weightMultiplier a) (hardyBasis 0)) =
        toeplitz (weightMultiplier a)
          (toeplitz (complementaryMultiplier u a θ) (hardyBasis 0)) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        toeplitz_comp_of_analytic _ _
          ((mem_hardyMultiplierAlgebra_iff _).mp (weightMultiplier_mem_hardyMultiplierAlgebra a)),
        toeplitz_comp_of_analytic _ _ ((mem_hardyMultiplierAlgebra_iff _).mp hm_alg),
        mul_comm]
    rw [reproducingKernel_eq_smul_toeplitz_weightMultiplier a, map_smul, hcomm,
      toeplitz_complementaryMultiplier_hardyBasis_zero_eq u a hθ, map_smul,
      smul_comm _ (-starRingEnd ℂ (u : ℂ)),
      toeplitz_weightMultiplier_comp_one_sub a (complementaryQuotient u a hθ)]
  rw [modelSpace_diskAutomorphismMultiplier_eq_span_reproducingKernel, Submodule.map_span,
    Set.image_singleton]
  change Submodule.span ℂ {complementaryQuotient u a hθ} =
    Submodule.span ℂ {toeplitz (complementaryMultiplier u a θ) (HardySpace.reproducingKernel a)}
  rw [hm_ka]
  have hc : -starRingEnd ℂ (u : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (by
      rw [← norm_ne_zero_iff, Complex.norm_conj, Circle.norm_coe]; exact one_ne_zero)
  ext x
  simp only [Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r * (-starRingEnd ℂ (u : ℂ))⁻¹,
      by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, hr]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r * (-starRingEnd ℂ (u : ℂ)),
      by rw [smul_smul] at hr; exact hr⟩⟩

/-- Explicit description of the orthogonal complement $K_{z(\theta \circ \psi)} \ominus
C_\psi(K_\theta)$: it is spanned by the nonzero quotient
$q(z) = \frac{z(\theta \circ \psi)(z) - a\,\theta(0)}{z - a}$, satisfies the orthogonal direct-sum
decomposition $C_\psi(K_\theta) \sqcup \mathbb{C} \cdot q = K_{z(\theta \circ \psi)}$, and equals
the image of $K_\psi$ under multiplication by
$\frac{z(\theta \circ \psi) - a\,\theta(0)}{\psi}$. -/
theorem inf_orthogonal_map_modelSpace_eq_span_and_map_modelSpace
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) ⊓
        ((modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap)ᗮ =
      Submodule.span ℂ {complementaryQuotient u a hθ} ∧
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap ⊔
        Submodule.span ℂ {complementaryQuotient u a hθ} =
      modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) ∧
    Submodule.span ℂ {complementaryQuotient u a hθ} =
      (modelSpace (diskAutomorphismMultiplier u a)).map
        (toeplitz (complementaryMultiplier u a θ)).toLinearMap := by
  have hq_mem : complementaryQuotient u a hθ ∈
      modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) :=
    Subtype.prop _
  have hq_ne := complementaryQuotient_ne_zero u a hθ
  have hspan_eq := complementaryMultiplier_image_modelSpace_eq_span u a hθ
  have hmem_iff {x : HardySpace}
      (hx : x ∈ modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)) :
      x ∈ (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap ↔
        ⟪complementaryQuotient u a hθ, x⟫_ℂ = 0 :=
    mem_map_compositionOp_modelSpace_iff_inner_complementaryQuotient u a hθ hx
  have hlt := (map_diskAutomorphismCompositionEquiv_modelSpace_eq_and_lt u a hθ).2
  generalize complementaryQuotient u a hθ = q at hq_mem hq_ne hspan_eq hmem_iff
  set N := (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap
  set KΘ := modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ)
  have hq_orth : q ∈ Nᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact inner_eq_zero_symm.mp ((hmem_iff (hlt.le hy)).mp hy)
  have hqq_ne : ⟪q, q⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hq_ne
  have hdecomp : ∀ x ∈ KΘ, ∃ y ∈ N, ∃ c : ℂ, x = y + c • q := fun x hx ↦ by
    let c : ℂ := ⟪q, x⟫_ℂ / ⟪q, q⟫_ℂ
    let y : HardySpace := x - c • q
    have hyΘ : y ∈ KΘ := KΘ.sub_mem hx (KΘ.smul_mem c hq_mem)
    have hy_orth : ⟪q, y⟫_ℂ = 0 := by
      dsimp only [y, c]
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hqq_ne, sub_self]
    exact ⟨y, (hmem_iff hyΘ).mpr hy_orth, c, by dsimp only [y]; abel⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, hspan_eq⟩
  · rintro x ⟨hxΘ, hx_orth⟩
    obtain ⟨y, hyN, c, rfl⟩ := hdecomp x hxΘ
    have hy_orth_all : y ∈ Nᗮ := by
      have hcq : c • q ∈ Nᗮ := Nᗮ.smul_mem c hq_orth
      have hsub := Nᗮ.sub_mem hx_orth hcq
      rwa [add_sub_cancel_right] at hsub
    have hy0 : y = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal N y).mp hy_orth_all y hyN)
    rw [hy0, zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · exact (Submodule.span_singleton_le_iff_mem q _).mpr ⟨hq_mem, hq_orth⟩
  · exact sup_le hlt.le ((Submodule.span_singleton_le_iff_mem q _).mpr hq_mem)
  · intro x hx
    obtain ⟨y, hyN, c, rfl⟩ := hdecomp x hx
    exact Submodule.add_mem_sup hyN (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

end Papers.arxiv_2309_08306
