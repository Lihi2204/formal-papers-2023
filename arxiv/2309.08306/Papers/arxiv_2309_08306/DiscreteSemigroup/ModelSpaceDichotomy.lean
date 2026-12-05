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

public import Papers.arxiv_2309_08306.DiscreteSemigroup.ModelSpaceComplement

import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic

/-!
# Center-Vanishing Dichotomy for $C_\psi(K_\theta)$ and Involutive Blaschke Example

This module formalizes Remark 2.5(1)–(2) and Example 2.7 of Y. Liang and J. R. Partington,
*Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 196–203 and 215–218), under standard Lean
axioms.

## Main declarations

- **Center-vanishing vs. nonvanishing dichotomy (Remark 2.5)**:
  - `Papers.arxiv_2309_08306.exists_mul_eq_and_map_modelSpace_of_diskFunction_zero_eq_zero`:
    when $\theta(0) = 0$, $\psi$ divides $\theta \circ \psi$ in $H^\infty(\mathbb{T})$ and
    $C_\psi(K_\theta) = K_{z (\theta \circ \psi) / \psi}$.
  - `Papers.arxiv_2309_08306.forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero`:
    when $\theta(0) \neq 0$, $C_\psi(K_\theta) \neq K_\vartheta$ for every inner multiplier
    $\vartheta$ if and only if $a \neq 0$ and $K_\theta \neq \bot$.
  - `Papers.arxiv_2309_08306.map_modelSpace_eq_modelSpace_at_center_zero_counterexample`,
    `Papers.arxiv_2309_08306.map_modelSpace_one_eq_modelSpace_one_counterexample`:
    boundary counterexamples at $a = 0$ (rotations) and $\theta = \gamma \cdot 1$ (unimodular
    constants).
- **Involutive Blaschke example (Example 2.7)**:
  - `Papers.arxiv_2309_08306.example_involutive_blaschke`:
    complete verification of $K_b = \mathbb{C} \cdot k_a$,
    $C_b(K_b) = (1 - \bar{a} z) K_z = \ker T_{b / z^2}$, non-model-space property of $C_b(K_b)$,
    and $K_{z^2} \sqcap (C_b(K_b))^\perp = \mathbb{C} \cdot (z + a)$ for
    $b(z) = (a - z)/(1 - \bar{a} z)$ with $a \in B(0, 1) \setminus \{0\}$.

## Source correspondence

- `main.tex`, Subsection 2.1 (lines 196–203 and 215–218):
  - Remark 2.5(1)–(2) (lines 196–203):
    `Papers.arxiv_2309_08306.exists_mul_eq_and_map_modelSpace_of_diskFunction_zero_eq_zero`,
    `Papers.arxiv_2309_08306.forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero`,
    `Papers.arxiv_2309_08306.map_modelSpace_eq_modelSpace_at_center_zero_counterexample`,
    `Papers.arxiv_2309_08306.map_modelSpace_one_eq_modelSpace_one_counterexample`.
  - Example 2.7 (lines 215–218):
    `Papers.arxiv_2309_08306.example_involutive_blaschke`.

## Formalization notes

1. In Remark 2.5(2) (`main.tex`, line 200), for $\theta(0) \neq 0$, $C_\psi(K_\theta)$ fails to be
   a model space iff $a \neq 0$ and $K_\theta \neq \bot$; rotations ($a = 0$) yield
   $C_\psi(K_\theta) = K_{\theta \circ \psi}$ and unimodular constants yield $C_\psi(K_\theta) =
   \bot = K_1$
   (`forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero`,
   `map_modelSpace_eq_modelSpace_at_center_zero_counterexample`,
   `map_modelSpace_one_eq_modelSpace_one_counterexample`).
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

private lemma fourierLp_zero_eq_one : fourierLp (T := 1) ∞ 0 = 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0,
    (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1)] with t h1 h2
  rw [h1, h2, fourier_zero, Pi.one_apply]

private lemma fourierLp_mul_fourierLp (m n : ℤ) :
    fourierLp (T := 1) ∞ m * fourierLp (T := 1) ∞ n = fourierLp (T := 1) ∞ (m + n) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ m) (fourierLp (T := 1) ∞ n),
    coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n,
    coeFn_fourierLp (T := 1) ∞ (m + n)] with t h1 h2 h3 h4
  rw [h1, Pi.mul_apply, h2, h3, h4, ← fourier_add]

private lemma adjoint_hardyShift_comp_hardyShift_local (g : HardySpace) :
    ContinuousLinearMap.adjoint hardyShift (hardyShift g) = g := by
  apply hardyBasis.repr.injective
  ext n
  rw [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis n]
  exact ({ toLinearMap := hardyShift.toLinearMap, norm_map' := norm_hardyShift_apply } :
    HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map _ _

private lemma hardyBasis_repr_eq_diskFunction_zero_adjoint_pow (y : HardySpace) (n : ℕ) :
    hardyBasis.repr y n = (((ContinuousLinearMap.adjoint hardyShift) ^ n) y).diskFunction 0 := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_apply_eq_self, HardySpace.diskFunction_apply_zero,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, ← hardyBasis_repr]
  | succ m ih =>
    rw [← hardyBasis_repr_adjoint_hardyShift, ih, ← mul_apply_eq_comp, ← pow_succ]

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

/-- If an inner multiplier $\theta$ vanishes at the origin ($F_{T_\theta e_0}(0) = 0$), then for
every disc automorphism $\psi = \psi_{u, a}$, $\psi$ divides $\theta \circ \psi$ in
$H^\infty(\mathbb{T})$ and $C_\psi(K_\theta) = K_{z (\theta \circ \psi) / \psi}$. -/
theorem exists_mul_eq_and_map_modelSpace_of_diskFunction_zero_eq_zero
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (h0 : (toeplitz θ (hardyBasis 0)).diskFunction 0 = 0) :
    ∃ η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier η ∧
      compDiskAutomorphismLinf u a θ = diskAutomorphismMultiplier u a * η ∧
      (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
        modelSpace (fourierLp (T := 1) ∞ 1 * η) := by
  let θ₀ : LinfT := fourierLp (T := 1) ∞ (-1) * θ
  have hθ₀_norm : ∀ᵐ t ∂μT, ‖θ₀ t‖ = 1 := by
    filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) θ,
      coeFn_fourierLp (T := 1) ∞ (-1), hθ.ae_norm_eq_one] with t h1 h2 h3
    rw [h1, Pi.mul_apply, h2, norm_mul, fourier_apply, Circle.norm_coe, h3, one_mul]
  have hθ₀_alg : θ₀ ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    have hcoeff : fourierCoeff θ₀ n = fourierCoeff θ (n + 1) := by
      have heq : (θ₀ : UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ fourier (T := 1) (-1) t * θ t := by
        filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) θ,
          coeFn_fourierLp (T := 1) ∞ (-1)] with t h1 h2
        rw [h1, Pi.mul_apply, h2]
      rw [fourierCoeff_congr_ae heq, fourierCoeff, fourierCoeff]
      congr 1; funext x
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add]
      congr 3; omega
    rw [hcoeff]
    by_cases hn1 : n + 1 = 0
    · rw [hn1,
        ← fourierCoeff_congr_ae (coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra),
        ← HardySpace.diskFunction_apply_zero, h0]
    · exact (mem_hardyMultiplierAlgebra_iff θ).mp hθ.mem_hardyMultiplierAlgebra (n + 1) (by omega)
  have hθ₀ : IsInnerMultiplier θ₀ := isInnerMultiplier_iff.mpr ⟨hθ₀_alg, hθ₀_norm⟩
  have hθ_fac : θ = fourierLp (T := 1) ∞ 1 * θ₀ := by
    dsimp only [θ₀]
    rw [← mul_assoc, fourierLp_mul_fourierLp, add_neg_cancel, fourierLp_zero_eq_one, one_mul]
  let η : LinfT := compDiskAutomorphismLinf u a θ₀
  have hη : IsInnerMultiplier η := isInnerMultiplier_compDiskAutomorphismLinf u a hθ₀
  have hcomp : compDiskAutomorphismLinf u a θ = diskAutomorphismMultiplier u a * η := by
    rw [hθ_fac, compDiskAutomorphismLinf_mul, compDiskAutomorphismLinf_fourierLp_one]
  refine ⟨η, hη, hcomp, ?_⟩
  rw [map_diskAutomorphismCompositionEquiv_modelSpace, hcomp]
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
  have hsym : star (diskAutomorphismMultiplier u a * η) * diskAutomorphismMultiplier u a *
      fourierLp (T := 1) ∞ (-1) = star (fourierLp (T := 1) ∞ 1 * η) := by
    rw [star_mul, star_mul, mul_assoc (star η), hunit, mul_one, star_fourierLp]
  rw [hsym]
  ext f
  exact (mem_modelSpace_iff_toeplitz_star_eq_zero _ f).symm

private lemma exists_innerMultiplier_mul_eq_of_modelSpace_le
    {Θ ϑ : LinfT} (hΘ : IsInnerMultiplier Θ) (hϑ : IsInnerMultiplier ϑ)
    (hle : modelSpace ϑ ≤ modelSpace Θ) :
    ∃ φ : LinfT, IsInnerMultiplier φ ∧ Θ = ϑ * φ := by
  have hran_le : (toeplitz Θ).range ≤ (toeplitz ϑ).range := by
    intro y hy
    let R : Submodule ℂ HardySpace := LinearMap.range (toeplitz ϑ : HardySpace →ₗ[ℂ] HardySpace)
    have : CompleteSpace R :=
      (isClosed_range_toeplitz_of_isInnerMultiplier hϑ).completeSpace_coe
    have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := R) y
    have hy_orth_K : ∀ x ∈ modelSpace ϑ, ⟪x, y⟫_ℂ = 0 := by
      intro x hx
      obtain ⟨h, rfl⟩ := hy
      exact inner_eq_zero_symm.mp ((mem_modelSpace_iff _ _).mp (hle hx) h)
    have hmem_K : Rᗮ.starProjection y ∈ modelSpace ϑ := by
      rw [mem_modelSpace_iff]
      intro g
      exact (Submodule.mem_orthogonal R _).mp (Submodule.starProjection_apply_mem Rᗮ y)
        (toeplitz ϑ g) ⟨g, rfl⟩
    have hdiff : Rᗮ.starProjection y = y - R.starProjection y := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hsplit
    have hproj_inner : ⟪Rᗮ.starProjection y, y - R.starProjection y⟫_ℂ = 0 := by
      rw [inner_sub_right, hy_orth_K _ hmem_K,
        inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal R _).mp (Submodule.starProjection_apply_mem Rᗮ y)
            (R.starProjection y) (Submodule.starProjection_apply_mem R y)),
        sub_zero]
    rw [← hdiff, inner_self_eq_zero] at hproj_inner
    rw [hproj_inner, add_zero] at hsplit
    exact hsplit ▸ Submodule.starProjection_apply_mem R y
  obtain ⟨φ_h, hφ_h⟩ := hran_le ⟨hardyBasis 0, rfl⟩
  let φ : LinfT := star ϑ * Θ
  have hϑ_unit : star ϑ * ϑ = 1 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_mul (star ϑ) ϑ, Lp.coeFn_star ϑ, hϑ.ae_norm_eq_one,
      (Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1)] with t h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, Pi.star_apply, RCLike.star_def, Complex.conj_mul', h3, h4,
      Pi.one_apply]
    norm_num
  have hφ_norm : ∀ᵐ t ∂μT, ‖φ t‖ = 1 := by
    filter_upwards [Lp.coeFn_mul (star ϑ) Θ, Lp.coeFn_star ϑ, hϑ.ae_norm_eq_one,
      hΘ.ae_norm_eq_one] with t h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, Pi.star_apply, RCLike.star_def, norm_mul, Complex.norm_conj,
      h3, h4, mul_one]
  have hφ_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT] (φ_h : L2T) := by
    change toeplitz ϑ φ_h = toeplitz Θ (hardyBasis 0) at hφ_h
    have h1 := congrArg (fun g : HardySpace ↦ (g : L2T)) hφ_h
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hϑ.mem_hardyMultiplierAlgebra] at h1
    filter_upwards [Lp.coeFn_mul (star ϑ) Θ, Lp.coeFn_star ϑ, hϑ.ae_norm_eq_one,
      coe_toeplitz_hardyBasis_zero_ae hΘ.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_ae ϑ (φ_h : L2T)] with t hm hst hn hΘt hmul_t
    have ht := congrFun (congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) h1) t
    rw [hmul_t, smul_eq_mul, hΘt] at ht
    rw [hm, Pi.mul_apply, ← ht, hst, Pi.star_apply, RCLike.star_def, ← mul_assoc,
      Complex.conj_mul', hn]
    simp
  have hφ_alg : φ ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [fourierCoeff_congr_ae hφ_ae]
    exact HardySpace.fourierCoeff_eq_zero φ_h hn
  have hϑ_unit' : ϑ * star ϑ = 1 := by rw [mul_comm, hϑ_unit]
  refine ⟨φ, isInnerMultiplier_iff.mpr ⟨hφ_alg, hφ_norm⟩, ?_⟩
  dsimp only [φ]
  rw [← mul_assoc, hϑ_unit', one_mul]

private lemma exists_reproducingKernel_of_dim_one_modelSpace
    {φ : LinfT} (hφ : IsInnerMultiplier φ) {k0 : HardySpace}
    (hk0_mem : k0 ∈ modelSpace φ) (hk0_ne : k0 ≠ 0)
    (hdim1 : ∀ x ∈ modelSpace φ, ∃ c : ℂ, x = c • k0) :
    ∃ w : Metric.ball (0 : ℂ) 1,
      HardySpace.reproducingKernel w ∈ modelSpace φ ∧
      modelSpace φ = Submodule.span ℂ {HardySpace.reproducingKernel w} := by
  have hKφ_inv : ∀ x ∈ modelSpace φ, ContinuousLinearMap.adjoint hardyShift x ∈ modelSpace φ :=
    fun _ hx ↦ adjoint_hardyShift_mapsTo_modelSpace hφ.mem_hardyMultiplierAlgebra hx
  obtain ⟨μc, hμc⟩ := hdim1 (ContinuousLinearMap.adjoint hardyShift k0) (hKφ_inv k0 hk0_mem)
  have hμ_lt : ‖μc‖ < 1 := by
    have hle_op : ‖ContinuousLinearMap.adjoint hardyShift k0‖ ≤ ‖k0‖ := by
      have hsplit := eq_smul_add_hardyShift k0
      have horth_e0 : ⟪k0.diskFunction 0 • hardyBasis 0,
          hardyShift (ContinuousLinearMap.adjoint hardyShift k0)⟫_ℂ = 0 := by
        rw [inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left,
          adjoint_hardyShift_hardyBasis_zero, inner_zero_left, mul_zero]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_e0
      rw [← hsplit, norm_hardyShift_apply] at hpyth
      nlinarith [sq_nonneg ‖k0.diskFunction 0 • (hardyBasis 0 : HardySpace)‖,
        norm_nonneg (ContinuousLinearMap.adjoint hardyShift k0), norm_nonneg k0]
    by_contra hge
    push Not at hge
    have hnorm_eq : ‖ContinuousLinearMap.adjoint hardyShift k0‖ = ‖k0‖ := by
      have h1 : ‖ContinuousLinearMap.adjoint hardyShift k0‖ = ‖μc‖ * ‖k0‖ := by
        rw [hμc, norm_smul]
      have hk0_pos : 0 < ‖k0‖ := norm_pos_iff.mpr hk0_ne
      nlinarith
    have hk0_0 : k0.diskFunction 0 = 0 := by
      have hsplit := eq_smul_add_hardyShift k0
      have horth_e0 : ⟪k0.diskFunction 0 • hardyBasis 0,
          hardyShift (ContinuousLinearMap.adjoint hardyShift k0)⟫_ℂ = 0 := by
        rw [inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left,
          adjoint_hardyShift_hardyBasis_zero, inner_zero_left, mul_zero]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_e0
      rw [← hsplit, norm_hardyShift_apply, hnorm_eq, norm_smul,
        hardyBasis.orthonormal.1 0, mul_one] at hpyth
      have hsq0 : ‖k0.diskFunction 0‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hiter : ∀ n : ℕ,
        ((ContinuousLinearMap.adjoint hardyShift) ^ n) k0 = (μc ^ n) • k0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hμc, smul_smul, pow_succ]
    apply hk0_ne
    apply hardyBasis.repr.injective; ext n
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply,
      hardyBasis_repr_eq_diskFunction_zero_adjoint_pow, hiter n, HardySpace.diskFunction_smul,
      hk0_0, mul_zero]
  let wμ : Metric.ball (0 : ℂ) 1 := ⟨starRingEnd ℂ μc, by
    rw [mem_ball_zero_iff, Complex.norm_conj]; exact hμ_lt⟩
  have hk0_form : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - μc * z) * k0.diskFunction z = k0.diskFunction 0 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsplit := congrArg (fun x : HardySpace ↦ x.diskFunction z) (eq_smul_add_hardyShift k0)
    rw [hμc, HardySpace.diskFunction_add _ _ hz1, HardySpace.diskFunction_smul,
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, diskFunction_hardyShift _ hz1,
      HardySpace.diskFunction_smul] at hsplit
    linear_combination hsplit
  have hk0_0_ne : k0.diskFunction 0 ≠ 0 := by
    intro h00
    apply hk0_ne
    refine ext_diskFunction fun z hz ↦ ?_
    have hden : 1 - starRingEnd ℂ wμ.1 * z ≠ 0 :=
      one_sub_conj_a_mul_ne_zero wμ (mem_ball_zero_iff.mp hz).le
    have hden' : 1 - μc * z ≠ 0 := by simpa [wμ] using hden
    rw [HardySpace.diskFunction_zero]
    exact mul_left_cancel₀ hden' (by rw [hk0_form z hz, h00, mul_zero])
  have hk0_eq_smul : k0 = k0.diskFunction 0 • HardySpace.reproducingKernel wμ :=
    ext_diskFunction fun z hz ↦ by
      have hden : 1 - starRingEnd ℂ wμ.1 * z ≠ 0 :=
        one_sub_conj_a_mul_ne_zero wμ (mem_ball_zero_iff.mp hz).le
      have hden' : 1 - μc * z ≠ 0 := by simpa [wμ] using hden
      rw [HardySpace.diskFunction_smul,
        HardySpace.diskFunction_reproducingKernel wμ (mem_ball_zero_iff.mp hz),
        show starRingEnd ℂ wμ.1 = μc from starRingEnd_self_apply μc]
      exact mul_left_cancel₀ hden' (by
        rw [hk0_form z hz, ← mul_assoc, mul_comm (1 - μc * z), mul_assoc,
          mul_inv_cancel₀ hden', mul_one])
  have hk_w_mem : HardySpace.reproducingKernel wμ ∈ modelSpace φ := by
    have hsc : (k0.diskFunction 0)⁻¹ • k0 = HardySpace.reproducingKernel wμ :=
      calc (k0.diskFunction 0)⁻¹ • k0
          = (k0.diskFunction 0)⁻¹ • (k0.diskFunction 0 • HardySpace.reproducingKernel wμ) :=
            congrArg _ hk0_eq_smul
        _ = HardySpace.reproducingKernel wμ := inv_smul_smul₀ hk0_0_ne _
    rw [← hsc]
    exact (modelSpace φ).smul_mem _ hk0_mem
  have hKφ_eq : modelSpace φ = Submodule.span ℂ {HardySpace.reproducingKernel wμ} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hk_w_mem)
    intro x hx
    obtain ⟨c, rfl⟩ := hdim1 x hx
    rw [hk0_eq_smul, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  exact ⟨wμ, hk_w_mem, hKφ_eq⟩

private lemma eq_smul_diskAutomorphismMultiplier_of_modelSpace_eq_span
    {φ : LinfT} (hφ : IsInnerMultiplier φ) (wμ : Metric.ball (0 : ℂ) 1)
    (hKφ_eq : modelSpace φ = Submodule.span ℂ {HardySpace.reproducingKernel wμ}) :
    ∃ γ : Circle, φ = (γ : ℂ) • diskAutomorphismMultiplier 1 wμ := by
  have he0_norm : ‖(hardyBasis 0 : HardySpace)‖ = 1 := hardyBasis.orthonormal.1 0
  let Rφ : Submodule ℂ HardySpace := LinearMap.range (toeplitz φ : HardySpace →ₗ[ℂ] HardySpace)
  let Rw : Submodule ℂ HardySpace :=
    LinearMap.range (toeplitz (diskAutomorphismMultiplier 1 wμ) : HardySpace →ₗ[ℂ] HardySpace)
  have hran_eq : Rφ = Rw := by
    have horth_eq : Rφᗮ = Rwᗮ := by
      have heq1 : Rφᗮ = modelSpace φ := by
        ext v
        rw [Submodule.mem_orthogonal, mem_modelSpace_iff]
        refine ⟨fun hv g ↦ hv (toeplitz φ g) ⟨g, rfl⟩, ?_⟩
        rintro hv _ ⟨g, rfl⟩
        exact hv g
      have heq2 : Rwᗮ = modelSpace (diskAutomorphismMultiplier 1 wμ) := by
        ext v
        rw [Submodule.mem_orthogonal, mem_modelSpace_iff]
        refine ⟨fun hv g ↦ hv (toeplitz (diskAutomorphismMultiplier 1 wμ) g) ⟨g, rfl⟩, ?_⟩
        rintro hv _ ⟨g, rfl⟩
        exact hv g
      rw [heq1, heq2, hKφ_eq, modelSpace_diskAutomorphismMultiplier_eq_span_reproducingKernel]
    have : CompleteSpace Rφ :=
      (isClosed_range_toeplitz_of_isInnerMultiplier hφ).completeSpace_coe
    have : CompleteSpace Rw :=
      (isClosed_range_toeplitz_of_isInnerMultiplier
        (isInnerMultiplier_diskAutomorphismMultiplier 1 wμ)).completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal Rφ, ← Submodule.orthogonal_orthogonal Rw, horth_eq]
  have hg1_mem : toeplitz φ (hardyBasis 0) ∈ Rw := by
    rw [← hran_eq]; exact ⟨hardyBasis 0, rfl⟩
  have hg2_mem : toeplitz (diskAutomorphismMultiplier 1 wμ) (hardyBasis 0) ∈ Rφ := by
    rw [hran_eq]; exact ⟨hardyBasis 0, rfl⟩
  obtain ⟨g1, hg1⟩ := hg1_mem
  obtain ⟨g2, hg2⟩ := hg2_mem
  change toeplitz (diskAutomorphismMultiplier 1 wμ) g1 = toeplitz φ (hardyBasis 0) at hg1
  change toeplitz φ g2 = toeplitz (diskAutomorphismMultiplier 1 wμ) (hardyBasis 0) at hg2
  have hg1_norm : ‖g1‖ = 1 := by
    have h1 := norm_toeplitz_apply_eq_of_isInnerMultiplier
      (isInnerMultiplier_diskAutomorphismMultiplier 1 wμ) g1
    rw [hg1, norm_toeplitz_apply_eq_of_isInnerMultiplier hφ, he0_norm] at h1
    exact h1.symm
  have hg2_norm : ‖g2‖ = 1 := by
    have h1 := norm_toeplitz_apply_eq_of_isInnerMultiplier hφ g2
    rw [hg2, norm_toeplitz_apply_eq_of_isInnerMultiplier
      (isInnerMultiplier_diskAutomorphismMultiplier 1 wμ), he0_norm] at h1
    exact h1.symm
  have hprod_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      g1.diskFunction z * g2.diskFunction z = 1 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz1' := congrArg (fun x : HardySpace ↦ x.diskFunction z) hg1
    have hz2' := congrArg (fun x : HardySpace ↦ x.diskFunction z) hg2
    rw [diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier 1 wμ).mem_hardyMultiplierAlgebra _ hz1,
      diskFunction_toeplitz_diskAutomorphismMultiplier 1 wμ hz] at hz1'
    rw [diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra _ hz1,
      diskFunction_toeplitz_diskAutomorphismMultiplier 1 wμ hz] at hz2'
    by_cases hzw : z = wμ.1
    · subst hzw
      have hcont_at : ContinuousAt (fun w : ℂ ↦ g1.diskFunction w * g2.diskFunction w) wμ.1 :=
        ((g1.analyticOnNhd_diskFunction wμ.1 wμ.2).mul
          (g2.analyticOnNhd_diskFunction wμ.1 wμ.2)).continuousAt
      have hev_eq : (fun w : ℂ ↦ g1.diskFunction w * g2.diskFunction w) =ᶠ[𝓝[≠] wμ.1]
          fun _ ↦ (1 : ℂ) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds wμ.2),
          self_mem_nhdsWithin] with w hw hww
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have hw_g1 := congrArg (fun x : HardySpace ↦ x.diskFunction w) hg1
        have hw_g2 := congrArg (fun x : HardySpace ↦ x.diskFunction w) hg2
        rw [diskFunction_toeplitz_apply
            (isInnerMultiplier_diskAutomorphismMultiplier 1 wμ).mem_hardyMultiplierAlgebra _
              hw1,
          diskFunction_toeplitz_diskAutomorphismMultiplier 1 wμ hw] at hw_g1
        rw [diskFunction_toeplitz_apply hφ.mem_hardyMultiplierAlgebra _ hw1,
          diskFunction_toeplitz_diskAutomorphismMultiplier 1 wμ hw] at hw_g2
        have hb_ne : diskAutomorphism 1 wμ w ≠ 0 := by
          rw [diskAutomorphism_def, Circle.coe_one, one_mul]
          exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hww))
            (one_sub_conj_a_mul_ne_zero wμ hw1.le)
        apply mul_left_cancel₀ hb_ne
        calc diskAutomorphism 1 wμ w * (g1.diskFunction w * g2.diskFunction w)
            = (diskAutomorphism 1 wμ w * g1.diskFunction w) * g2.diskFunction w := by ring
          _ = (toeplitz φ (hardyBasis 0)).diskFunction w * g2.diskFunction w := by rw [hw_g1]
          _ = diskAutomorphism 1 wμ w := hw_g2
          _ = diskAutomorphism 1 wμ w * 1 := (mul_one _).symm
      exact tendsto_nhds_unique hcont_at.continuousWithinAt
        (tendsto_const_nhds.congr' hev_eq.symm)
    · have hb_ne : diskAutomorphism 1 wμ z ≠ 0 := by
        rw [diskAutomorphism_def, Circle.coe_one, one_mul]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hzw))
          (one_sub_conj_a_mul_ne_zero wμ hz1.le)
      apply mul_left_cancel₀ hb_ne
      calc diskAutomorphism 1 wμ z * (g1.diskFunction z * g2.diskFunction z)
          = (diskAutomorphism 1 wμ z * g1.diskFunction z) * g2.diskFunction z := by ring
        _ = (toeplitz φ (hardyBasis 0)).diskFunction z * g2.diskFunction z := by rw [hz1']
        _ = diskAutomorphism 1 wμ z := hz2'
        _ = diskAutomorphism 1 wμ z * 1 := (mul_one _).symm
  have hg1_0_le : ‖g1.diskFunction 0‖ ≤ 1 := by
    rw [HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      ← hardyBasis_repr, HilbertBasis.repr_apply_apply]
    calc ‖⟪hardyBasis 0, g1⟫_ℂ‖ ≤ ‖hardyBasis 0‖ * ‖g1‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [he0_norm, hg1_norm, one_mul]
  have hg2_0_le : ‖g2.diskFunction 0‖ ≤ 1 := by
    rw [HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      ← hardyBasis_repr, HilbertBasis.repr_apply_apply]
    calc ‖⟪hardyBasis 0, g2⟫_ℂ‖ ≤ ‖hardyBasis 0‖ * ‖g2‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [he0_norm, hg2_norm, one_mul]
  have hprod0 := hprod_g 0 (mem_ball_self zero_lt_one)
  have hg1_0_norm : ‖g1.diskFunction 0‖ = 1 := by
    have hp : ‖g1.diskFunction 0‖ * ‖g2.diskFunction 0‖ = 1 := by
      rw [← norm_mul, hprod0, norm_one]
    nlinarith [norm_nonneg (g1.diskFunction 0), norm_nonneg (g2.diskFunction 0)]
  have hg1_const : g1 = g1.diskFunction 0 • hardyBasis 0 := by
    have hsplit := eq_smul_add_hardyShift g1
    have horth_e0 : ⟪g1.diskFunction 0 • hardyBasis 0,
        hardyShift (ContinuousLinearMap.adjoint hardyShift g1)⟫_ℂ = 0 := by
      rw [inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left,
        adjoint_hardyShift_hardyBasis_zero, inner_zero_left, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_e0
    rw [← hsplit, hg1_norm, norm_smul, hg1_0_norm, he0_norm, mul_one,
      norm_hardyShift_apply] at hpyth
    have hadj0 : ContinuousLinearMap.adjoint hardyShift g1 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [hadj0, ContinuousLinearMap.map_zero, add_zero] at hsplit
    exact hsplit
  refine ⟨⟨g1.diskFunction 0, mem_sphere_zero_iff_norm.mpr hg1_0_norm⟩, ?_⟩
  refine eq_of_eqOn_diskFunction_toeplitz hφ.mem_hardyMultiplierAlgebra
    (hardyMultiplierAlgebra.smul_mem
      (isInnerMultiplier_diskAutomorphismMultiplier 1 wμ).mem_hardyMultiplierAlgebra _)
    fun z _ ↦ ?_
  have htoe_eq : toeplitz φ (hardyBasis 0) =
      toeplitz ((g1.diskFunction 0) • diskAutomorphismMultiplier 1 wμ) (hardyBasis 0) := by
    rw [← hg1, map_smul, smul_apply, ← map_smul]
    exact congrArg (toeplitz (diskAutomorphismMultiplier 1 wμ)) hg1_const
  rw [htoe_eq]

private lemma false_of_linear_mul_toeplitz_eq_const
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (hKθ : modelSpace θ ≠ ⊥)
    {α β C₀ : ℂ} (hβ_ne : β ≠ 0) (hC₀_ne : C₀ ≠ 0)
    (hfac_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      (α * z - β) *
        (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction z = C₀) :
    False := by
  have hϑ₀ : IsInnerMultiplier (compDiskAutomorphismLinf u a θ) :=
    isInnerMultiplier_compDiskAutomorphismLinf u a hθ
  set f : HardySpace := toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)
  set g : HardySpace := α • hardyShift f - β • f
  have hg_eq : g = C₀ • hardyBasis 0 := by
    refine ext_diskFunction fun z hz ↦ ?_
    rw [HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
    by_cases hz0 : z = 0
    · subst hz0
      have hcont : ContinuousAt g.diskFunction 0 :=
        (g.analyticOnNhd_diskFunction 0 (mem_ball_self zero_lt_one)).continuousAt
      have hev : g.diskFunction =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ C₀ := by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
          (mem_ball_self zero_lt_one)), self_mem_nhdsWithin] with w hw hw0
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [HardySpace.diskFunction_sub _ _ hw1, HardySpace.diskFunction_smul,
          diskFunction_hardyShift _ hw1, HardySpace.diskFunction_smul, ← hfac_const w hw hw0]
        ring
      exact tendsto_nhds_unique hcont.continuousWithinAt (tendsto_const_nhds.congr' hev.symm)
    · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [HardySpace.diskFunction_sub _ _ hz1, HardySpace.diskFunction_smul,
        diskFunction_hardyShift _ hz1, HardySpace.diskFunction_smul, ← hfac_const z hz hz0]
      ring
  let U : HardySpace →ₗᵢ[ℂ] HardySpace :=
    { toLinearMap := (toeplitz (compDiskAutomorphismLinf u a θ)).toLinearMap
      norm_map' := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ₀ }
  have hSU (x : HardySpace) : hardyShift (U x) = U (hardyShift x) :=
    ext_diskFunction fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      change (hardyShift (toeplitz (compDiskAutomorphismLinf u a θ) x)).diskFunction z =
        (toeplitz (compDiskAutomorphismLinf u a θ) (hardyShift x)).diskFunction z
      rw [diskFunction_hardyShift _ hz1,
        diskFunction_toeplitz_apply hϑ₀.mem_hardyMultiplierAlgebra x hz1,
        diskFunction_toeplitz_apply hϑ₀.mem_hardyMultiplierAlgebra (hardyShift x) hz1,
        diskFunction_hardyShift _ hz1]
      ring
  have hfU : f = U (hardyBasis 0) := rfl
  have hSfU : hardyShift f = U (hardyBasis 1) := by rw [hfU, hSU, hardyShift_hardyBasis]
  have hSSfU : hardyShift (hardyShift f) = U (hardyBasis 2) := by
    rw [hSfU, hSU, hardyShift_hardyBasis]
  have hb01 : ⟪(hardyBasis 0 : HardySpace), hardyBasis 1⟫_ℂ = 0 :=
    hardyBasis.orthonormal.2 (by decide)
  have hb12 : ⟪(hardyBasis 1 : HardySpace), hardyBasis 2⟫_ℂ = 0 :=
    hardyBasis.orthonormal.2 (by decide)
  have hb02 : ⟪(hardyBasis 0 : HardySpace), hardyBasis 2⟫_ℂ = 0 :=
    hardyBasis.orthonormal.2 (by decide)
  have hb11 : ⟪(hardyBasis 1 : HardySpace), hardyBasis 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hardyBasis.orthonormal.1 1]; simp
  have hα_zero : α = 0 := by
    have hinner1 : ⟪g, hardyShift g⟫_ℂ = 0 := by
      rw [hg_eq, map_smul, hardyShift_hardyBasis, inner_smul_left, inner_smul_right,
        hb01, mul_zero, mul_zero]
    have hinner2 : ⟪g, hardyShift g⟫_ℂ = -(starRingEnd ℂ α * β) := by
      change ⟪α • hardyShift f - β • f, hardyShift (α • hardyShift f - β • f)⟫_ℂ = _
      rw [map_sub, map_smul, map_smul, hSSfU, hSfU, hfU,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        U.inner_map_map, U.inner_map_map, U.inner_map_map, U.inner_map_map,
        hb12, hb11, hb02, hb01]
      ring
    have hconj0 : starRingEnd ℂ α = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp (hinner2.symm.trans hinner1))).resolve_right hβ_ne
    simpa using congrArg (starRingEnd ℂ) hconj0
  have hg_zero : -β • f = C₀ • hardyBasis 0 := by
    change α • hardyShift f - β • f = C₀ • hardyBasis 0 at hg_eq
    rwa [hα_zero, zero_smul, zero_sub, ← neg_smul] at hg_eq
  have hcomp_const : compDiskAutomorphismLinf u a θ = algebraMap ℂ LinfT (-β⁻¹ * C₀) := by
    refine eq_of_eqOn_diskFunction_toeplitz hϑ₀.mem_hardyMultiplierAlgebra
      (Subalgebra.algebraMap_mem hardyMultiplierAlgebra _) fun z _ ↦ ?_
    have hf_eq : f = (-β⁻¹ * C₀) • hardyBasis 0 := by
      calc f = (-β⁻¹) • (-β • f) := by
            rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hβ_ne, one_smul]
        _ = (-β⁻¹ * C₀) • hardyBasis 0 := by rw [hg_zero, smul_smul]
    change f.diskFunction z = _
    rw [hf_eq, toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply]
  have hKcomp_bot : modelSpace (compDiskAutomorphismLinf u a θ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hinner := (mem_modelSpace_iff _ x).mp hx x
    rw [hcomp_const, toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left] at hinner
    have hc_ne : starRingEnd ℂ (-β⁻¹ * C₀) ≠ 0 := by
      intro h00
      have h00' := congrArg (starRingEnd ℂ) h00
      rw [starRingEnd_self_apply, map_zero] at h00'
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hβ_ne)) hC₀_ne h00'
    exact Submodule.mem_bot ℂ |>.mpr
      (inner_self_eq_zero.mp ((mul_eq_zero.mp hinner).resolve_left hc_ne))
  apply hKθ
  rw [eq_bot_iff]
  intro y hy
  have hmap := map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ
  rw [hKcomp_bot, Submodule.map_bot] at hmap
  have hy0 : diskAutomorphismCompositionEquiv u a y ∈ (⊥ : Submodule ℂ HardySpace) := by
    rw [← hmap]; exact ⟨y, hy, rfl⟩
  exact Submodule.mem_bot ℂ |>.mpr
    ((diskAutomorphismCompositionEquiv u a).injective
      ((Submodule.mem_bot ℂ |>.mp hy0).trans (map_zero _).symm))

private lemma contradiction_of_blaschke_complementaryQuotient
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (ha0 : a.1 ≠ 0)
    {θ ϑ φ : LinfT} (hθ : IsInnerMultiplier θ) (hKθ : modelSpace θ ≠ ⊥)
    (h0 : (toeplitz θ (hardyBasis 0)).diskFunction 0 ≠ 0)
    (hϑ : IsInnerMultiplier ϑ) (hφ : IsInnerMultiplier φ)
    (hΘ_fac : fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ = ϑ * φ)
    (wμ : Metric.ball (0 : ℂ) 1) (γ : Circle)
    (hφ_γ : φ = (γ : ℂ) • diskAutomorphismMultiplier 1 wμ)
    {c_q : ℂ} (hc_q_ne : c_q ≠ 0)
    (hc_q : c_q • complementaryQuotient u a hθ = toeplitz ϑ (HardySpace.reproducingKernel wμ)) :
    False := by
  have hϑ₀ : IsInnerMultiplier (compDiskAutomorphismLinf u a θ) :=
    isInnerMultiplier_compDiskAutomorphismLinf u a hθ
  have hshift_q := hardyShift_sub_smul_complementaryQuotient u a hθ
  have hq_form : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - starRingEnd ℂ wμ.1 * z) * (complementaryQuotient u a hθ).diskFunction z =
        c_q⁻¹ * (toeplitz ϑ (hardyBasis 0)).diskFunction z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden : 1 - starRingEnd ℂ wμ.1 * z ≠ 0 := one_sub_conj_a_mul_ne_zero wμ hz1.le
    have hq_z := congrArg (fun x : HardySpace ↦ x.diskFunction z) hc_q
    rw [HardySpace.diskFunction_smul,
      diskFunction_toeplitz_apply hϑ.mem_hardyMultiplierAlgebra _ hz1,
      HardySpace.diskFunction_reproducingKernel wμ hz1] at hq_z
    apply mul_left_cancel₀ hc_q_ne
    calc c_q * ((1 - starRingEnd ℂ wμ.1 * z) * (complementaryQuotient u a hθ).diskFunction z)
        = (1 - starRingEnd ℂ wμ.1 * z) *
            (c_q * (complementaryQuotient u a hθ).diskFunction z) := by ring
      _ = (1 - starRingEnd ℂ wμ.1 * z) *
            ((toeplitz ϑ (hardyBasis 0)).diskFunction z *
              (1 - starRingEnd ℂ wμ.1 * z)⁻¹) := by rw [hq_z]
      _ = (toeplitz ϑ (hardyBasis 0)).diskFunction z *
            ((1 - starRingEnd ℂ wμ.1 * z) * (1 - starRingEnd ℂ wμ.1 * z)⁻¹) := by ring
      _ = (toeplitz ϑ (hardyBasis 0)).diskFunction z := by
          rw [mul_inv_cancel₀ hden, mul_one]
      _ = (c_q * c_q⁻¹) * (toeplitz ϑ (hardyBasis 0)).diskFunction z := by
          rw [mul_inv_cancel₀ hc_q_ne, one_mul]
      _ = c_q * (c_q⁻¹ * (toeplitz ϑ (hardyBasis 0)).diskFunction z) := by ring
  have hlin_id : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (z - a.1) * c_q⁻¹ * (z * (toeplitz (compDiskAutomorphismLinf u a θ)
          (hardyBasis 0)).diskFunction z) =
        (γ : ℂ) * (wμ.1 - z) *
          (z * (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction z -
            a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden : 1 - starRingEnd ℂ wμ.1 * z ≠ 0 := one_sub_conj_a_mul_ne_zero wμ hz1.le
    have hsz := congrArg (fun x : HardySpace ↦ x.diskFunction z) hshift_q
    rw [HardySpace.diskFunction_sub _ _ hz1, diskFunction_hardyShift _ hz1,
      HardySpace.diskFunction_smul, HardySpace.diskFunction_sub _ _ hz1,
      ← toeplitz_comp_of_analytic (fourierLp (T := 1) ∞ 1) (compDiskAutomorphismLinf u a θ)
        ((mem_hardyMultiplierAlgebra_iff _).mp hϑ₀.mem_hardyMultiplierAlgebra),
      ContinuousLinearMap.comp_apply, ← hardyShift_def, diskFunction_hardyShift _ hz1,
      HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero,
      mul_one] at hsz
    have hΘz : z * (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction z =
        (toeplitz ϑ (hardyBasis 0)).diskFunction z *
          ((γ : ℂ) * ((wμ.1 - z) / (1 - starRingEnd ℂ wμ.1 * z))) := by
      have hf := congrArg (fun m : LinfT ↦ (toeplitz m (hardyBasis 0)).diskFunction z) hΘ_fac
      rw [← toeplitz_comp_of_analytic (fourierLp (T := 1) ∞ 1) (compDiskAutomorphismLinf u a θ)
          ((mem_hardyMultiplierAlgebra_iff _).mp hϑ₀.mem_hardyMultiplierAlgebra),
        ContinuousLinearMap.comp_apply, ← hardyShift_def, diskFunction_hardyShift _ hz1,
        ← toeplitz_comp_of_analytic ϑ φ
          ((mem_hardyMultiplierAlgebra_iff _).mp hφ.mem_hardyMultiplierAlgebra),
        ContinuousLinearMap.comp_apply,
        diskFunction_toeplitz_apply hϑ.mem_hardyMultiplierAlgebra _ hz1,
        hφ_γ, map_smul, smul_apply, HardySpace.diskFunction_smul,
        diskFunction_toeplitz_diskAutomorphismMultiplier 1 wμ hz,
        diskAutomorphism_def, Circle.coe_one, one_mul] at hf
      exact hf
    calc (z - a.1) * c_q⁻¹ *
            (z * (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction z)
        = (z - a.1) * (c_q⁻¹ * (toeplitz ϑ (hardyBasis 0)).diskFunction z) *
            ((γ : ℂ) * ((wμ.1 - z) / (1 - starRingEnd ℂ wμ.1 * z))) := by rw [hΘz]; ring
      _ = (z - a.1) *
            ((1 - starRingEnd ℂ wμ.1 * z) * (complementaryQuotient u a hθ).diskFunction z) *
            ((γ : ℂ) * ((wμ.1 - z) / (1 - starRingEnd ℂ wμ.1 * z))) := by rw [hq_form z hz]
      _ = (γ : ℂ) *
            ((1 - starRingEnd ℂ wμ.1 * z) * ((wμ.1 - z) / (1 - starRingEnd ℂ wμ.1 * z))) *
            (z * (complementaryQuotient u a hθ).diskFunction z -
              a.1 * (complementaryQuotient u a hθ).diskFunction z) := by ring
      _ = (γ : ℂ) * (wμ.1 - z) *
            (z * (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction z -
              a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) := by
            rw [mul_div_cancel₀ _ hden, hsz]
  have hγ_ne : (γ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, Circle.norm_coe]; exact one_ne_zero
  have hwμ_zero : wμ.1 = 0 := by
    have h0_id := hlin_id 0 (mem_ball_self zero_lt_one)
    rw [zero_mul, mul_zero, sub_zero, zero_sub, mul_neg] at h0_id
    have haθ_ne : a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0 ≠ 0 := mul_ne_zero ha0 h0
    have hprod0 : (γ : ℂ) * wμ.1 * (a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0) = 0 :=
      neg_eq_zero.mp h0_id.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right haθ_ne)).resolve_left hγ_ne
  refine false_of_linear_mul_toeplitz_eq_const u a hθ hKθ
    (α := c_q⁻¹ + (γ : ℂ)) (β := a.1 * c_q⁻¹)
    (C₀ := (γ : ℂ) * a.1 * (toeplitz θ (hardyBasis 0)).diskFunction 0)
    (mul_ne_zero ha0 (inv_ne_zero hc_q_ne))
    (mul_ne_zero (mul_ne_zero hγ_ne ha0) h0)
    fun z hz hz0 ↦ ?_
  have hid := hlin_id z hz
  rw [hwμ_zero, zero_sub] at hid
  apply mul_left_cancel₀ hz0
  linear_combination hid

/-- Sharp characterization of when $C_\psi(K_\theta)$ fails to be a model space in the
$\theta(0) \neq 0$ regime: $C_\psi(K_\theta) \neq K_\vartheta$ for every inner multiplier
$\vartheta$ if and only if $a \neq 0$ and $K_\theta \neq \bot$. -/
theorem forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (h0 : (toeplitz θ (hardyBasis 0)).diskFunction 0 ≠ 0) :
    (∀ ϑ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier ϑ →
        (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap ≠ modelSpace ϑ) ↔
      a.1 ≠ 0 ∧ modelSpace θ ≠ ⊥ := by
  constructor
  · intro hne
    refine ⟨fun ha0 ↦ ?_, fun hbot ↦ ?_⟩
    · apply hne (compDiskAutomorphismLinf u a θ)
        (isInnerMultiplier_compDiskAutomorphismLinf u a hθ)
      rw [map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ, ha0, map_zero,
        zero_smul, sub_zero, show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
        toeplitz_algebraMap, one_smul]
      exact Submodule.map_id _
    · apply hne 1 isInnerMultiplier_one
      rw [hbot, Submodule.map_bot, modelSpace_one]
  · rintro ⟨ha0, hKθ⟩ ϑ hϑ heq
    have hϑ₀ : IsInnerMultiplier (compDiskAutomorphismLinf u a θ) :=
      isInnerMultiplier_compDiskAutomorphismLinf u a hθ
    have hΘ : IsInnerMultiplier (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) :=
      isInnerMultiplier_fourierLp_one.mul hϑ₀
    have hlt := (map_diskAutomorphismCompositionEquiv_modelSpace_eq_and_lt u a hθ).2
    have hle : modelSpace ϑ ≤
        modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) := by
      rw [← heq]; exact hlt.le
    obtain ⟨φ, hφ, hΘ_fac⟩ := exists_innerMultiplier_mul_eq_of_modelSpace_le hΘ hϑ hle
    have hmul_K : modelSpace (fourierLp (T := 1) ∞ 1 * compDiskAutomorphismLinf u a θ) =
        modelSpace ϑ ⊔ (modelSpace φ).map (toeplitz ϑ : HardySpace →ₗ[ℂ] HardySpace) := by
      rw [hΘ_fac]
      exact modelSpace_mul hϑ hφ
    have horth_K := orthogonal_modelSpace_map_toeplitz ϑ φ
    have horth_K_iff := (Submodule.isOrtho_iff_inner_eq.mp horth_K)
    have hspan_eq : (modelSpace φ).map (toeplitz ϑ : HardySpace →ₗ[ℂ] HardySpace) =
        Submodule.span ℂ {complementaryQuotient u a hθ} := by
      have hprop := (inf_orthogonal_map_modelSpace_eq_span_and_map_modelSpace u a hθ).1
      rw [heq] at hprop
      rw [← hprop]
      refine le_antisymm (le_inf ?_ ?_) ?_
      · rw [hmul_K]; exact le_sup_right
      · intro y hy
        rw [Submodule.mem_orthogonal]
        intro x hx
        exact horth_K_iff x hx y hy
      · rintro x ⟨hxΘ, hx_orth⟩
        rw [hmul_K] at hxΘ
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxΘ
        have hz_orth : z ∈ (modelSpace ϑ)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro w hw
          exact horth_K_iff w hw z hz
        have hy_orth : y ∈ (modelSpace ϑ)ᗮ := by
          have := (modelSpace ϑ)ᗮ.sub_mem hx_orth hz_orth
          rwa [add_sub_cancel_right] at this
        have hy0 : y = 0 :=
          inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hy_orth y hy)
        rwa [hy0, zero_add]
    have hKφ_ne : modelSpace φ ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.map_bot] at hspan_eq
      have hq_bot : complementaryQuotient u a hθ ∈ (⊥ : Submodule ℂ HardySpace) := by
        rw [hspan_eq]; exact Submodule.mem_span_singleton_self _
      exact complementaryQuotient_ne_zero u a hθ (Submodule.mem_bot ℂ |>.mp hq_bot)
    obtain ⟨k0, hk0_mem, hk0_ne⟩ : ∃ k ∈ modelSpace φ, k ≠ 0 := by
      by_contra hall; push Not at hall; apply hKφ_ne; rw [eq_bot_iff]
      exact fun x hx ↦ Submodule.mem_bot ℂ |>.mpr (hall x hx)
    have hdim1 : ∀ x ∈ modelSpace φ, ∃ c : ℂ, x = c • k0 := by
      have hk0_span : toeplitz ϑ k0 ∈ Submodule.span ℂ {complementaryQuotient u a hθ} := by
        rw [← hspan_eq]; exact ⟨k0, hk0_mem, rfl⟩
      obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp hk0_span
      change c0 • complementaryQuotient u a hθ = toeplitz ϑ k0 at hc0
      have hc0_ne : c0 ≠ 0 := by
        intro h0c
        rw [h0c, zero_smul] at hc0
        have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ k0
        rw [← hc0, norm_zero] at hnorm
        exact hk0_ne (norm_eq_zero.mp hnorm.symm)
      intro x hx
      have hx_span : toeplitz ϑ x ∈ Submodule.span ℂ {complementaryQuotient u a hθ} := by
        rw [← hspan_eq]; exact ⟨x, hx, rfl⟩
      obtain ⟨cx, hcx⟩ := Submodule.mem_span_singleton.mp hx_span
      change cx • complementaryQuotient u a hθ = toeplitz ϑ x at hcx
      refine ⟨cx * c0⁻¹, ?_⟩
      apply (isometry_toeplitz_of_isInnerMultiplier hϑ).injective
      rw [map_smul, ← hc0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0_ne, mul_one, hcx]
    obtain ⟨wμ, hk_w_mem, hKφ_eq⟩ :=
      exists_reproducingKernel_of_dim_one_modelSpace hφ hk0_mem hk0_ne hdim1
    obtain ⟨γ, hφ_γ⟩ := eq_smul_diskAutomorphismMultiplier_of_modelSpace_eq_span hφ wμ hKφ_eq
    have hkw_span : toeplitz ϑ (HardySpace.reproducingKernel wμ) ∈
        Submodule.span ℂ {complementaryQuotient u a hθ} := by
      rw [← hspan_eq]
      exact ⟨HardySpace.reproducingKernel wμ, hk_w_mem, rfl⟩
    obtain ⟨c_q, hc_q⟩ := Submodule.mem_span_singleton.mp hkw_span
    change c_q • complementaryQuotient u a hθ =
      toeplitz ϑ (HardySpace.reproducingKernel wμ) at hc_q
    have hc_q_ne : c_q ≠ 0 := by
      intro h0c
      rw [h0c, zero_smul] at hc_q
      have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hϑ
        (HardySpace.reproducingKernel wμ)
      rw [← hc_q, norm_zero] at hnorm
      exact HardySpace.reproducingKernel_ne_zero wμ (norm_eq_zero.mp hnorm.symm)
    exact contradiction_of_blaschke_complementaryQuotient u a ha0 hθ hKθ h0 hϑ hφ hΘ_fac wμ γ
      hφ_γ hc_q_ne hc_q

/-- Counterexample showing that for $a = 0$ (a rotation $\psi_{u, 0}(z) = -u z$),
$C_\psi(K_\theta) = K_{\theta \circ \psi}$ is always a model space even when
$\theta(0) \neq 0$. -/
theorem map_modelSpace_eq_modelSpace_at_center_zero_counterexample
    (u : Circle) (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (modelSpace θ).map
        (diskAutomorphismCompositionEquiv u ⟨0, mem_ball_self zero_lt_one⟩).toLinearMap =
      modelSpace (compDiskAutomorphismLinf u ⟨0, mem_ball_self zero_lt_one⟩ θ) := by
  have hψ : diskAutomorphismMultiplier u ⟨0, mem_ball_self zero_lt_one⟩ =
      (-(u : ℂ)) • fourierLp (T := 1) ∞ 1 := by
    refine eq_of_eqOn_diskFunction_toeplitz
      (isInnerMultiplier_diskAutomorphismMultiplier u _).mem_hardyMultiplierAlgebra
      (hardyMultiplierAlgebra.smul_mem
        ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) _) fun z hz ↦ ?_
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier u _ hz, diskAutomorphism_def,
      map_smul, smul_apply, HardySpace.diskFunction_smul, ← hardyShift_def,
      diskFunction_hardyShift _ (mem_ball_zero_iff.mp hz), HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one]
    simp [div_eq_mul_inv]
  rw [map_diskAutomorphismCompositionEquiv_modelSpace, hψ, mul_assoc, smul_mul_assoc,
    fourierLp_mul_fourierLp, add_neg_cancel, fourierLp_zero_eq_one, mul_smul_comm, mul_one,
    map_smul]
  have hu0 : -(u : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (by rw [← norm_ne_zero_iff, Circle.norm_coe]; exact one_ne_zero)
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply,
    smul_eq_zero, hu0, false_or]
  exact (mem_modelSpace_iff_toeplitz_star_eq_zero _ f).symm

/-- Counterexample showing that for a unimodular constant inner multiplier
$\theta = \gamma \cdot 1$, $C_\psi(K_\theta) = \bot = K_1$ is always a model space even when
$\theta(0) = \gamma \neq 0$ and $a \neq 0$. -/
theorem map_modelSpace_one_eq_modelSpace_one_counterexample
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (γ : Circle) :
    (modelSpace ((γ : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))).map
        (diskAutomorphismCompositionEquiv u a).toLinearMap =
      modelSpace (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  rw [modelSpace_const_circle, Submodule.map_bot, modelSpace_one]

/-- Explicit involutive Blaschke-factor example for $b(z) = \psi_{1, a}(z) =
(a - z)/(1 - \bar{a} z)$ with $a \in B(0, 1) \setminus \{0\}$:
1. $K_b = \mathbb{C} \cdot k_a$,
2. $C_b(K_b) = (1 - \bar{a} z) K_z = \ker T_{b / z^2}$,
3. $C_b(K_b)$ is not a model space,
4. $K_{z^2} \sqcap (C_b(K_b))^\perp = \mathbb{C} \cdot (z + a)$. -/
theorem example_involutive_blaschke
    (a : Metric.ball (0 : ℂ) 1) (ha : a.1 ≠ 0) :
    let b := diskAutomorphismMultiplier 1 a
    let Cb := (diskAutomorphismCompositionEquiv 1 a).toLinearMap
    modelSpace b = Submodule.span ℂ {HardySpace.reproducingKernel a} ∧
    (modelSpace b).map Cb =
      (modelSpace (fourierLp (T := 1) ∞ 1)).map
        (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)).toLinearMap ∧
    (modelSpace b).map Cb = (toeplitz (b * fourierLp (T := 1) ∞ (-2))).ker ∧
    (∀ ϑ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier ϑ → (modelSpace b).map Cb ≠ modelSpace ϑ) ∧
    modelSpace (fourierLp (T := 1) ∞ 2) ⊓ ((modelSpace b).map Cb)ᗮ =
      Submodule.span ℂ {hardyBasis 1 + a.1 • hardyBasis 0} := by
  dsimp only
  have hb : IsInnerMultiplier (diskAutomorphismMultiplier 1 a) :=
    isInnerMultiplier_diskAutomorphismMultiplier 1 a
  have hcomp_b : compDiskAutomorphismLinf 1 a (diskAutomorphismMultiplier 1 a) =
      fourierLp (T := 1) ∞ 1 := by
    refine eq_of_eqOn_diskFunction_toeplitz
      (compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra 1 a hb.mem_hardyMultiplierAlgebra)
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) fun z hz ↦ ?_
    rw [diskFunction_toeplitz_compDiskAutomorphismLinf 1 a hb.mem_hardyMultiplierAlgebra hz,
      diskFunction_toeplitz_diskAutomorphismMultiplier 1 a (mapsTo_ball_diskAutomorphism 1 a hz),
      ← hardyShift_def, diskFunction_hardyShift _ (mem_ball_zero_iff.mp hz),
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
    have hinv : diskAutomorphism 1 a z = diskAutomorphismInv 1 a z := by
      rw [diskAutomorphism_def, diskAutomorphismInv_def, Circle.coe_one, map_one, one_mul,
        one_mul]
    rw [hinv, diskAutomorphism_comp_inv 1 a (mem_ball_zero_iff.mp hz).le]
  have hKb_ne : modelSpace (diskAutomorphismMultiplier 1 a) ≠ ⊥ := by
    rw [modelSpace_diskAutomorphismMultiplier_eq_span_reproducingKernel]
    intro hbot
    have hk_mem : HardySpace.reproducingKernel a ∈ (⊥ : Submodule ℂ HardySpace) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    exact HardySpace.reproducingKernel_ne_zero a (Submodule.mem_bot ℂ |>.mp hk_mem)
  have hb0 : (toeplitz (diskAutomorphismMultiplier 1 a) (hardyBasis 0)).diskFunction 0 ≠ 0 := by
    rw [diskFunction_toeplitz_diskAutomorphismMultiplier 1 a (mem_ball_self zero_lt_one),
      diskAutomorphism_apply_zero, Circle.coe_one, one_mul]
    exact ha
  refine ⟨modelSpace_diskAutomorphismMultiplier_eq_span_reproducingKernel 1 a, ?_, ?_, ?_, ?_⟩
  · have h := (map_diskAutomorphismCompositionEquiv_modelSpace_eq_and_lt 1 a hb).1
    rwa [hcomp_b] at h
  · rw [map_diskAutomorphismCompositionEquiv_modelSpace 1 a (diskAutomorphismMultiplier 1 a),
      hcomp_b, star_fourierLp, mul_comm (fourierLp (T := 1) ∞ (-1)) _, mul_assoc,
      fourierLp_mul_fourierLp, show (-1 : ℤ) + -1 = -2 by rfl]
  · exact (forall_map_modelSpace_ne_iff_of_diskFunction_zero_ne_zero 1 a hb hb0).mpr ⟨ha, hKb_ne⟩
  · have hprop := (inf_orthogonal_map_modelSpace_eq_span_and_map_modelSpace 1 a hb).1
    rw [hcomp_b, fourierLp_mul_fourierLp, show (1 : ℤ) + 1 = 2 by rfl] at hprop
    rw [hprop]
    congr 1
    apply congrArg singleton
    refine ext_diskFunction fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hshift := congrArg (fun f : HardySpace ↦ f.diskFunction z)
      (hardyShift_sub_smul_complementaryQuotient 1 a hb)
    rw [HardySpace.diskFunction_sub _ _ hz1, diskFunction_hardyShift _ hz1,
      HardySpace.diskFunction_smul, hcomp_b, fourierLp_mul_fourierLp,
      show (1 : ℤ) + 1 = 2 by rfl] at hshift
    rw [HardySpace.diskFunction_sub _ _ hz1,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← hardyShift_pow,
      diskFunction_hardyShift_pow 2 _ hz1, HardySpace.diskFunction_hardyBasis, pow_zero,
      mul_one, HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero,
      mul_one,
      diskFunction_toeplitz_diskAutomorphismMultiplier 1 a (mem_ball_self zero_lt_one),
      diskAutomorphism_apply_zero, Circle.coe_one, one_mul] at hshift
    rw [HardySpace.diskFunction_add _ _ hz1, HardySpace.diskFunction_hardyBasis, pow_one,
      HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
    rcases ne_or_eq z a.1 with hza | rfl
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hza)
      linear_combination hshift
    · have hcont1 :
          ContinuousAt (fun w : ℂ ↦ (complementaryQuotient 1 a hb).diskFunction w) a.1 :=
        ((complementaryQuotient 1 a hb).analyticOnNhd_diskFunction a.1 a.2).continuousAt
      have hcont2 : ContinuousAt (fun w : ℂ ↦ w + a.1) a.1 :=
        (continuous_id.add continuous_const).continuousAt
      have hev_eq : (fun w : ℂ ↦ (complementaryQuotient 1 a hb).diskFunction w) =ᶠ[𝓝[≠] a.1]
          fun w ↦ w + a.1 := by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds a.2),
          self_mem_nhdsWithin] with w hw hwa
        have hsw := congrArg (fun f : HardySpace ↦ f.diskFunction w)
          (hardyShift_sub_smul_complementaryQuotient 1 a hb)
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [HardySpace.diskFunction_sub _ _ hw1, diskFunction_hardyShift _ hw1,
          HardySpace.diskFunction_smul, hcomp_b, fourierLp_mul_fourierLp,
          show (1 : ℤ) + 1 = 2 by rfl] at hsw
        rw [HardySpace.diskFunction_sub _ _ hw1,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← hardyShift_pow,
          diskFunction_hardyShift_pow 2 _ hw1, HardySpace.diskFunction_hardyBasis, pow_zero,
          mul_one, HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero,
          mul_one,
          diskFunction_toeplitz_diskAutomorphismMultiplier 1 a (mem_ball_self zero_lt_one),
          diskAutomorphism_apply_zero, Circle.coe_one, one_mul] at hsw
        apply mul_left_cancel₀ (sub_ne_zero.mpr hwa)
        linear_combination hsw
      exact tendsto_nhds_unique hcont1.continuousWithinAt
        (hcont2.continuousWithinAt.congr' hev_eq.symm)

end Papers.arxiv_2309_08306
