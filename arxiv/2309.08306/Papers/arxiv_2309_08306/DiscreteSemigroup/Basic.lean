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

public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Basic
public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.WeightedComposition

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Automorphism Composition Operators, Toeplitz Kernels, and Model Spaces on $H^2(\mathbb{D})$

This module formalizes the foundational operator identities of Subsection 2.1 of Y. Liang and
J. R. Partington, *Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 167–194), under standard Lean axioms.

For Möbius disc automorphisms $\psi_{u, a}(z) = u(a - z)/(1 - \bar{a} z)$ on $B(0, 1)$, we prove
the shift intertwining identity $C_\psi T_z C_\psi^{-1} = C_\psi T_z C_{\psi^{-1}} = T_\psi$,
characterize the range of $T_\psi$ and near $T_\psi^{-1}$-invariance, establish
$C_\psi(\ker T_F) = \ker T_{(F \circ \psi)\psi / z}$ for every $F \in L^\infty(\mathbb{T})$,
and deduce the unitary weighted-composition equivalence
$\sqrt{\psi'} C_\psi : K_\theta \simeq K_{\theta \circ \psi}$ together with
$C_\psi(K_\theta) = \ker T_{(\bar{\theta} \circ \psi)\psi / z} = (1 - \bar{a} z)
K_{\theta \circ \psi}$.

## Main declarations

- **Automorphism composition operator, range, adjoint near invariance, and shift intertwining**:
  - `Papers.arxiv_2309_08306.diskAutomorphismCompositionEquiv`,
    `Papers.arxiv_2309_08306.diskAutomorphismCompositionEquiv_def`,
    `Papers.arxiv_2309_08306.diskFunction_diskAutomorphismCompositionEquiv`,
    `Papers.arxiv_2309_08306.diskFunction_diskAutomorphismCompositionEquiv_symm`,
    `Papers.arxiv_2309_08306.diskAutomorphismInvCenter`,
    `Papers.arxiv_2309_08306.diskAutomorphismInvCenter_def`,
    `Papers.arxiv_2309_08306.coe_diskAutomorphismInvCenter`,
    `Papers.arxiv_2309_08306.diskAutomorphismCompositionEquiv_symm_eq`,
    `Papers.arxiv_2309_08306.compositionOp_toeplitz_fourierLp_one_inv_eq`:
    bounded invertible composition operator $C_\psi$ on `TauCeti.HardySpace`, inverse
    automorphism parameterization, and
    $C_\psi T_z C_\psi^{-1} = C_\psi T_z C_{\psi^{-1}} = T_\psi$.
  - `Papers.arxiv_2309_08306.mem_range_toeplitz_diskAutomorphismMultiplier_iff`,
    `Papers.arxiv_2309_08306.isNearlyInvariant_toeplitz_diskAutomorphismMultiplier_iff_adjoint`:
    vanishing-at-$a$ range characterization and equivalence between preimage and adjoint
    formulations of near $T_\psi^{-1}$-invariance.
- **Toeplitz-kernel and model-space images under disc automorphisms**:
  - `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_ker_toeplitz`,
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace`:
    $C_\psi(\ker T_F) = \ker T_{(F \circ \psi)\psi / z}$ and specialization to $K_\theta$.
  - `Papers.arxiv_2309_08306.deriv_diskAutomorphism`,
    `Papers.arxiv_2309_08306.exists_sqrtDeriv_modelSpace_linearIsometryEquiv`,
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub`,
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace_eq_inv_sqrtDeriv`:
    unitary $\sqrt{\psi'} C_\psi : K_\theta \simeq K_{\theta \circ \psi}$ and
    $C_\psi(K_\theta) = (1 - \bar{a} z) K_{\theta \circ \psi}$.

## Source correspondence

- `main.tex`, Subsection 2.1 (lines 167–194):
  - Near $T^{-1}$-invariance (line 100) and `\label{unitary1}` (Eq. 2.1, line 169):
    `Papers.arxiv_2309_08306.diskAutomorphismCompositionEquiv`,
    `Papers.arxiv_2309_08306.diskAutomorphismInvCenter`,
    `Papers.arxiv_2309_08306.diskAutomorphismCompositionEquiv_symm_eq`,
    `Papers.arxiv_2309_08306.compositionOp_toeplitz_fourierLp_one_inv_eq`,
    `Papers.arxiv_2309_08306.mem_range_toeplitz_diskAutomorphismMultiplier_iff`,
    `Papers.arxiv_2309_08306.isNearlyInvariant_toeplitz_diskAutomorphismMultiplier_iff_adjoint`.
  - `\label{thm FG}` (Theorem 2.1, line 171):
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_ker_toeplitz`.
  - `\label{cor model case}` (Corollary 2.2, line 185):
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace`.
  - `\label{unitary}` (Theorem 2.3, line 188):
    `Papers.arxiv_2309_08306.deriv_diskAutomorphism`,
    `Papers.arxiv_2309_08306.exists_sqrtDeriv_modelSpace_linearIsometryEquiv`.
  - `\label{cor equal}` (Corollary 2.4, line 190) and `\label{CbK}` (Eq. 2.2, line 194):
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub`,
    `Papers.arxiv_2309_08306.map_diskAutomorphismCompositionEquiv_modelSpace_eq_inv_sqrtDeriv`.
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

private lemma qmp_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    QuasiMeasurePreserving (diskAutomorphismBoundary u a) μT μT :=
  QuasiMeasurePreserving.of_map_le_smul
    (continuous_diskAutomorphismBoundary u a).measurable
    (map_haar_diskAutomorphismBoundary_le u a)

private lemma one_sub_conj_a_mul_ne_zero (a : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a.1 * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz (mem_ball_zero_iff.mp a.2)

private lemma one_sub_norm_a_sq_pos (a : Metric.ball (0 : ℂ) 1) :
    0 < 1 - ‖a.1‖ ^ 2 := by
  have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
  nlinarith [norm_nonneg a.1]

private lemma adjoint_toeplitz_comp_toeplitz_of_isInnerMultiplier {φ : LinfT}
    (hφ : IsInnerMultiplier φ) (g : HardySpace) :
    ContinuousLinearMap.adjoint (toeplitz φ) (toeplitz φ g) = g := by
  let U : HardySpace →ₗᵢ[ℂ] HardySpace :=
    { toLinearMap := (toeplitz φ).toLinearMap
      norm_map' := norm_toeplitz_apply_eq_of_isInnerMultiplier hφ }
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_map x g

/-! ### Automorphism composition operator, range, adjoint near invariance, and shift intertwining
-/

/-- The bounded invertible composition operator $C_{\psi_{u, a}} : H^2(\mathbb{D}) \simeq
H^2(\mathbb{D})$ induced by a disc automorphism $\psi_{u, a}(z) = u(a - z)/(1 - \bar{a} z)$, with
inverse $C_{\psi_{u, a}^{-1}}$. -/
def diskAutomorphismCompositionEquiv (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    HardySpace ≃L[ℂ] HardySpace :=
  ContinuousLinearEquiv.equivOfInverse
    (HardySpace.compositionOp (diskAutomorphism u a)
      (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a))
    (HardySpace.compositionOp (diskAutomorphismInv u a)
      (differentiableOn_diskAutomorphismInv u a) (mapsTo_ball_diskAutomorphismInv u a))
    (fun x ↦ by
      rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
      intro z hz
      rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
        HardySpace.diskFunction_compositionOp _ _ _ hz,
        HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphismInv u a hz),
        diskAutomorphism_comp_inv u a (mem_ball_zero_iff.mp hz).le, sub_self])
    (fun x ↦ by
      rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
      intro z hz
      rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
        HardySpace.diskFunction_compositionOp _ _ _ hz,
        HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphism u a hz),
        diskAutomorphismInv_comp u a (mem_ball_zero_iff.mp hz).le, sub_self])

/-- Explicit formula for `Papers.arxiv_2309_08306.diskAutomorphismCompositionEquiv`. -/
theorem diskAutomorphismCompositionEquiv_def (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    diskAutomorphismCompositionEquiv u a =
      ContinuousLinearEquiv.equivOfInverse
        (HardySpace.compositionOp (diskAutomorphism u a)
          (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a))
        (HardySpace.compositionOp (diskAutomorphismInv u a)
          (differentiableOn_diskAutomorphismInv u a) (mapsTo_ball_diskAutomorphismInv u a))
        (fun x ↦ by
          rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
          intro z hz
          rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
            HardySpace.diskFunction_compositionOp _ _ _ hz,
            HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphismInv u a hz),
            diskAutomorphism_comp_inv u a (mem_ball_zero_iff.mp hz).le, sub_self])
        (fun x ↦ by
          rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
          intro z hz
          rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
            HardySpace.diskFunction_compositionOp _ _ _ hz,
            HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphism u a hz),
            diskAutomorphismInv_comp u a (mem_ball_zero_iff.mp hz).le, sub_self]) :=
  (rfl)

/-- Pointwise disk-function evaluation $(C_\psi f)(z) = f(\psi(z))$ on $B(0, 1)$. -/
@[simp, grind =]
theorem diskFunction_diskAutomorphismCompositionEquiv
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (f : HardySpace)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskAutomorphismCompositionEquiv u a f).diskFunction z =
      f.diskFunction (diskAutomorphism u a z) :=
  HardySpace.diskFunction_compositionOp (differentiableOn_diskAutomorphism u a)
    (mapsTo_ball_diskAutomorphism u a) f hz

/-- Pointwise disk-function evaluation $(C_\psi^{-1} f)(z) = f(\psi^{-1}(z))$ on $B(0, 1)$. -/
@[simp, grind =]
theorem diskFunction_diskAutomorphismCompositionEquiv_symm
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (f : HardySpace)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((diskAutomorphismCompositionEquiv u a).symm f).diskFunction z =
      f.diskFunction (diskAutomorphismInv u a z) :=
  HardySpace.diskFunction_compositionOp (differentiableOn_diskAutomorphismInv u a)
    (mapsTo_ball_diskAutomorphismInv u a) f hz

/-- The zero $u a \in B(0, 1)$ of the inverse disc automorphism $\psi_{u, a}^{-1} =
\psi_{u^{-1}, u a}$. -/
def diskAutomorphismInvCenter (u : Circle) (a : Metric.ball (0 : ℂ) 1) : Metric.ball (0 : ℂ) 1 :=
  ⟨(u : ℂ) * a.1, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp a.2⟩

/-- Explicit subtype formula for `Papers.arxiv_2309_08306.diskAutomorphismInvCenter`. -/
theorem diskAutomorphismInvCenter_def (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    diskAutomorphismInvCenter u a =
      ⟨(u : ℂ) * a.1, by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
        exact mem_ball_zero_iff.mp a.2⟩ :=
  (rfl)

/-- Coercion of `Papers.arxiv_2309_08306.diskAutomorphismInvCenter` to `ℂ`. -/
@[simp, grind =]
theorem coe_diskAutomorphismInvCenter (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (diskAutomorphismInvCenter u a : ℂ) = (u : ℂ) * a.1 :=
  (rfl)

private lemma diskAutomorphism_inv_params_eq (u : Circle) (a : Metric.ball (0 : ℂ) 1) (z : ℂ) :
    diskAutomorphism u⁻¹ (diskAutomorphismInvCenter u a) z = diskAutomorphismInv u a z := by
  rw [diskAutomorphism_def, diskAutomorphismInv_def, coe_diskAutomorphismInvCenter,
    Circle.coe_inv_eq_conj, map_mul]
  have hu1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]; norm_num
  calc starRingEnd ℂ (u : ℂ) * (((u : ℂ) * a.1 - z) /
          (1 - starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.1 * z))
      = (starRingEnd ℂ (u : ℂ) * ((u : ℂ) * a.1 - z)) /
          (1 - starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.1 * z) := by ring
    _ = (a.1 - starRingEnd ℂ (u : ℂ) * z) /
          (1 - starRingEnd ℂ a.1 * (starRingEnd ℂ (u : ℂ) * z)) := by
          congr 1
          · linear_combination a.1 * hu1
          · ring

/-- The inverse of `diskAutomorphismCompositionEquiv u a` is the composition operator induced by
$\psi_{u, a}^{-1} = \psi_{u^{-1}, u a}$. -/
theorem diskAutomorphismCompositionEquiv_symm_eq (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (diskAutomorphismCompositionEquiv u a).symm =
      diskAutomorphismCompositionEquiv u⁻¹ (diskAutomorphismInvCenter u a) :=
  DFunLike.ext _ _ fun f ↦ ext_diskFunction fun z hz ↦ by
    rw [diskFunction_diskAutomorphismCompositionEquiv_symm u a f hz,
      diskFunction_diskAutomorphismCompositionEquiv _ _ f hz, diskAutomorphism_inv_params_eq]

/-- Similarity of $T_z$ and $T_\psi$ via $C_\psi$:
$C_\psi T_z C_\psi^{-1} = C_\psi T_z C_{\psi^{-1}} = T_\psi$ on `TauCeti.HardySpace`. -/
theorem compositionOp_toeplitz_fourierLp_one_inv_eq (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (diskAutomorphismCompositionEquiv u a : HardySpace →L[ℂ] HardySpace) ∘L
        toeplitz (fourierLp (T := 1) ∞ 1) ∘L
        ((diskAutomorphismCompositionEquiv u a).symm : HardySpace →L[ℂ] HardySpace) =
      (diskAutomorphismCompositionEquiv u a : HardySpace →L[ℂ] HardySpace) ∘L
        toeplitz (fourierLp (T := 1) ∞ 1) ∘L
        (diskAutomorphismCompositionEquiv u⁻¹ (diskAutomorphismInvCenter u a) :
          HardySpace →L[ℂ] HardySpace) ∧
    (diskAutomorphismCompositionEquiv u a : HardySpace →L[ℂ] HardySpace) ∘L
        toeplitz (fourierLp (T := 1) ∞ 1) ∘L
        ((diskAutomorphismCompositionEquiv u a).symm : HardySpace →L[ℂ] HardySpace) =
      toeplitz (diskAutomorphismMultiplier u a) := by
  refine ⟨by rw [diskAutomorphismCompositionEquiv_symm_eq], ?_⟩
  ext1 f
  refine ext_diskFunction fun z hz ↦ ?_
  have hψz : diskAutomorphism u a z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_diskAutomorphism u a hz
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    diskFunction_diskAutomorphismCompositionEquiv u a _ hz, ← hardyShift_def,
    diskFunction_hardyShift _ (mem_ball_zero_iff.mp hψz),
    diskFunction_diskAutomorphismCompositionEquiv_symm u a f hψz,
    diskAutomorphismInv_comp u a (mem_ball_zero_iff.mp hz).le,
    diskFunction_toeplitz_apply
      (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra f
      (mem_ball_zero_iff.mp hz),
    diskFunction_toeplitz_diskAutomorphismMultiplier u a hz]

/-- A function $f \in H^2(\mathbb{D})$ belongs to the range of $T_{\psi_{u, a}}$ if and only if
its analytic disk function vanishes at $a$. -/
theorem mem_range_toeplitz_diskAutomorphismMultiplier_iff
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    f ∈ (toeplitz (diskAutomorphismMultiplier u a)).range ↔ f.diskFunction a.1 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    change (toeplitz (diskAutomorphismMultiplier u a) g).diskFunction a.1 = 0
    rw [diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra g
        (mem_ball_zero_iff.mp a.2),
      diskFunction_toeplitz_diskAutomorphismMultiplier u a a.2, diskAutomorphism_apply_center,
      zero_mul]
  · intro hfa
    set f₀ : HardySpace := (diskAutomorphismCompositionEquiv u a).symm f
    have hf₀ : f₀.diskFunction 0 = 0 := by
      rw [diskFunction_diskAutomorphismCompositionEquiv_symm u a f (mem_ball_self zero_lt_one)]
      have h0 : diskAutomorphismInv u a 0 = a.1 := by simp [diskAutomorphismInv_def]
      rwa [h0]
    obtain ⟨h, hh⟩ := (mem_range_hardyShift_iff f₀).mpr hf₀
    change hardyShift h = f₀ at hh
    refine ⟨diskAutomorphismCompositionEquiv u a h, ?_⟩
    have hconj := DFunLike.congr_fun (compositionOp_toeplitz_fourierLp_one_inv_eq u a).2
      (diskAutomorphismCompositionEquiv u a h)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ← hardyShift_def, hh] at hconj
    change toeplitz (diskAutomorphismMultiplier u a) (diskAutomorphismCompositionEquiv u a h) = f
    rw [← hconj]
    exact ContinuousLinearEquiv.apply_symm_apply (diskAutomorphismCompositionEquiv u a) f

/-- Equivalence between the preimage formulation (`∀ g, T_ψ g ∈ M → g ∈ M`) and the
zero-dividing adjoint formulation (`∀ f ∈ M, f(a) = 0 → T_ψ^\dagger f ∈ M`) of near
$T_\psi^{-1}$-invariance. -/
theorem isNearlyInvariant_toeplitz_diskAutomorphismMultiplier_iff_adjoint
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (M : Submodule ℂ HardySpace) :
    IsNearlyInvariant (toeplitz (diskAutomorphismMultiplier u a)) M ↔
      ∀ f ∈ M, f.diskFunction a.1 = 0 →
        ContinuousLinearMap.adjoint (toeplitz (diskAutomorphismMultiplier u a)) f ∈ M := by
  have hin := isInnerMultiplier_diskAutomorphismMultiplier u a
  rw [isNearlyInvariant_iff]
  constructor
  · intro hM f hf hfa
    obtain ⟨g, hg⟩ := (mem_range_toeplitz_diskAutomorphismMultiplier_iff u a f).mpr hfa
    change toeplitz (diskAutomorphismMultiplier u a) g = f at hg
    rw [← hg, adjoint_toeplitz_comp_toeplitz_of_isInnerMultiplier hin]
    exact hM g (hg ▸ hf)
  · intro hM g hg
    have hga : (toeplitz (diskAutomorphismMultiplier u a) g).diskFunction a.1 = 0 :=
      (mem_range_toeplitz_diskAutomorphismMultiplier_iff u a _).mp ⟨g, rfl⟩
    have hadj := hM _ hg hga
    rwa [adjoint_toeplitz_comp_toeplitz_of_isInnerMultiplier hin] at hadj

/-! ### Automorphism images of Toeplitz kernels and model spaces -/

private lemma diskFunction_toeplitz_aut_pow (u : Circle) (a : Metric.ball (0 : ℂ) 1) (n : ℕ)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz ((diskAutomorphismMultiplier u a) ^ n) (hardyBasis 0)).diskFunction w =
      diskAutomorphism u a w ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap]
    simp
  | succ m ih =>
    have hm_alg : (diskAutomorphismMultiplier u a) ^ m ∈ hardyMultiplierAlgebra :=
      pow_mem (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra m
    rw [pow_succ', pow_succ',
      ← toeplitz_comp_of_analytic (diskAutomorphismMultiplier u a)
        ((diskAutomorphismMultiplier u a) ^ m) ((mem_hardyMultiplierAlgebra_iff _).mp hm_alg),
      ContinuousLinearMap.comp_apply,
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra _
        (mem_ball_zero_iff.mp hw),
      diskFunction_toeplitz_diskAutomorphismMultiplier u a hw, ih]

private lemma coeFn_diskAutomorphismCompositionEquiv_ae
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ((diskAutomorphismCompositionEquiv u a f : HardySpace) : L2T) =ᵐ[μT]
      fun t ↦ (f : L2T) (diskAutomorphismBoundary u a t) := by
  let e2 : L2T →L[ℂ] L2T :=
    Lp.compOfMapLeSmul ℂ
      (continuous_diskAutomorphismBoundary u a).measurable ENNReal.ofReal_ne_top
      (map_haar_diskAutomorphismBoundary_le u a)
  have hbasis (n : ℕ) : e2 (hardyBasis n : L2T) =
      ((diskAutomorphismCompositionEquiv u a (hardyBasis n) : HardySpace) : L2T) := by
    have hpow : (diskAutomorphismMultiplier u a) ^ n ∈ hardyMultiplierAlgebra :=
      pow_mem (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra n
    have hcomp_eq : diskAutomorphismCompositionEquiv u a (hardyBasis n) =
        toeplitz ((diskAutomorphismMultiplier u a) ^ n) (hardyBasis 0) :=
      ext_diskFunction fun w hw ↦ by
        rw [diskFunction_diskAutomorphismCompositionEquiv u a _ hw,
          HardySpace.diskFunction_hardyBasis, diskFunction_toeplitz_aut_pow u a n hw]
    rw [hcomp_eq]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        (continuous_diskAutomorphismBoundary u a).measurable ENNReal.ofReal_ne_top
        (map_haar_diskAutomorphismBoundary_le u a) (hardyBasis n : L2T),
      (qmp_diskAutomorphismBoundary u a).ae_eq_comp (coeFn_fourierLp (T := 1) 2 (n : ℤ)),
      coe_toeplitz_hardyBasis_zero_ae hpow,
      Lp.coeFn_pow (diskAutomorphismMultiplier u a) n,
      coeFn_diskAutomorphismMultiplier_ae u a] with t h1 h2 h3 h4 h5
    rw [h1, h3, h4, Pi.pow_apply, h5]
    change ((hardyBasis n : L2T) (diskAutomorphismBoundary u a t)) = _
    have hfn : ((hardyBasis n : L2T) (diskAutomorphismBoundary u a t)) =
        fourier (T := 1) (n : ℤ) (diskAutomorphismBoundary u a t) := by
      rw [coe_hardyBasis, coe_fourierBasis]; exact h2
    rw [hfn, fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow,
      toCircle_diskAutomorphismBoundary]
  have heq : ∀ x : HardySpace,
      e2 (x : L2T) = ((diskAutomorphismCompositionEquiv u a x : HardySpace) : L2T) := by
    refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
      (fun y hy ↦ ?_)
      (isClosed_eq (e2.continuous.comp continuous_subtype_val)
        (continuous_subtype_val.comp (diskAutomorphismCompositionEquiv u a).continuous))
    induction hy using Submodule.span_induction with
    | mem _ hz => obtain ⟨n, rfl⟩ := hz; exact hbasis n
    | zero => simp
    | add _ _ _ _ hx hy => rw [Submodule.coe_add, map_add, map_add, Submodule.coe_add, hx, hy]
    | smul c _ _ hx => rw [Submodule.coe_smul, map_smul, map_smul, Submodule.coe_smul, hx]
  rw [← heq f]
  exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    (continuous_diskAutomorphismBoundary u a).measurable ENNReal.ofReal_ne_top
    (map_haar_diskAutomorphismBoundary_le u a) (f : L2T)

private lemma map_diskAutomorphismCompositionEquiv_ker_toeplitz_le
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (F : LinfT) :
    ((toeplitz F).ker).map (diskAutomorphismCompositionEquiv u a).toLinearMap ≤
      (toeplitz (compDiskAutomorphismLinf u a F * diskAutomorphismMultiplier u a *
        fourierLp (T := 1) ∞ (-1))).ker := by
  rintro _ ⟨f, hf, rfl⟩
  set G : LinfT := compDiskAutomorphismLinf u a F * diskAutomorphismMultiplier u a *
    fourierLp (T := 1) ∞ (-1)
  change toeplitz F f = 0 at hf
  change toeplitz G (diskAutomorphismCompositionEquiv u a f) = 0
  rw [toeplitz_apply_eq_zero_iff] at hf ⊢
  obtain ⟨h, hh⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace (F • (f : L2T))).mp hf
  refine (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mpr
    ⟨diskAutomorphismCompositionEquiv u a h, Lp.ext ?_⟩
  have hFh_ae : ∀ᵐ s ∂μT, F s * (f : L2T) s =
      fourier (T := 1) (-1) s * starRingEnd ℂ ((h : L2T) s) := by
    have hcongr := congrArg (fun v : L2T ↦ (v : UnitAddCircle → ℂ)) hh
    filter_upwards [Lp.coeFn_lpSMul (r := 2) F (f : L2T),
      Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ (-1)) (star (h : L2T)),
      coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_star (h : L2T)] with s h1 h2 h3 h4
    have hs := congrFun hcongr s
    rwa [h1, h2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, h3, h4,
      Pi.star_apply, RCLike.star_def] at hs
  filter_upwards [Lp.coeFn_lpSMul (r := 2) G
      ((diskAutomorphismCompositionEquiv u a f : HardySpace) : L2T),
    Lp.coeFn_mul (compDiskAutomorphismLinf u a F * diskAutomorphismMultiplier u a)
      (fourierLp (T := 1) ∞ (-1)),
    Lp.coeFn_mul (compDiskAutomorphismLinf u a F) (diskAutomorphismMultiplier u a),
    coeFn_compDiskAutomorphismLinf_ae u a F, coeFn_diskAutomorphismMultiplier_ae u a,
    coeFn_fourierLp (T := 1) ∞ (-1), coeFn_diskAutomorphismCompositionEquiv_ae u a f,
    coeFn_diskAutomorphismCompositionEquiv_ae u a h, (qmp_diskAutomorphismBoundary u a).ae hFh_ae,
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ (-1))
      (star ((diskAutomorphismCompositionEquiv u a h : HardySpace) : L2T)),
    Lp.coeFn_star ((diskAutomorphismCompositionEquiv u a h : HardySpace) : L2T)]
    with t hG1 hG2 hG3 hF hψ hm1 hCf hCh hpull hR1 hR2
  rw [hG1, hR1, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hG2, Pi.mul_apply,
    hG3, Pi.mul_apply, hF, hψ, hm1, hCf, hR2, Pi.star_apply, RCLike.star_def, hCh]
  have hfour_pull : fourier (T := 1) (-1) (diskAutomorphismBoundary u a t) =
      starRingEnd ℂ (diskAutomorphism u a (toC t)) := by
    rw [fourier_apply, neg_one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
      toCircle_diskAutomorphismBoundary]
  have hunit :
      starRingEnd ℂ (diskAutomorphism u a (toC t)) * diskAutomorphism u a (toC t) = 1 := by
    rw [Complex.conj_mul', norm_diskAutomorphism_of_norm_eq_one u a (Circle.norm_coe _)]
    norm_num
  calc F (diskAutomorphismBoundary u a t) * diskAutomorphism u a (toC t) *
          fourier (T := 1) (-1) t * (f : L2T) (diskAutomorphismBoundary u a t)
      = (F (diskAutomorphismBoundary u a t) * (f : L2T) (diskAutomorphismBoundary u a t)) *
          diskAutomorphism u a (toC t) * fourier (T := 1) (-1) t := by ring
    _ = (starRingEnd ℂ (diskAutomorphism u a (toC t)) * diskAutomorphism u a (toC t)) *
          (fourier (T := 1) (-1) t *
            starRingEnd ℂ ((h : L2T) (diskAutomorphismBoundary u a t))) := by
          rw [hpull, hfour_pull]; ring
    _ = fourier (T := 1) (-1) t *
          starRingEnd ℂ ((h : L2T) (diskAutomorphismBoundary u a t)) := by
          rw [hunit, one_mul]

/-- The image of any Toeplitz kernel $\ker T_F$ ($F \in L^\infty(\mathbb{T})$) under the
composition operator $C_\psi$ of a disc automorphism $\psi = \psi_{u, a}$ is the Toeplitz kernel
$\ker T_G$ with symbol $G = (F \circ \psi)\,\psi / z$. -/
theorem map_diskAutomorphismCompositionEquiv_ker_toeplitz
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ((toeplitz F).ker).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (toeplitz (compDiskAutomorphismLinf u a F * diskAutomorphismMultiplier u a *
        fourierLp (T := 1) ∞ (-1))).ker := by
  set G : LinfT := compDiskAutomorphismLinf u a F * diskAutomorphismMultiplier u a *
    fourierLp (T := 1) ∞ (-1)
  refine le_antisymm (map_diskAutomorphismCompositionEquiv_ker_toeplitz_le u a F) ?_
  set u' : Circle := u⁻¹
  set a' : Metric.ball (0 : ℂ) 1 := diskAutomorphismInvCenter u a
  have hbd_eq : diskAutomorphismBoundary u' a' = diskAutomorphismBoundaryInv u a := by
    funext t
    apply (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
    apply Subtype.ext
    rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      toCircle_diskAutomorphismBoundary, toCircle_diskAutomorphismBoundaryInv,
      diskAutomorphism_inv_params_eq]
  have hH_eq : compDiskAutomorphismLinf u' a' G * diskAutomorphismMultiplier u' a' *
      fourierLp (T := 1) ∞ (-1) = F := by
    have hG_ae : (G : UnitAddCircle → ℂ) =ᵐ[μT] fun s ↦
        F (diskAutomorphismBoundary u a s) * diskAutomorphism u a (toC s) *
          fourier (T := 1) (-1) s := by
      filter_upwards [Lp.coeFn_mul
          (compDiskAutomorphismLinf u a F * diskAutomorphismMultiplier u a)
          (fourierLp (T := 1) ∞ (-1)),
        Lp.coeFn_mul (compDiskAutomorphismLinf u a F) (diskAutomorphismMultiplier u a),
        coeFn_compDiskAutomorphismLinf_ae u a F, coeFn_diskAutomorphismMultiplier_ae u a,
        coeFn_fourierLp (T := 1) ∞ (-1)] with s h1 h2 h3 h4 h5
      rw [h1, Pi.mul_apply, h2, Pi.mul_apply, h3, h4, h5]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_mul (compDiskAutomorphismLinf u' a' G *
          diskAutomorphismMultiplier u' a') (fourierLp (T := 1) ∞ (-1)),
      Lp.coeFn_mul (compDiskAutomorphismLinf u' a' G) (diskAutomorphismMultiplier u' a'),
      coeFn_compDiskAutomorphismLinf_ae u' a' G,
      (qmp_diskAutomorphismBoundary u' a').ae_eq_comp hG_ae,
      coeFn_diskAutomorphismMultiplier_ae u' a', coeFn_fourierLp (T := 1) ∞ (-1)]
      with t h1 h2 h3 h4 h5 h6
    have h4' : G (diskAutomorphismBoundary u' a' t) =
        F (diskAutomorphismBoundary u a (diskAutomorphismBoundary u' a' t)) *
          diskAutomorphism u a (toC (diskAutomorphismBoundary u' a' t)) *
          fourier (T := 1) (-1) (diskAutomorphismBoundary u' a' t) := h4
    rw [h1, Pi.mul_apply, h2, Pi.mul_apply, h3, h4', h5, h6, hbd_eq,
      rightInverse_diskAutomorphismBoundary u a t]
    dsimp only [toC]
    rw [toCircle_diskAutomorphismBoundaryInv, diskAutomorphism_inv_params_eq,
      diskAutomorphism_comp_inv u a (Circle.norm_coe _).le,
      fourier_apply, neg_one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
      toCircle_diskAutomorphismBoundaryInv, fourier_apply, neg_one_zsmul,
      AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    have hinv_unit : starRingEnd ℂ (diskAutomorphismInv u a (AddCircle.toCircle t : ℂ)) *
        diskAutomorphismInv u a (AddCircle.toCircle t : ℂ) = 1 := by
      rw [Complex.conj_mul', norm_diskAutomorphismInv_of_norm_eq_one u a (Circle.norm_coe _)]
      norm_num
    have ht_unit : (AddCircle.toCircle t : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    calc F t * (AddCircle.toCircle t : ℂ) *
            starRingEnd ℂ (diskAutomorphismInv u a (AddCircle.toCircle t : ℂ)) *
            diskAutomorphismInv u a (AddCircle.toCircle t : ℂ) *
            starRingEnd ℂ (AddCircle.toCircle t : ℂ)
        = F t * (starRingEnd ℂ (diskAutomorphismInv u a (AddCircle.toCircle t : ℂ)) *
            diskAutomorphismInv u a (AddCircle.toCircle t : ℂ)) *
            ((AddCircle.toCircle t : ℂ) * starRingEnd ℂ (AddCircle.toCircle t : ℂ)) := by ring
      _ = F t := by rw [hinv_unit, ht_unit, mul_one, mul_one]
  intro g hg
  have hg' : diskAutomorphismCompositionEquiv u' a' g ∈ (toeplitz F).ker := by
    rw [← hH_eq]
    exact map_diskAutomorphismCompositionEquiv_ker_toeplitz_le u' a' G ⟨g, hg, rfl⟩
  refine ⟨diskAutomorphismCompositionEquiv u' a' g, hg', ?_⟩
  change diskAutomorphismCompositionEquiv u a (diskAutomorphismCompositionEquiv u' a' g) = g
  rw [← diskAutomorphismCompositionEquiv_symm_eq]
  exact ContinuousLinearEquiv.apply_symm_apply _ g

/-- For any disc automorphism $\psi = \psi_{u, a}$ and any $\theta \in L^\infty(\mathbb{T})$,
$C_\psi(K_\theta) = \ker T_{(\bar{\theta} \circ \psi)\,\psi / z}$. -/
theorem map_diskAutomorphismCompositionEquiv_modelSpace
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (toeplitz (star (compDiskAutomorphismLinf u a θ) * diskAutomorphismMultiplier u a *
        fourierLp (T := 1) ∞ (-1))).ker := by
  have hker : modelSpace θ = (toeplitz (star θ)).ker := by
    ext f; exact mem_modelSpace_iff_toeplitz_star_eq_zero θ f
  rw [hker, map_diskAutomorphismCompositionEquiv_ker_toeplitz, compDiskAutomorphismLinf_star]

/-- Complex derivative of $\psi_{u, a}(z) = u(a - z)/(1 - \bar{a} z)$ on $B(0, 1)$. -/
theorem deriv_diskAutomorphism (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (diskAutomorphism u a) z =
      -(u : ℂ) * (((1 - ‖a.1‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a.1 * z) ^ 2) := by
  have hden : 1 - starRingEnd ℂ a.1 * z ≠ 0 :=
    one_sub_conj_a_mul_ne_zero a (mem_ball_zero_iff.mp hz).le
  have hnum_hd : HasDerivAt (fun w : ℂ ↦ a.1 - w) (0 - 1) z :=
    (hasDerivAt_const z a.1).sub (hasDerivAt_id z)
  have hden_hd : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a.1 * w)
      (0 - starRingEnd ℂ a.1 * 1) z :=
    (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (starRingEnd ℂ a.1))
  have hquot : HasDerivAt (diskAutomorphism u a)
      ((u : ℂ) * (((0 - 1) * (1 - starRingEnd ℂ a.1 * z) -
        (a.1 - z) * (0 - starRingEnd ℂ a.1 * 1)) / (1 - starRingEnd ℂ a.1 * z) ^ 2)) z := by
    refine ((hnum_hd.div hden_hd hden).const_mul (u : ℂ)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun w ↦ diskAutomorphism_def u a w
  rw [hquot.deriv]
  have hsq : starRingEnd ℂ a.1 * a.1 = 1 - ((1 - ‖a.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [neg_mul, ← mul_neg, ← neg_div]
  congr 1
  rw [div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 2 hden)]
  linear_combination ((1 - starRingEnd ℂ a.1 * z) ^ 2) * hsq

private lemma exists_circle_sq_eq_neg (u : Circle) :
    ∃ μ : Circle, (μ : ℂ) ^ 2 = -(u : ℂ) := by
  let t : ℝ := Complex.arg (-(u : ℂ)) / 2
  refine ⟨Circle.exp t, ?_⟩
  rw [Circle.coe_exp, sq, ← Complex.exp_add]
  have harg : (t : ℂ) * Complex.I + (t : ℂ) * Complex.I =
      (Complex.arg (-(u : ℂ)) : ℂ) * Complex.I := by
    dsimp only [t]; push_cast; ring
  rw [harg]
  have hn := Complex.norm_mul_exp_arg_mul_I (-(u : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at hn
  exact hn

/-- For any inner multiplier $\theta$ and any disc automorphism $\psi = \psi_{u, a}$, there exists
a holomorphic nonvanishing square-root branch $s$ of $\psi'$ on $B(0, 1)$ such that
$f \mapsto s \cdot (C_\psi f)$ defines a unitary equivalence from $K_\theta$ onto
$K_{\theta \circ \psi}$. -/
theorem exists_sqrtDeriv_modelSpace_linearIsometryEquiv
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    ∃ (s : ℂ → ℂ)
      (U : modelSpace θ ≃ₗᵢ[ℂ] modelSpace (compDiskAutomorphismLinf u a θ)),
      DifferentiableOn ℂ s (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, s z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = deriv (diskAutomorphism u a) z) ∧
      ∀ (f : modelSpace θ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        ((U f : modelSpace (compDiskAutomorphismLinf u a θ)) : HardySpace).diskFunction z =
          s z * (diskAutomorphismCompositionEquiv u a (f : HardySpace)).diskFunction z := by
  obtain ⟨μ, hμ⟩ := exists_circle_sq_eq_neg u
  set c : ℂ := (μ : ℂ)
  have hc_norm : ‖c‖ = 1 := Circle.norm_coe μ
  let s : ℂ → ℂ := fun z ↦ c * ((Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.1 * z))
  let scaleEquiv : modelSpace (compDiskAutomorphismLinf u a θ) ≃ₗᵢ[ℂ]
      modelSpace (compDiskAutomorphismLinf u a θ) :=
    { toLinearEquiv :=
        { toFun := fun g ↦ c • g
          invFun := fun g ↦ starRingEnd ℂ c • g
          map_add' := fun x y ↦ smul_add c x y
          map_smul' := fun r x ↦ smul_comm c r x
          left_inv := fun g ↦ by
            dsimp only; rw [smul_smul, Complex.conj_mul', hc_norm]; norm_num
          right_inv := fun g ↦ by
            dsimp only; rw [smul_smul, Complex.mul_conj', hc_norm]; norm_num }
      norm_map' := fun g ↦ by
        change ‖c • g‖ = ‖g‖
        rw [norm_smul, hc_norm, one_mul] }
  refine ⟨s, (weightedCompositionModelSpaceEquiv u a hθ).trans scaleEquiv, ?_, ?_, ?_, ?_⟩
  · refine (differentiableOn_const _).mul ((differentiableOn_const _).div ?_ ?_)
    · exact (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
    · exact fun z hz ↦ one_sub_conj_a_mul_ne_zero a (mem_ball_zero_iff.mp hz).le
  · intro z hz
    refine mul_ne_zero (by rw [← norm_ne_zero_iff, hc_norm]; exact one_ne_zero)
      (div_ne_zero ?_ (one_sub_conj_a_mul_ne_zero a (mem_ball_zero_iff.mp hz).le))
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'
  · intro z hz
    rw [deriv_diskAutomorphism u a hz]
    dsimp only [s]
    rw [mul_pow, hμ, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (one_sub_norm_a_sq_pos a).le]
  · intro f z hz
    change (c • ((weightedCompositionModelSpaceEquiv u a hθ f :
      modelSpace (compDiskAutomorphismLinf u a θ)) : HardySpace)).diskFunction z = _
    rw [HardySpace.diskFunction_smul, coe_weightedCompositionModelSpaceEquiv_apply,
      diskFunction_weightedCompositionOp u a _ hz,
      diskFunction_diskAutomorphismCompositionEquiv u a _ hz, mul_assoc]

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

private lemma compositionOp_eq_one_sub_conj_smul_weightedCompositionOp
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    diskAutomorphismCompositionEquiv u a f =
      (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ •
        toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)
          (weightedCompositionOp u a f) := by
  have hwf : weightedCompositionOp u a f =
      toeplitz (weightMultiplier a) (diskAutomorphismCompositionEquiv u a f) :=
    ext_diskFunction fun z hz ↦ by
      rw [diskFunction_weightedCompositionOp u a f hz,
        diskFunction_toeplitz_apply (weightMultiplier_mem_hardyMultiplierAlgebra a) _
          (mem_ball_zero_iff.mp hz),
        diskFunction_toeplitz_weightMultiplier a hz,
        diskFunction_diskAutomorphismCompositionEquiv u a f hz]
  rw [hwf, one_sub_comp_toeplitz_weightMultiplier]

/-- For any inner multiplier $\theta$ and any disc automorphism $\psi = \psi_{u, a}$,
$C_\psi(K_\theta) = (1 - \bar{a} z) K_{\theta \circ \psi}$. -/
theorem map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (modelSpace (compDiskAutomorphismLinf u a θ)).map
        (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)).toLinearMap := by
  have hsqrt : (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'
  ext g
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨f, hf, rfl⟩
    let h := weightedCompositionModelSpaceEquiv u a hθ ⟨f, hf⟩
    refine ⟨(Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ • (h : HardySpace), Submodule.smul_mem _ _ h.2, ?_⟩
    change toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1) _ =
      diskAutomorphismCompositionEquiv u a f
    rw [map_smul, coe_weightedCompositionModelSpaceEquiv_apply,
      ← compositionOp_eq_one_sub_conj_smul_weightedCompositionOp]
  · rintro ⟨w, hw, rfl⟩
    let w₀ : modelSpace (compDiskAutomorphismLinf u a θ) :=
      ⟨(Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) • w, Submodule.smul_mem _ _ hw⟩
    let f := (weightedCompositionModelSpaceEquiv u a hθ).symm w₀
    refine ⟨(f : HardySpace), f.2, ?_⟩
    change diskAutomorphismCompositionEquiv u a (f : HardySpace) = _
    rw [compositionOp_eq_one_sub_conj_smul_weightedCompositionOp u a (f : HardySpace),
      ← coe_weightedCompositionModelSpaceEquiv_apply u a hθ f,
      LinearIsometryEquiv.apply_symm_apply]
    change (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ)⁻¹ •
      toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)
        ((Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) • w) = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]

/-- For any inner multiplier $\theta$, any disc automorphism $\psi = \psi_{u, a}$, and any
$\mu \in \mathrm{Circle}$ satisfying $\mu^2 = -u$, the image $C_\psi(K_\theta)$ equals both
$\ker T_{(\bar{\theta} \circ \psi)\,\psi / z}$ and the image of $K_{\theta \circ \psi}$ under
multiplication by $1 / \sqrt{\psi'}(z) = \frac{1 - \bar{a} z}{\mu \sqrt{1 - |a|^2}}$. -/
theorem map_diskAutomorphismCompositionEquiv_modelSpace_eq_inv_sqrtDeriv
    (u μ : Circle) (a : Metric.ball (0 : ℂ) 1) (hμ : (μ : ℂ) ^ 2 = -(u : ℂ))
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((μ : ℂ) * ((Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.1 * z))) ^ 2 =
        deriv (diskAutomorphism u a) z) ∧
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (toeplitz (star (compDiskAutomorphismLinf u a θ) * diskAutomorphismMultiplier u a *
        fourierLp (T := 1) ∞ (-1))).ker ∧
    (modelSpace θ).map (diskAutomorphismCompositionEquiv u a).toLinearMap =
      (modelSpace (compDiskAutomorphismLinf u a θ)).map
        (((μ : ℂ) * (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ))⁻¹ •
          (toeplitz (1 - starRingEnd ℂ a.1 • fourierLp (T := 1) ∞ 1)).toLinearMap) := by
  refine ⟨fun z hz ↦ ?_, map_diskAutomorphismCompositionEquiv_modelSpace u a θ, ?_⟩
  · rw [deriv_diskAutomorphism u a hz, mul_pow, hμ, div_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (one_sub_norm_a_sq_pos a).le]
  · rw [map_diskAutomorphismCompositionEquiv_modelSpace_eq_one_sub u a hθ]
    set c : ℂ := ((μ : ℂ) * (Real.sqrt (1 - ‖a.1‖ ^ 2) : ℂ))⁻¹
    have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero
      (by rw [← norm_ne_zero_iff, Circle.norm_coe]; exact one_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_a_sq_pos a)).ne'))
    ext g
    simp only [Submodule.mem_map, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨w, hw, hg⟩ ↦ ⟨c⁻¹ • w, Submodule.smul_mem _ _ hw,
        by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hg]⟩,
      fun ⟨w, hw, hg⟩ ↦ ⟨c • w, Submodule.smul_mem _ _ hw, by rw [map_smul, hg]⟩⟩

end Papers.arxiv_2309_08306
