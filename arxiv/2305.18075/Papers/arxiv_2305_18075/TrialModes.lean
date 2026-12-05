module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Lotoreichik, "Improved inequalities between Dirichlet and Neumann eigenvalues of the
biharmonic operator", arXiv:2305.18075v1, https://arxiv.org/abs/2305.18075, published in Proc. Amer.
Math. Soc. (2024), https://doi.org/10.1090/proc/16749. Original paper copyright (c) 2023 Vladimir
Lotoreichik (arXiv preprint, 2023; published in Proc. Amer. Math. Soc., 2024), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2305_18075/README.md. -/

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2305_18075.H2Space
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2305_18075.BorsukUlamOrtho
import Papers.arxiv_2305_18075.UniqueContinuation

/-!
# General Sine and Cosine Trial Modes and Quadratic-Form Estimates

This module formalizes the general plane-wave trial-subspace construction and biharmonic
quadratic-form estimates from Section 3 of Vladimir Lotoreichik,
*Improved inequalities between Dirichlet and Neumann eigenvalues of the biharmonic operator*
(`arXiv:2305.18075v1`, Proc. Amer. Math. Soc. 2024).

## Main declarations

* Classical modes `Papers.arxiv_2305_18075.sinInnerFun`,
  `Papers.arxiv_2305_18075.cosInnerFun`, and their partial derivatives, Laplacians, and
  biharmonic eigenvalues.
* Sobolev embeddings `Papers.arxiv_2305_18075.sinMode` and
  `Papers.arxiv_2305_18075.cosMode` in `H²(Ω)` with weak second derivatives and `L²(Ω)`
  inner-product formulas.
* Single-mode and summed cross-term identities `Papers.arxiv_2305_18075.biharmonicBilin_sinMode`,
  `Papers.arxiv_2305_18075.biharmonicBilin_cosMode`, and
  `Papers.arxiv_2305_18075.biharmonicBilin_sinMode_sum` (Equation (3.5)), pure-mode identity
  `Papers.arxiv_2305_18075.biharmonicForm_sinMode_sum` (Equation (3.6)), linear independence
  `Papers.arxiv_2305_18075.linearIndependent_sinMode`, disjointness from `H²₀(Ω)`
  `Papers.arxiv_2305_18075.disjoint_wkp0Submodule_span_sinMode`, shared trace and quadratic-form
  lemmas (`Papers.arxiv_2305_18075.neg_trace_sum_ae_eq`,
  `Papers.arxiv_2305_18075.quadForm_add_le_of_cross`,
  `Papers.arxiv_2305_18075.norm_sum_sq_eq_sum_norm_sq`), and the trial-subspace construction
  `Papers.arxiv_2305_18075.exists_trialSubspace_add_dim` (Equation (3.2)).

## Source correspondence

* `arXiv:2305.18075v1` (`ineq_biLap_final.tex`):
  * Section 3, Equations (3.2)–(3.6):
    `Papers.arxiv_2305_18075.sinInnerFun`, `Papers.arxiv_2305_18075.sinMode`,
    `Papers.arxiv_2305_18075.biharmonicBilin_sinMode_sum`,
    `Papers.arxiv_2305_18075.biharmonicForm_sinMode_sum`,
    `Papers.arxiv_2305_18075.linearIndependent_sinMode`,
    `Papers.arxiv_2305_18075.disjoint_wkp0Submodule_span_sinMode`,
    `Papers.arxiv_2305_18075.exists_trialSubspace_add_dim`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_18075

open TauCeti TauCeti.PDE.Biharmonic
open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped RealInnerProductSpace Topology

/-! ### General Sine and Cosine Trial Modes (Section 3) -/

section SineCosineModes

variable {d : ℕ}

/-- Plane-wave sine function `x ↦ Real.sin ⟪ω, x⟫_ℝ` on `ℝ^d`. -/
def sinInnerFun (ω : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sin ⟪ω, x⟫_ℝ

/-- Plane-wave cosine function `x ↦ Real.cos ⟪ω, x⟫_ℝ` on `ℝ^d`. -/
def cosInnerFun (ω : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.cos ⟪ω, x⟫_ℝ

theorem sinInnerFun_def (ω x : EuclideanSpace ℝ (Fin d)) :
    sinInnerFun ω x = Real.sin ⟪ω, x⟫_ℝ := rfl

theorem cosInnerFun_def (ω x : EuclideanSpace ℝ (Fin d)) :
    cosInnerFun ω x = Real.cos ⟪ω, x⟫_ℝ := rfl

@[simp, grind =]
theorem sinInnerFun_apply (ω x : EuclideanSpace ℝ (Fin d)) :
    sinInnerFun ω x = Real.sin ⟪ω, x⟫_ℝ := rfl

@[simp, grind =]
theorem cosInnerFun_apply (ω x : EuclideanSpace ℝ (Fin d)) :
    cosInnerFun ω x = Real.cos ⟪ω, x⟫_ℝ := rfl

private theorem contDiff_inner_const_left (ω : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪ω, x⟫_ℝ) :=
  (innerSL ℝ ω).contDiff

/-- Smoothness (`C^∞`) of `sinInnerFun ω`. -/
theorem contDiff_sinInnerFun (ω : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (sinInnerFun ω) :=
  (contDiff_inner_const_left ω).sin

/-- Smoothness (`C^∞`) of `cosInnerFun ω`. -/
theorem contDiff_cosInnerFun (ω : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (cosInnerFun ω) :=
  (contDiff_inner_const_left ω).cos

private theorem partialDeriv_inner_const_left (j : Fin d) (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ ⟪ω, y⟫_ℝ) x = ω j := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪ω, y⟫_ℝ) = (innerSL ℝ ω : _ → ℝ) := by
    funext y; simp [innerSL_apply_apply]
  rw [heq, PaperLib.Analysis.PDE.partialDeriv_clm, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- First coordinate partial derivative of `sinInnerFun ω`. -/
theorem partialDeriv_sinInnerFun (j : Fin d) (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j (sinInnerFun ω) x = ω j * cosInnerFun ω x := by
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪ω, y⟫_ℝ) x :=
    (innerSL ℝ ω).differentiableAt
  rw [show sinInnerFun ω = fun y ↦ Real.sin ⟪ω, y⟫_ℝ from rfl,
    PaperLib.Analysis.PDE.partialDeriv_apply, fderiv_sin hd, smul_apply, smul_eq_mul,
    ← PaperLib.Analysis.PDE.partialDeriv_apply, partialDeriv_inner_const_left, mul_comm]
  rfl

/-- First coordinate partial derivative of `cosInnerFun ω`. -/
theorem partialDeriv_cosInnerFun (j : Fin d) (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j (cosInnerFun ω) x = -ω j * sinInnerFun ω x := by
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪ω, y⟫_ℝ) x :=
    (innerSL ℝ ω).differentiableAt
  rw [show cosInnerFun ω = fun y ↦ Real.cos ⟪ω, y⟫_ℝ from rfl,
    PaperLib.Analysis.PDE.partialDeriv_apply, fderiv_cos hd, smul_apply, smul_eq_mul,
    ← PaperLib.Analysis.PDE.partialDeriv_apply, partialDeriv_inner_const_left, sinInnerFun_apply]
  ring

/-- Second coordinate partial derivative of `sinInnerFun ω`. -/
theorem partialDeriv2_sinInnerFun (i j : Fin d) (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j (sinInnerFun ω)) x =
      -(ω i * ω j) * sinInnerFun ω x := by
  have hfun : PaperLib.Analysis.PDE.partialDeriv j (sinInnerFun ω) =
      fun y ↦ (ω j) • cosInnerFun ω y := by
    funext y
    rw [partialDeriv_sinInnerFun, smul_eq_mul]
  rw [hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul i (ω j)
    ((contDiff_cosInnerFun ω).differentiable (by simp) x), smul_eq_mul, partialDeriv_cosInnerFun]
  ring

/-- Second coordinate partial derivative of `cosInnerFun ω`. -/
theorem partialDeriv2_cosInnerFun (i j : Fin d) (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j (cosInnerFun ω)) x =
      -(ω i * ω j) * cosInnerFun ω x := by
  have hfun : PaperLib.Analysis.PDE.partialDeriv j (cosInnerFun ω) =
      fun y ↦ (-ω j) • sinInnerFun ω y := by
    funext y
    rw [partialDeriv_cosInnerFun, smul_eq_mul]
  rw [hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul i (-ω j)
    ((contDiff_sinInnerFun ω).differentiable (by simp) x), smul_eq_mul, partialDeriv_sinInnerFun]
  ring

/-- Laplacian of `sinInnerFun ω`: `Δ (sinInnerFun ω) x = -(‖ω‖ ^ 2) * sinInnerFun ω x`. -/
theorem laplacian_sinInnerFun (ω x : EuclideanSpace ℝ (Fin d)) :
    Δ (sinInnerFun ω) x = -(‖ω‖ ^ 2) * sinInnerFun ω x := by
  have hcd : ContDiffAt ℝ 2 (sinInnerFun ω) x :=
    ((contDiff_sinInnerFun ω).of_le (by simp)).contDiffAt
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hcd]
  simp_rw [partialDeriv2_sinInnerFun, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib,
    ← neg_mul]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- Laplacian of `cosInnerFun ω`: `Δ (cosInnerFun ω) x = -(‖ω‖ ^ 2) * cosInnerFun ω x`. -/
theorem laplacian_cosInnerFun (ω x : EuclideanSpace ℝ (Fin d)) :
    Δ (cosInnerFun ω) x = -(‖ω‖ ^ 2) * cosInnerFun ω x := by
  have hcd : ContDiffAt ℝ 2 (cosInnerFun ω) x :=
    ((contDiff_cosInnerFun ω).of_le (by simp)).contDiffAt
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hcd]
  simp_rw [partialDeriv2_cosInnerFun, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib,
    ← neg_mul]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

private theorem laplacian_const_mul_fun {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  have hcd : ContDiff ℝ 2 (fun y ↦ c * f y) := contDiff_const.mul hf
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt,
    PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ c * f y) =
      fun y ↦ c * PaperLib.Analysis.PDE.partialDeriv i f y := by
    funext y
    simpa only [smul_eq_mul] using
      PaperLib.Analysis.PDE.partialDeriv_const_smul i c (hf.differentiable (by simp) y)
  rw [h1]
  simpa only [smul_eq_mul] using PaperLib.Analysis.PDE.partialDeriv_const_smul i c
    ((contDiff_partialDeriv (m := 1) hf (by norm_num) i).differentiable (by simp) x)

/-- Biharmonic eigenvalue equation for `sinInnerFun ω`:
`Δ² (sinInnerFun ω) x = ‖ω‖ ^ 4 * sinInnerFun ω x`. -/
theorem biharmonic_sinInnerFun (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.biharmonic (sinInnerFun ω) x = ‖ω‖ ^ 4 * sinInnerFun ω x := by
  have hfun : Δ (sinInnerFun ω) = fun y ↦ (-(‖ω‖ ^ 2)) * sinInnerFun ω y :=
    funext (laplacian_sinInnerFun ω)
  rw [PaperLib.Analysis.PDE.biharmonic_apply, hfun,
    laplacian_const_mul_fun ((contDiff_sinInnerFun ω).of_le (by simp)) (-(‖ω‖ ^ 2)) x,
    laplacian_sinInnerFun]
  ring

/-- Biharmonic eigenvalue equation for `cosInnerFun ω`:
`Δ² (cosInnerFun ω) x = ‖ω‖ ^ 4 * cosInnerFun ω x`. -/
theorem biharmonic_cosInnerFun (ω x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.biharmonic (cosInnerFun ω) x = ‖ω‖ ^ 4 * cosInnerFun ω x := by
  have hfun : Δ (cosInnerFun ω) = fun y ↦ (-(‖ω‖ ^ 2)) * cosInnerFun ω y :=
    funext (laplacian_cosInnerFun ω)
  rw [PaperLib.Analysis.PDE.biharmonic_apply, hfun,
    laplacian_const_mul_fun ((contDiff_cosInnerFun ω).of_le (by simp)) (-(‖ω‖ ^ 2)) x,
    laplacian_cosInnerFun]
  ring

/-- The plane-wave sine mode `x ↦ sin ⟪ω, x⟫` embedded in `H²(Ω)` for bounded open `Ω`. -/
def sinMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : EuclideanSpace ℝ (Fin d)) : Wkp volume Ω 2 2 :=
  ofContDiff hb ((contDiff_sinInnerFun ω).of_le (by simp))

/-- The plane-wave cosine mode `x ↦ cos ⟪ω, x⟫` embedded in `H²(Ω)` for bounded open `Ω`. -/
def cosMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : EuclideanSpace ℝ (Fin d)) : Wkp volume Ω 2 2 :=
  ofContDiff hb ((contDiff_cosInnerFun ω).of_le (by simp))

theorem sinMode_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : EuclideanSpace ℝ (Fin d)) :
    sinMode hb ω = ofContDiff hb ((contDiff_sinInnerFun ω).of_le (by simp)) := rfl

theorem cosMode_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : EuclideanSpace ℝ (Fin d)) :
    cosMode hb ω = ofContDiff hb ((contDiff_cosInnerFun ω).of_le (by simp)) := rfl

/-- Almost everywhere on `Ω`, `Wkp.value 2 (sinMode hb ω)` equals `sin ⟪ω, x⟫`. -/
theorem value_sinMode_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : EuclideanSpace ℝ (Fin d)) :
    (Wkp.value 2 (sinMode hb ω) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] sinInnerFun ω :=
  value_ofContDiff_ae hb ((contDiff_sinInnerFun ω).of_le (by simp))

/-- Almost everywhere on `Ω`, `Wkp.value 2 (cosMode hb ω)` equals `cos ⟪ω, x⟫`. -/
theorem value_cosMode_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω : EuclideanSpace ℝ (Fin d)) :
    (Wkp.value 2 (cosMode hb ω) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] cosInnerFun ω :=
  value_ofContDiff_ae hb ((contDiff_cosInnerFun ω).of_le (by simp))

/-- Weak second partial derivatives of `sinMode hb ω` in `L²(Ω)`:
`∂_{ij} (sinMode hb ω) = -(ω i * ω j) • Wkp.value 2 (sinMode hb ω)`. -/
theorem partialDeriv2_sinMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) (ω : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 Ω i j (sinMode hb ω) = -(ω i * ω j) • Wkp.value 2 (sinMode hb ω) := by
  apply Lp.ext
  have hp2 := partialDeriv2_ofContDiff_ae hb ((contDiff_sinInnerFun ω).of_le (by simp)) i j
  rw [← sinMode_def] at hp2
  filter_upwards [hp2, Lp.coeFn_smul (-(ω i * ω j)) (Wkp.value 2 (sinMode hb ω)),
    value_sinMode_ae hb ω] with x hx hsmul hval
  rw [hx, partialDeriv2_sinInnerFun, hsmul, Pi.smul_apply, smul_eq_mul, hval]

/-- Weak second partial derivatives of `cosMode hb ω` in `L²(Ω)`:
`∂_{ij} (cosMode hb ω) = -(ω i * ω j) • Wkp.value 2 (cosMode hb ω)`. -/
theorem partialDeriv2_cosMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) (ω : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 Ω i j (cosMode hb ω) = -(ω i * ω j) • Wkp.value 2 (cosMode hb ω) := by
  apply Lp.ext
  have hp2 := partialDeriv2_ofContDiff_ae hb ((contDiff_cosInnerFun ω).of_le (by simp)) i j
  rw [← cosMode_def] at hp2
  filter_upwards [hp2, Lp.coeFn_smul (-(ω i * ω j)) (Wkp.value 2 (cosMode hb ω)),
    value_cosMode_ae hb ω] with x hx hsmul hval
  rw [hx, partialDeriv2_cosInnerFun, hsmul, Pi.smul_apply, smul_eq_mul, hval]

/-- The `L²(Ω)` inner product of two sine modes equals `∫_Ω sin ⟪ω₁, x⟫ * sin ⟪ω₂, x⟫ dx`. -/
theorem inner_value_sinMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪Wkp.value 2 (sinMode hb ω₁), Wkp.value 2 (sinMode hb ω₂)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Real.sin ⟪ω₁, x⟫_ℝ * Real.sin ⟪ω₂, x⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [value_sinMode_ae hb ω₁, value_sinMode_ae hb ω₂] with x h1 h2
  rw [h1, h2, sinInnerFun_apply, sinInnerFun_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

/-- Single-mode integration-by-parts identity for `sinMode hb ω` against `u ∈ H²₀(Ω)`. -/
theorem biharmonicBilin_sinMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    (ω : EuclideanSpace ℝ (Fin d)) :
    biharmonicBilin Ω u (sinMode hb ω) =
      ‖ω‖ ^ 4 * biharmonicL2Bilin Ω u (sinMode hb ω) := by
  have hsin4 : ContDiff ℝ 4 (sinInnerFun ω) :=
    (contDiff_sinInnerFun ω).of_le (by simp : (4 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hibp := biharmonicBilin_of_mem_wkp0Submodule_ofContDiff hb hu hsin4
  have hmode : ofContDiff hb (hsin4.of_le (by norm_num)) = sinMode hb ω := rfl
  rw [hmode] at hibp
  rw [hibp, biharmonicL2Bilin_apply, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [value_sinMode_ae hb ω] with x hx
  rw [biharmonic_sinInnerFun, hx, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]
  ring

/-- Single-mode integration-by-parts identity for `cosMode hb ω` against `u ∈ H²₀(Ω)`. -/
theorem biharmonicBilin_cosMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    (ω : EuclideanSpace ℝ (Fin d)) :
    biharmonicBilin Ω u (cosMode hb ω) =
      ‖ω‖ ^ 4 * biharmonicL2Bilin Ω u (cosMode hb ω) := by
  have hcos4 : ContDiff ℝ 4 (cosInnerFun ω) :=
    (contDiff_cosInnerFun ω).of_le (by simp : (4 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hibp := biharmonicBilin_of_mem_wkp0Submodule_ofContDiff hb hu hcos4
  have hmode : ofContDiff hb (hcos4.of_le (by norm_num)) = cosMode hb ω := rfl
  rw [hmode] at hibp
  rw [hibp, biharmonicL2Bilin_apply, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [value_cosMode_ae hb ω] with x hx
  rw [biharmonic_cosInnerFun, hx, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]
  ring

/-- **Cross-term identity** for sine trial modes: for `u ∈ H²₀(Ω)` and any
linear combination of sine modes with `‖ω l‖ ^ 4 = lam`,
`biharmonicBilin Ω u (∑ l, c l • sinMode hb (ω l)) = lam * biharmonicL2Bilin Ω u (∑ l, ...)`. -/
theorem biharmonicBilin_sinMode_sum {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    {lam : ℝ} {ω : Fin d → EuclideanSpace ℝ (Fin d)} (hω : ∀ l, ‖ω l‖ ^ 4 = lam)
    (c : Fin d → ℝ) :
    biharmonicBilin Ω u (∑ l : Fin d, c l • sinMode hb (ω l)) =
      lam * biharmonicL2Bilin Ω u (∑ l : Fin d, c l • sinMode hb (ω l)) := by
  simp only [map_sum, LinearMap.map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [biharmonicBilin_sinMode hb hu (ω l), hω l]
  ring

/-- Pythagorean identity for finite sums of pairwise orthogonal vectors in a real inner
product space. -/
theorem norm_sum_sq_eq_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → E)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℝ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · intro j hj hji
    exact hortho i hi j hj (Ne.symm hji)
  · intro hi_not
    exact (hi_not hi).elim

/-- **Pure-mode identity** for pairwise $L^2(\Omega)$-orthogonal sine modes:
`biharmonicForm Ω (∑ l, c l • sinMode hb (ω l)) =`
`lam * ‖Wkp.value 2 (∑ l, c l • sinMode hb (ω l))‖ ^ 2`. -/
theorem biharmonicForm_sinMode_sum {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} {ω : Fin d → EuclideanSpace ℝ (Fin d)} (hω : ∀ l, ‖ω l‖ ^ 4 = lam)
    (hortho : ∀ i j : Fin d, i ≠ j →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.sin ⟪ω i, x⟫_ℝ * Real.sin ⟪ω j, x⟫_ℝ = 0)
    (c : Fin d → ℝ) :
    biharmonicForm Ω (∑ l : Fin d, c l • sinMode hb (ω l)) =
      lam * ‖Wkp.value 2 (∑ l : Fin d, c l • sinMode hb (ω l))‖ ^ 2 := by
  have hortho_lp : ∀ i j : Fin d, i ≠ j →
      ⟪Wkp.value 2 (sinMode hb (ω i)), Wkp.value 2 (sinMode hb (ω j))⟫_ℝ = 0 := fun i j hij ↦ by
    rw [inner_value_sinMode hb]
    exact hortho i j hij
  have hval_sum : Wkp.value 2 (∑ l : Fin d, c l • sinMode hb (ω l)) =
      ∑ l : Fin d, c l • Wkp.value 2 (sinMode hb (ω l)) := by
    simp only [← Wkp.valueL_apply, map_sum, map_smul]
  have hp2_sum : ∀ i j : Fin d,
      partialDeriv2 Ω i j (∑ l : Fin d, c l • sinMode hb (ω l)) =
        ∑ l : Fin d, (-(c l * ω l i * ω l j)) • Wkp.value 2 (sinMode hb (ω l)) := fun i j ↦ by
    simp only [partialDeriv2_def, map_sum, map_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← partialDeriv2_def, partialDeriv2_sinMode, smul_smul]
    ring_nf
  have hnorm_p2 : ∀ i j : Fin d,
      ‖partialDeriv2 Ω i j (∑ l : Fin d, c l • sinMode hb (ω l))‖ ^ 2 =
        ∑ l : Fin d, (c l * ω l i * ω l j) ^ 2 * ‖Wkp.value 2 (sinMode hb (ω l))‖ ^ 2 := by
    intro i j
    rw [hp2_sum i j, norm_sum_sq_eq_sum_norm_sq Finset.univ]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    · intro l₁ _ l₂ _ hne
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hortho_lp l₁ l₂ hne]
      ring
  have hnorm_val : ‖Wkp.value 2 (∑ l : Fin d, c l • sinMode hb (ω l))‖ ^ 2 =
      ∑ l : Fin d, (c l) ^ 2 * ‖Wkp.value 2 (sinMode hb (ω l))‖ ^ 2 := by
    rw [hval_sum, norm_sum_sq_eq_sum_norm_sq Finset.univ]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · intro l₁ _ l₂ _ hne
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hortho_lp l₁ l₂ hne]
      ring
  rw [biharmonicForm_eq_sum_norm_sq]
  simp_rw [hnorm_p2]
  rw [hnorm_val, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow4 : ∑ i : Fin d, ∑ j : Fin d, (ω l i) ^ 2 * (ω l j) ^ 2 = lam := by
    rw [← hω l, show ‖ω l‖ ^ 4 = (‖ω l‖ ^ 2) ^ 2 by ring, EuclideanSpace.real_norm_sq_eq]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    ∑ i : Fin d, ∑ j : Fin d, (c l * ω l i * ω l j) ^ 2 * ‖Wkp.value 2 (sinMode hb (ω l))‖ ^ 2
      = (∑ i : Fin d, ∑ j : Fin d, (ω l i) ^ 2 * (ω l j) ^ 2) *
          ((c l) ^ 2 * ‖Wkp.value 2 (sinMode hb (ω l))‖ ^ 2) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = lam * ((c l) ^ 2 * ‖Wkp.value 2 (sinMode hb (ω l))‖ ^ 2) := by rw [hpow4]

/-- Pairwise $L^2(\Omega)$-orthogonal sine modes with `‖ω l‖ ^ 4 = lam > 0` are linearly
independent in `H²(Ω)` whenever `Ω` is nonempty, open, and bounded. -/
theorem linearIndependent_sinMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) {ω : Fin d → EuclideanSpace ℝ (Fin d)}
    (hω : ∀ l, ‖ω l‖ ^ 4 = lam)
    (hortho : ∀ i j : Fin d, i ≠ j →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.sin ⟪ω i, x⟫_ℝ * Real.sin ⟪ω j, x⟫_ℝ = 0) :
    LinearIndependent ℝ (fun l : Fin d ↦ sinMode hb (ω l)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l ↦ ?_
  have hval : Wkp.value 2 (∑ j : Fin d, c j • sinMode hb (ω j)) = 0 := by
    rw [hc, ← Wkp.valueL_apply, map_zero]
  have hval_sum : Wkp.value 2 (∑ j : Fin d, c j • sinMode hb (ω j)) =
      ∑ j : Fin d, c j • Wkp.value 2 (sinMode hb (ω j)) := by
    simp only [← Wkp.valueL_apply, map_sum, map_smul]
  rw [hval_sum] at hval
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ j : Fin d, c j * Real.sin ⟪ω j, x⟫_ℝ = 0 := by
    have hcoeff := Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ c j • Wkp.value 2 (sinMode hb (ω j))
    have hsmul := fun j : Fin d ↦ Lp.coeFn_smul (c j) (Wkp.value 2 (sinMode hb (ω j)))
    have hzero : (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
      Lp.coeFn_zero ℝ 2 _
    filter_upwards [hcoeff, ae_all_iff.mpr hsmul, ae_all_iff.mpr fun j ↦ value_sinMode_ae hb (ω j),
      hzero] with x hx1 hx2 hx3 hx0
    have heval : (∑ j : Fin d, c j • Wkp.value 2 (sinMode hb (ω j))) x = 0 := by
      rw [hval]
      exact hx0
    rw [hx1] at heval
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) heval
    rw [hx2 j, Pi.smul_apply, smul_eq_mul, hx3 j, sinInnerFun_apply]
  exact linearIndependent_sin_inner_of_orthogonal Ω.isOpen hne hb.measure_lt_top
    (fun j ↦ ne_zero_of_norm_pow_four_eq hlam (hω j)) hortho hae l

/-- Almost-everywhere weak Laplacian identity for linear combinations of modes satisfying
`-Δ v_k = μ v_k`. -/
theorem neg_trace_sum_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} [Fintype ι] (v : ι → Wkp volume Ω 2 2) (μ : ℝ)
    (hv : ∀ k, (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (Wkp.iteratedGradient 1 (v k) x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ -μ * Wkp.value 2 (v k) x)
    (c : ι → ℝ) :
    (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (Wkp.iteratedGradient 1 (∑ k : ι, c k • v k) x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ μ * Wkp.value 2 (∑ k : ι, c k • v k) x := by
  have hgrad_sum : Wkp.iteratedGradient 1 (∑ k : ι, c k • v k) =
      ∑ k : ι, c k • Wkp.iteratedGradient 1 (v k) := by
    simp only [← Wkp.iteratedGradientL_apply, map_sum, map_smul]
  have hval_sum : Wkp.value 2 (∑ k : ι, c k • v k) = ∑ k : ι, c k • Wkp.value 2 (v k) := by
    simp only [← Wkp.valueL_apply, map_sum, map_smul]
  have hgrad_coe := Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ c k • Wkp.iteratedGradient 1 (v k)
  have hgrad_smul := fun k : ι ↦ Lp.coeFn_smul (c k) (Wkp.iteratedGradient 1 (v k))
  have hval_coe := Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ c k • Wkp.value 2 (v k)
  have hval_smul := fun k : ι ↦ Lp.coeFn_smul (c k) (Wkp.value 2 (v k))
  filter_upwards [hgrad_coe, ae_all_iff.mpr hgrad_smul, ae_all_iff.mpr hv, hval_coe,
    ae_all_iff.mpr hval_smul] with x hg1 hg2 htr hv1 hv2
  rw [hgrad_sum, hg1, hval_sum, hv1, Finset.mul_sum]
  have hlin : (∑ k : ι, (c k • Wkp.iteratedGradient 1 (v k)) x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap =
      ∑ k : ι, ((c k • Wkp.iteratedGradient 1 (v k)) x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap := by
    ext y
    simp
  rw [hlin, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hclm_coe : (((c k • Wkp.iteratedGradient 1 (v k)) x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      c k • ((Wkp.iteratedGradient 1 (v k) x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [hg2 k, Pi.smul_apply]
    rfl
  rw [hclm_coe, map_smul, smul_eq_mul, htr k, hv2 k, Pi.smul_apply, smul_eq_mul]
  ring

/-- Disjointness of `H²₀(Ω)` and the span of sine modes with `‖ω l‖ ^ 4 = lam` for `1 ≤ d`. -/
theorem disjoint_wkp0Submodule_span_sinMode (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} {ω : Fin d → EuclideanSpace ℝ (Fin d)}
    (hω : ∀ l, ‖ω l‖ ^ 4 = lam) :
    Disjoint (wkp0Submodule volume Ω 2 2).toSubmodule
      (Submodule.span ℝ (Set.range (fun l : Fin d ↦ sinMode hb (ω l)))) := by
  rw [Submodule.disjoint_def]
  intro w hw0 hwspan
  rw [Submodule.mem_span_range_iff_exists_fun] at hwspan
  obtain ⟨c, rfl⟩ := hwspan
  have htr : ∀ l : Fin d,
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (Wkp.iteratedGradient 1 (sinMode hb (ω l)) x)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ -Real.sqrt lam * Wkp.value 2 (sinMode hb (ω l)) x := fun l ↦ by
    filter_upwards [trace_iteratedGradient_ofContDiff_ae_laplacian hb
      ((contDiff_sinInnerFun (ω l)).of_le (by simp)), value_sinMode_ae hb (ω l)] with x hx hv
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (Wkp.iteratedGradient 1 (sinMode hb (ω l)) x) = Δ (sinInnerFun (ω l)) x at hx
    rw [hx, laplacian_sinInnerFun, norm_sq_eq_sqrt_of_norm_pow_four_eq (hω l), hv]
  exact eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean hd hb (Real.sqrt lam) hw0
    (neg_trace_sum_ae_eq (fun l ↦ sinMode hb (ω l)) (Real.sqrt lam) htr c)

/-- Quadratic-form bound `biharmonicForm Ω (u + w) ≤ lam * ‖Wkp.value 2 (u + w)‖ ^ 2` from
cross-term proportionality. -/
theorem quadForm_add_le_of_cross {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u w : Wkp volume Ω 2 2) (lam : ℝ)
    (hu : biharmonicForm Ω u ≤ lam * ‖Wkp.value 2 u‖ ^ 2)
    (hcross : biharmonicBilin Ω u w = lam * biharmonicL2Bilin Ω u w)
    (hw : biharmonicForm Ω w = lam * ‖Wkp.value 2 w‖ ^ 2) :
    biharmonicForm Ω (u + w) ≤ lam * ‖Wkp.value 2 (u + w)‖ ^ 2 := by
  have hval_sq : ‖Wkp.value 2 (u + w)‖ ^ 2 =
      ‖Wkp.value 2 u‖ ^ 2 + 2 * ⟪Wkp.value 2 u, Wkp.value 2 w⟫_ℝ + ‖Wkp.value 2 w‖ ^ 2 := by
    rw [Wkp.value_add, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (Wkp.value 2 w) (Wkp.value 2 u)]
    ring
  rw [biharmonicL2Bilin_apply] at hcross
  rw [biharmonicForm_add, hval_sq, hcross, hw]
  linarith

/-- **General sine-mode trial-subspace construction**:
given `2 ≤ d`, nonempty bounded open `Ω`, `0 < lam`, and a finite-dimensional subspace
`L ≤ (wkp0Submodule volume Ω 2 2).toSubmodule` with `biharmonicForm Ω u ≤ lam * ‖Wkp.value 2 u‖ ^ 2`
on `L`, there exists a finite-dimensional subspace `M` of `Wkp volume Ω 2 2` with
`finrank ℝ M = finrank ℝ L + d` and `biharmonicForm Ω v ≤ lam * ‖Wkp.value 2 v‖ ^ 2` for all
`v ∈ M`. -/
theorem exists_trialSubspace_add_dim (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam)
    (L : Submodule ℝ (Wkp volume Ω 2 2))
    (hL_fin : Module.Finite ℝ L)
    (hL_le : L ≤ (wkp0Submodule volume Ω 2 2).toSubmodule)
    (hL_bound : ∀ u ∈ L, biharmonicForm Ω u ≤ lam * ‖Wkp.value 2 u‖ ^ 2) :
    ∃ M : Submodule ℝ (Wkp volume Ω 2 2),
      Module.Finite ℝ M ∧
      Module.finrank ℝ M = Module.finrank ℝ L + d ∧
      ∀ v ∈ M, biharmonicForm Ω v ≤ lam * ‖Wkp.value 2 v‖ ^ 2 := by
  obtain ⟨ω, hω_norm, hω_ortho⟩ := exists_orthogonal_sin_vectors hd hb.measure_lt_top hlam
  let V : Submodule ℝ (Wkp volume Ω 2 2) :=
    Submodule.span ℝ (Set.range fun l : Fin d ↦ sinMode hb (ω l))
  have hV_fin : Module.Finite ℝ V :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hV_rank : Module.finrank ℝ V = d := by
    have hli := linearIndependent_sinMode hb hne hlam hω_norm hω_ortho
    simpa [V] using finrank_span_eq_card hli
  have hdisj : Disjoint L V :=
    (disjoint_wkp0Submodule_span_sinMode (by omega) hb hω_norm).mono_left hL_le
  refine ⟨L ⊔ V, inferInstance, ?_, ?_⟩
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V
    rw [hdisj.eq_bot, finrank_bot, add_zero, hV_rank] at hsum
    exact hsum
  · intro v hv
    rw [Submodule.mem_sup] at hv
    obtain ⟨u, huL, w, hwV, rfl⟩ := hv
    have hw_range : w ∈ Submodule.span ℝ (Set.range fun l : Fin d ↦ sinMode hb (ω l)) := hwV
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_range
    obtain ⟨c, rfl⟩ := hw_range
    exact quadForm_add_le_of_cross u _ lam (hL_bound u huL)
      (biharmonicBilin_sinMode_sum hb (hL_le huL) hω_norm c)
      (biharmonicForm_sinMode_sum hb hω_norm hω_ortho c)

end SineCosineModes

end Papers.arxiv_2305_18075

end
