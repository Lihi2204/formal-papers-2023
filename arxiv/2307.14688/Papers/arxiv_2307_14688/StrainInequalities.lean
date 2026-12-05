module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Symmetric Strain Kinematics, Weighted Sobolev Norms, and Zero-Boundary Strain Inequalities

Pointwise Frobenius kinematics of the symmetric strain-rate tensor `Du = (1 / 2)(∇u + ∇uᵀ)`,
the second strain-rate invariant `D_{II}` of Glen's flow law, bounded strain-rate regularity in
`L^∞(Ω)`, viscosity-weighted `L²(Ω)` strain, divergence, and pressure norms, the exact
zero-boundary Korn--divergence identity `2 ‖Du‖² = ‖∇u‖² + ‖∇ · u‖²`, zero-boundary divergence
and strain inequalities on `H¹₀(Ω; ℝ^d)`, zero-mean divergence on finite-measure domains,
dimension-sharp weighted divergence bounds on `H¹(Ω; ℝ^d)`, and an explicit radial sharpness
witness on the unit ball, proved in Lean with standard axioms.

## Main declarations

* Pointwise strain kinematics: `Papers.«arxiv-2307.14688».strainColon`,
  `Papers.«arxiv-2307.14688».strainNormSq`, `Papers.«arxiv-2307.14688».strainFrobNorm`,
  `Papers.«arxiv-2307.14688».strainMatrix`, `Papers.«arxiv-2307.14688».secondStrainInvariant`,
  `Papers.«arxiv-2307.14688».ae_secondStrainInvariant_eq_half_trace_sq`.
* Bounded strain regularity: `Papers.«arxiv-2307.14688».HasBoundedStrain`,
  `Papers.«arxiv-2307.14688».hasBoundedStrain_iff_forall_entry`,
  `Papers.«arxiv-2307.14688».strainLInftyNorm`,
  `Papers.«arxiv-2307.14688».HasBoundedStrain.ae_strainFrobNorm_le`,
  `Papers.«arxiv-2307.14688».HasBoundedStrain.ae_strainNormSq_le`.
* Weighted `L²` functionals: `Papers.«arxiv-2307.14688».weightedStrainNormSq`,
  `Papers.«arxiv-2307.14688».weightedDivNormSq`, `Papers.«arxiv-2307.14688».invWeightedL2NormSq`,
  `Papers.«arxiv-2307.14688».sq_inner_sobolevDivL_le_weightedDivNormSq_mul_invWeightedL2NormSq`.
* Strain and divergence inequalities:
  `Papers.«arxiv-2307.14688».inner_w1pPartialDerivL_swap_w1p0`,
  `Papers.«arxiv-2307.14688».two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq`,
  `Papers.«arxiv-2307.14688».norm_sobolevDivH10L_le_norm_sobolevGradL`,
  `Papers.«arxiv-2307.14688».norm_div_le_norm_symmStrain`,
  `Papers.«arxiv-2307.14688».norm_symmStrain_le_norm_grad`,
  `Papers.«arxiv-2307.14688».norm_div_le_and_norm_symmStrain_le_norm_grad`,
  `Papers.«arxiv-2307.14688».norm_grad_sq_le_two_mul_norm_symmStrain_sq`,
  `Papers.«arxiv-2307.14688».eq_zero_of_sobolevGradL_eq_zero`,
  `Papers.«arxiv-2307.14688».eq_zero_of_sobolevSymmStrainL_eq_zero`,
  `Papers.«arxiv-2307.14688».sobolevDivH10L_mem_l2ZeroMeanSubmodule`,
  `Papers.«arxiv-2307.14688».inner_sobolevDivH10L_const`,
  `Papers.«arxiv-2307.14688».ae_sq_sobolevDivL_le_dim_mul_strainNormSq`,
  `Papers.«arxiv-2307.14688».weightedDivNormSq_le_dim_mul_weightedStrainNormSq`,
  `Papers.«arxiv-2307.14688».sqrt_weightedDivNormSq_le_sqrt_dim_mul_sqrt_weightedStrainNormSq`,
  `Papers.«arxiv-2307.14688».exists_h1_not_div_le_symmStrain`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 2.1, Remark 1 (lines 171--181): `secondStrainInvariant`, `strainMatrix`,
  `ae_secondStrainInvariant_eq_half_trace_sq`.
* Section 4, Assumption 1 (`\label{ass:strainrate}`, lines 343--349): `HasBoundedStrain`,
  `hasBoundedStrain_iff_forall_entry`, `strainLInftyNorm`,
  `HasBoundedStrain.ae_strainFrobNorm_le`, `HasBoundedStrain.ae_strainNormSq_le`.
* Section 4, Lemma 1 (`\label{lem:A}`, lines 352--363):
  * Part (i) (`\label{lem:A1}`): `norm_div_le_norm_symmStrain`, `norm_symmStrain_le_norm_grad`,
    `norm_div_le_and_norm_symmStrain_le_norm_grad`, derived from
    `two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq`.
  * Part (ii) (`\label{lem:A2}`): `ae_sq_sobolevDivL_le_dim_mul_strainNormSq`,
    `weightedDivNormSq_le_dim_mul_weightedStrainNormSq`,
    `sqrt_weightedDivNormSq_le_sqrt_dim_mul_sqrt_weightedStrainNormSq`.
  * Boundary-condition necessity and `√d`-sharpness: `exists_h1_not_div_le_symmStrain`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv
  Matrix NNReal TestFunction

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Pointwise Strain Kinematics and Second Strain-Rate Invariant -/

section StrainKinematics

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise Frobenius inner product `(Du : Dv)(x) = ∑ i, ∑ j, (Du)_{ij}(x) (Dv)_{ij}(x)` of the
symmetric strain-rate tensors of two vector Sobolev fields `u, v ∈ H¹(Ω; ℝ^d)`. -/
def strainColon (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x

theorem strainColon_def (u v : SobolevH1Vec Ω) :
    strainColon u v = fun x ↦
      ∑ i : Fin d, ∑ j : Fin d, sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x := by
  rfl

@[simp, grind =]
theorem strainColon_apply (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    strainColon u v x =
      ∑ i : Fin d, ∑ j : Fin d, sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x := by
  rfl

/-- Pointwise symmetry of the Frobenius strain contraction `Du : Dv = Dv : Du`. -/
theorem strainColon_comm (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    strainColon u v x = strainColon v u x := by
  simp only [strainColon_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The pointwise strain contraction `Du : Dv` is integrable on `Ω` for all `u, v ∈ H¹(Ω; ℝ^d)`. -/
theorem integrable_strainColon (u v : SobolevH1Vec Ω) :
    Integrable (strainColon u v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [strainColon_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (Lp.memLp (sobolevSymmStrainL u i j)).integrable_mul (Lp.memLp (sobolevSymmStrainL v i j))

/-- Integrating the pointwise Frobenius contraction `Du : Dv` over `Ω` yields the Hilbert inner
product of `sobolevSymmStrainL u` and `sobolevSymmStrainL v`. -/
theorem integral_strainColon_eq_inner (u v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u v x =
      ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ := by
  have hint (i j : Fin d) :
      Integrable (fun x ↦ sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (sobolevSymmStrainL u i j)).integrable_mul (Lp.memLp (sobolevSymmStrainL v i j))
  simp_rw [strainColon_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Real.inner_apply])

/-- Almost-everywhere left additivity of `strainColon` on `Ω`. -/
theorem ae_strainColon_add_left (u₁ u₂ v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon (u₁ + u₂) v x = strainColon u₁ v x + strainColon u₂ v x := by
  have hae : ∀ i j : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevSymmStrainL (u₁ + u₂) i j x =
        sobolevSymmStrainL u₁ i j x + sobolevSymmStrainL u₂ i j x := fun i j ↦ by
    rw [map_add, PiLp.add_apply, PiLp.add_apply]
    exact Lp.coeFn_add (sobolevSymmStrainL u₁ i j) (sobolevSymmStrainL u₂ i j)
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hae i)] with x hx
  simp only [strainColon_apply, hx, add_mul, Finset.sum_add_distrib]

/-- Almost-everywhere right additivity of `strainColon` on `Ω`. -/
theorem ae_strainColon_add_right (u v₁ v₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon u (v₁ + v₂) x = strainColon u v₁ x + strainColon u v₂ x := by
  filter_upwards [ae_strainColon_add_left v₁ v₂ u] with x hx
  rw [strainColon_comm, hx, strainColon_comm v₁ u, strainColon_comm v₂ u]

/-- Almost-everywhere left scalar homogeneity of `strainColon` on `Ω`. -/
theorem ae_strainColon_smul_left (c : ℝ) (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon (c • u) v x = c * strainColon u v x := by
  have hae : ∀ i j : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevSymmStrainL (c • u) i j x = c * sobolevSymmStrainL u i j x := fun i j ↦ by
    rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
    exact Lp.coeFn_smul c (sobolevSymmStrainL u i j)
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hae i)] with x hx
  simp only [strainColon_apply, hx, mul_assoc, Finset.mul_sum]

/-- Almost-everywhere right scalar homogeneity of `strainColon` on `Ω`. -/
theorem ae_strainColon_smul_right (c : ℝ) (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon u (c • v) x = c * strainColon u v x := by
  filter_upwards [ae_strainColon_smul_left c v u] with x hx
  rw [strainColon_comm, hx, strainColon_comm v u]

/-- Almost-everywhere vanishing of `strainColon 0 v` on `Ω`. -/
theorem ae_strainColon_zero_left (v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon 0 v x = 0 := by
  have hae : ∀ i j : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevSymmStrainL (0 : SobolevH1Vec Ω) i j x = 0 := fun i j ↦ by
    rw [map_zero, PiLp.zero_apply, PiLp.zero_apply]
    exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hae i)] with x hx
  simp only [strainColon_apply, hx, zero_mul, Finset.sum_const_zero]

/-- Almost-everywhere vanishing of `strainColon u 0` on `Ω`. -/
theorem ae_strainColon_zero_right (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon u 0 x = 0 := by
  filter_upwards [ae_strainColon_zero_left u] with x hx
  rw [strainColon_comm, hx]

/-- Almost-everywhere left subtraction linearity of `strainColon` on `Ω`. -/
theorem ae_strainColon_sub_left (u₁ u₂ v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon (u₁ - u₂) v x = strainColon u₁ v x - strainColon u₂ v x := by
  rw [sub_eq_add_neg]
  filter_upwards [ae_strainColon_add_left u₁ (-u₂) v,
    ae_strainColon_smul_left (-1) u₂ v] with x hadd hneg
  rw [hadd, ← neg_one_smul ℝ u₂, hneg]
  ring

/-- Almost-everywhere right subtraction linearity of `strainColon` on `Ω`. -/
theorem ae_strainColon_sub_right (u v₁ v₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainColon u (v₁ - v₂) x = strainColon u v₁ x - strainColon u v₂ x := by
  filter_upwards [ae_strainColon_sub_left v₁ v₂ u] with x hx
  rw [strainColon_comm, hx, strainColon_comm v₁ u, strainColon_comm v₂ u]

/-- Pointwise squared Frobenius norm `|Du(x)|² = ∑ i, ∑ j, (Du)_{ij}(x)²` of the symmetric
strain-rate tensor of `u ∈ H¹(Ω; ℝ^d)`. -/
def strainNormSq (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2

theorem strainNormSq_def (u : SobolevH1Vec Ω) :
    strainNormSq u = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2 := by
  rfl

@[simp, grind =]
theorem strainNormSq_apply (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    strainNormSq u x = ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2 := by
  rfl

/-- Pointwise identity `|Du(x)|² = (Du : Du)(x)`. -/
theorem strainNormSq_eq_strainColon_self (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    strainNormSq u x = strainColon u u x := by
  simp only [strainNormSq_apply, strainColon_apply, sq]

/-- Pointwise nonnegativity `0 ≤ |Du(x)|²`. -/
theorem strainNormSq_nonneg (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ strainNormSq u x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Almost everywhere on `Ω`, the zero velocity field has vanishing squared strain norm. -/
theorem ae_strainNormSq_zero :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainNormSq (0 : SobolevH1Vec Ω) x = 0 := by
  filter_upwards [ae_strainColon_zero_left (0 : SobolevH1Vec Ω)] with x hx
  rw [strainNormSq_eq_strainColon_self, hx]

/-- Pointwise Cauchy--Schwarz inequality `|(Du : Dv)(x)|² ≤ |Du(x)|² |Dv(x)|²` for symmetric
strain-rate tensors. -/
theorem sq_strainColon_le (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (strainColon u v x) ^ 2 ≤ strainNormSq u x * strainNormSq v x := by
  simp only [strainColon_apply, strainNormSq_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin d × Fin d ↦ sobolevSymmStrainL u p.1 p.2 x)
    (fun p : Fin d × Fin d ↦ sobolevSymmStrainL v p.1 p.2 x)

/-- Pointwise Cauchy--Schwarz inequality `|(Du : Dv)(x)| ≤ √(|Du(x)|²) √(|Dv(x)|²)`. -/
theorem abs_strainColon_le_sqrt (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    |strainColon u v x| ≤ Real.sqrt (strainNormSq u x) * Real.sqrt (strainNormSq v x) := by
  rw [← Real.sqrt_mul (strainNormSq_nonneg u x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_strainColon_le u v x)

/-- The squared Frobenius strain norm `x ↦ |Du(x)|²` is integrable on `Ω`. -/
theorem integrable_strainNormSq (u : SobolevH1Vec Ω) :
    Integrable (strainNormSq u)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have heq : strainNormSq u = strainColon u u := funext (strainNormSq_eq_strainColon_self u)
  rw [heq]
  exact integrable_strainColon u u

/-- The squared Frobenius strain norm `x ↦ |Du(x)|²` is almost-everywhere strongly measurable
on `Ω`. -/
theorem aestronglyMeasurable_strainNormSq (u : SobolevH1Vec Ω) :
    AEStronglyMeasurable (strainNormSq u)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_strainNormSq u).aestronglyMeasurable

/-- Integrating `|Du(x)|²` over `Ω` recovers the squared `L²` Frobenius norm of
`sobolevSymmStrainL u`. -/
theorem integral_strainNormSq_eq_norm_sq (u : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainNormSq u x =
      ‖sobolevSymmStrainL u‖ ^ 2 := by
  simp_rw [strainNormSq_eq_strainColon_self]
  rw [integral_strainColon_eq_inner, real_inner_self_eq_norm_sq]

/-- Pointwise Frobenius norm `|Du(x)| = √(|Du(x)|²)` of the symmetric strain-rate tensor of
`u ∈ H¹(Ω; ℝ^d)`. -/
def strainFrobNorm (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (strainNormSq u x)

theorem strainFrobNorm_def (u : SobolevH1Vec Ω) :
    strainFrobNorm u = fun x ↦ Real.sqrt (strainNormSq u x) := by
  rfl

@[simp, grind =]
theorem strainFrobNorm_apply (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    strainFrobNorm u x = Real.sqrt (strainNormSq u x) := by
  rfl

/-- Pointwise nonnegativity `0 ≤ |Du(x)|`. -/
theorem strainFrobNorm_nonneg (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ strainFrobNorm u x :=
  Real.sqrt_nonneg _

/-- Squaring `strainFrobNorm u x` recovers `strainNormSq u x`. -/
theorem sq_strainFrobNorm (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (strainFrobNorm u x) ^ 2 = strainNormSq u x :=
  Real.sq_sqrt (strainNormSq_nonneg u x)

/-- The Frobenius strain norm `x ↦ |Du(x)|` is almost-everywhere strongly measurable on `Ω`. -/
theorem aestronglyMeasurable_strainFrobNorm (u : SobolevH1Vec Ω) :
    AEStronglyMeasurable (strainFrobNorm u)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_strainNormSq u)

/-- Pointwise `d × d` matrix representative `(Du(x))_{ij}` of the symmetric strain-rate tensor of
`u ∈ H¹(Ω; ℝ^d)`. -/
def strainMatrix (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ sobolevSymmStrainL u i j x

theorem strainMatrix_def (u : SobolevH1Vec Ω) :
    strainMatrix u = fun x ↦ Matrix.of fun i j ↦ sobolevSymmStrainL u i j x := by
  rfl

@[simp, grind =]
theorem strainMatrix_apply (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    strainMatrix u x i j = sobolevSymmStrainL u i j x := by
  rfl

/-- The pointwise strain-rate matrix `strainMatrix u x` is symmetric. -/
theorem strainMatrix_transpose (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (strainMatrix u x)ᵀ = strainMatrix u x := by
  ext i j
  simp only [Matrix.transpose_apply, strainMatrix_apply]
  exact congrArg (fun f : Lp ℝ 2 _ ↦ f x) (sobolevSymmStrainL_symm u j i)

/-- The second invariant `D_{II}(u)(x) = (1 / 2) |Du(x)|²` of the symmetric strain-rate tensor
appearing in Glen's ice-flow law. -/
def secondStrainInvariant (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * strainNormSq u x

theorem secondStrainInvariant_def (u : SobolevH1Vec Ω) :
    secondStrainInvariant u = fun x ↦ (1 / 2 : ℝ) * strainNormSq u x := by
  rfl

@[simp, grind =]
theorem secondStrainInvariant_apply (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    secondStrainInvariant u x = (1 / 2 : ℝ) * strainNormSq u x := by
  rfl

/-- Pointwise nonnegativity `0 ≤ D_{II}(u)(x)` of the second strain-rate invariant. -/
theorem secondStrainInvariant_nonneg (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ secondStrainInvariant u x :=
  mul_nonneg (by positivity) (strainNormSq_nonneg u x)

/-- Pointwise trace identity `D_{II}(u)(x) = (1 / 2) Tr((Du(x))²)` for the symmetric strain-rate
matrix. -/
theorem secondStrainInvariant_eq_half_trace_sq
    (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    secondStrainInvariant u x = (1 / 2 : ℝ) * Matrix.trace ((strainMatrix u x) ^ 2) := by
  rw [secondStrainInvariant_apply, strainNormSq_apply, sq, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [strainMatrix_apply]
  rw [congrArg (fun f : Lp ℝ 2 _ ↦ f x) (sobolevSymmStrainL_symm u j i), sq]

/-- Almost-everywhere trace identity `D_{II}(u)(x) = (1 / 2) Tr((Du(x))²)` on `Ω`. -/
theorem ae_secondStrainInvariant_eq_half_trace_sq (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      secondStrainInvariant u x = (1 / 2 : ℝ) * Matrix.trace ((strainMatrix u x) ^ 2) :=
  Filter.Eventually.of_forall (secondStrainInvariant_eq_half_trace_sq u)

end StrainKinematics

/-! ### Section 2: Essential Boundedness of the Strain-Rate Tensor -/

section BoundedStrain

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Essential boundedness `Du ∈ L^∞(Ω)` of the symmetric strain-rate tensor of a velocity field
`u ∈ H¹(Ω; ℝ^d)`, formulated via `L^∞` membership of its Frobenius norm on `Ω`. -/
def HasBoundedStrain (u : SobolevH1Vec Ω) : Prop :=
  MemLp (strainFrobNorm u) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

theorem hasBoundedStrain_def :
    HasBoundedStrain (Ω := Ω) = fun u ↦
      MemLp (strainFrobNorm u) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rfl

@[simp, grind =]
theorem hasBoundedStrain_iff (u : SobolevH1Vec Ω) :
    HasBoundedStrain u ↔
      MemLp (strainFrobNorm u) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rfl

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha0 hs0]

private theorem memLp_top_finsetSum {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i ∈ s, MemLp (g i) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ ∑ i ∈ s, g i x) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (MemLp.zero (ε := ℝ) (p := ⊤)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by rw [Pi.zero_apply]; dsimp only; rw [Finset.sum_empty])
  | insert a s ha ih =>
    have ha_mem := hg a (Finset.mem_insert_self a s)
    have hs_mem := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (ha_mem.add hs_mem).ae_eq (Filter.Eventually.of_forall fun _ ↦ by
      rw [Pi.add_apply]; dsimp only; rw [Finset.sum_insert ha])

/-- The Frobenius strain norm lies in `L^∞(Ω)` if and only if every matrix entry `(Du)_{ij}` lies
in `L^∞(Ω)`. -/
theorem hasBoundedStrain_iff_forall_entry (u : SobolevH1Vec Ω) :
    HasBoundedStrain u ↔
      ∀ i j : Fin d,
        MemLp (sobolevSymmStrainL u i j) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [hasBoundedStrain_iff]
  refine ⟨fun hu i j ↦ ?_, fun h ↦ ?_⟩
  · refine hu.mono' (Lp.memLp (sobolevSymmStrainL u i j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, strainFrobNorm_apply]
    refine Real.sqrt_le_sqrt ?_
    rw [strainNormSq_apply]
    have hinner : (sobolevSymmStrainL u i j x) ^ 2 ≤
        ∑ k : Fin d, (sobolevSymmStrainL u i k x) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin d ↦ (sobolevSymmStrainL u i k x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hinner.trans <|
      Finset.single_le_sum (f := fun r : Fin d ↦ ∑ k : Fin d, (sobolevSymmStrainL u r k x) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · have hsum_mem :
        MemLp (fun x ↦ ∑ p : Fin d × Fin d, ‖sobolevSymmStrainL u p.1 p.2 x‖) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      memLp_top_finsetSum Finset.univ fun p _ ↦ (h p.1 p.2).norm
    refine hsum_mem.mono' (aestronglyMeasurable_strainFrobNorm u)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (strainFrobNorm_nonneg u x), strainFrobNorm_apply, strainNormSq_apply,
      ← Fintype.sum_prod_type']
    have hnonneg : 0 ≤ ∑ p : Fin d × Fin d, ‖sobolevSymmStrainL u p.1 p.2 x‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [← Real.sqrt_sq hnonneg]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (∑ p : Fin d × Fin d, (sobolevSymmStrainL u p.1 p.2 x) ^ 2) =
        ∑ p : Fin d × Fin d, ‖sobolevSymmStrainL u p.1 p.2 x‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ norm_nonneg _

/-- The zero velocity field has bounded strain rate on `Ω`. -/
theorem HasBoundedStrain.zero : HasBoundedStrain (0 : SobolevH1Vec Ω) := by
  rw [hasBoundedStrain_iff_forall_entry]
  intro i j
  rw [map_zero, PiLp.zero_apply, PiLp.zero_apply]
  exact MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 2 _).symm

/-- Bounded strain rate is closed under vector addition in `H¹(Ω; ℝ^d)`. -/
theorem HasBoundedStrain.add {u v : SobolevH1Vec Ω}
    (hu : HasBoundedStrain u) (hv : HasBoundedStrain v) :
    HasBoundedStrain (u + v) := by
  rw [hasBoundedStrain_iff_forall_entry] at hu hv ⊢
  intro i j
  rw [map_add, PiLp.add_apply, PiLp.add_apply]
  exact ((hu i j).add (hv i j)).ae_eq
    (Lp.coeFn_add (sobolevSymmStrainL u i j) (sobolevSymmStrainL v i j)).symm

/-- Bounded strain rate is closed under negation in `H¹(Ω; ℝ^d)`. -/
theorem HasBoundedStrain.neg {u : SobolevH1Vec Ω} (hu : HasBoundedStrain u) :
    HasBoundedStrain (-u) := by
  rw [hasBoundedStrain_iff_forall_entry] at hu ⊢
  intro i j
  rw [map_neg, PiLp.neg_apply, PiLp.neg_apply]
  exact (hu i j).neg.ae_eq (Lp.coeFn_neg (sobolevSymmStrainL u i j)).symm

/-- Bounded strain rate is closed under subtraction in `H¹(Ω; ℝ^d)`. -/
theorem HasBoundedStrain.sub {u v : SobolevH1Vec Ω}
    (hu : HasBoundedStrain u) (hv : HasBoundedStrain v) :
    HasBoundedStrain (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Bounded strain rate is closed under real scalar multiplication in `H¹(Ω; ℝ^d)`. -/
theorem HasBoundedStrain.smul {u : SobolevH1Vec Ω} (hu : HasBoundedStrain u) (c : ℝ) :
    HasBoundedStrain (c • u) := by
  rw [hasBoundedStrain_iff_forall_entry] at hu ⊢
  intro i j
  rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
  exact ((hu i j).const_smul c).ae_eq (Lp.coeFn_smul c (sobolevSymmStrainL u i j)).symm

/-- Essential supremum norm `‖Du‖_{L^∞(Ω)}` of the Frobenius strain-rate magnitude on `Ω`. -/
def strainLInftyNorm (u : SobolevH1Vec Ω) : ℝ :=
  (eLpNorm (strainFrobNorm u) ⊤
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal

theorem strainLInftyNorm_def (u : SobolevH1Vec Ω) :
    strainLInftyNorm u =
      (eLpNorm (strainFrobNorm u) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  rfl

/-- Nonnegativity `0 ≤ ‖Du‖_{L^∞(Ω)}`. -/
theorem strainLInftyNorm_nonneg (u : SobolevH1Vec Ω) : 0 ≤ strainLInftyNorm u :=
  ENNReal.toReal_nonneg

@[simp]
theorem strainLInftyNorm_zero : strainLInftyNorm (0 : SobolevH1Vec Ω) = 0 := by
  rw [strainLInftyNorm_def]
  have hae : strainFrobNorm (0 : SobolevH1Vec Ω) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    filter_upwards [ae_strainNormSq_zero (Ω := Ω)] with x hx
    rw [strainFrobNorm_apply, hx, Real.sqrt_zero, Pi.zero_apply]
  rw [eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]

/-- Finiteness of the extended `L^∞(Ω)` strain norm under `HasBoundedStrain u`. -/
theorem HasBoundedStrain.eLpNorm_lt_top {u : SobolevH1Vec Ω} (hu : HasBoundedStrain u) :
    eLpNorm (strainFrobNorm u) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) < ⊤ :=
  memLp_iff.mp ((hasBoundedStrain_iff u).mp hu)

/-- Almost everywhere on `Ω`, `|Du(x)| ≤ ‖Du‖_{L^∞(Ω)}` whenever `HasBoundedStrain u` holds. -/
theorem HasBoundedStrain.ae_strainFrobNorm_le {u : SobolevH1Vec Ω} (hu : HasBoundedStrain u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainFrobNorm u x ≤ strainLInftyNorm u := by
  have hle := ae_le_eLpNormEssSup (f := strainFrobNorm u)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  filter_upwards [hle] with x hx
  rw [strainLInftyNorm_def]
  have hnn : (‖strainFrobNorm u x‖ₑ).toReal = strainFrobNorm u x := by
    rw [Real.eNorm_eq_ofReal (strainFrobNorm_nonneg u x),
      ENNReal.toReal_ofReal (strainFrobNorm_nonneg u x)]
  rw [← hnn]
  exact ENNReal.toReal_mono hu.eLpNorm_lt_top.ne (hx.trans eLpNormEssSup_le_eLpNorm_top)

/-- Almost everywhere on `Ω`, `|Du(x)|² ≤ ‖Du‖_{L^∞(Ω)}²` whenever `HasBoundedStrain u` holds. -/
theorem HasBoundedStrain.ae_strainNormSq_le {u : SobolevH1Vec Ω} (hu : HasBoundedStrain u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      strainNormSq u x ≤ strainLInftyNorm u ^ 2 := by
  filter_upwards [hu.ae_strainFrobNorm_le] with x hx
  rw [← sq_strainFrobNorm]
  exact pow_le_pow_left₀ (strainFrobNorm_nonneg u x) hx 2

end BoundedStrain

/-! ### Section 3: Viscosity-Weighted `L²` Strain, Divergence, and Pressure Norms -/

section WeightedNorms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Squared viscosity-weighted strain norm `‖w^{1/2} Du‖² = ∫_Ω w(x) |Du(x)|² dx`. -/
def weightedStrainNormSq (w : EuclideanSpace ℝ (Fin d) → ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * strainNormSq u x

theorem weightedStrainNormSq_def (w : EuclideanSpace ℝ (Fin d) → ℝ) (u : SobolevH1Vec Ω) :
    weightedStrainNormSq w u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * strainNormSq u x := by
  rfl

/-- Squared viscosity-weighted divergence norm `‖w^{1/2} ∇ · u‖² = ∫_Ω w(x) (∇ · u(x))² dx`. -/
def weightedDivNormSq (w : EuclideanSpace ℝ (Fin d) → ℝ) (u : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * (sobolevDivL u x) ^ 2

theorem weightedDivNormSq_def (w : EuclideanSpace ℝ (Fin d) → ℝ) (u : SobolevH1Vec Ω) :
    weightedDivNormSq w u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * (sobolevDivL u x) ^ 2 := by
  rfl

/-- Squared inverse-viscosity-weighted pressure norm `‖w^{-1/2} q‖² = ∫_Ω w(x)⁻¹ q(x)² dx` on
`L²(Ω)`. -/
def invWeightedL2NormSq (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (w x)⁻¹ * (q x) ^ 2

theorem invWeightedL2NormSq_def (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    invWeightedL2NormSq w q =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (w x)⁻¹ * (q x) ^ 2 := by
  rfl

@[simp]
theorem weightedStrainNormSq_zero_right (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedStrainNormSq w (0 : SobolevH1Vec Ω) = 0 := by
  rw [weightedStrainNormSq_def]
  have hae : (fun x ↦ w x * strainNormSq (0 : SobolevH1Vec Ω) x) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_strainNormSq_zero (Ω := Ω)] with x hx
    rw [hx, mul_zero]
  rw [integral_congr_ae hae, integral_const, smul_zero]

@[simp]
theorem weightedDivNormSq_zero_right (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedDivNormSq w (0 : SobolevH1Vec Ω) = 0 := by
  rw [weightedDivNormSq_def, map_zero]
  let z : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := 0
  have hae : (fun x ↦ w x * (z x) ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero, mul_zero]
  rw [integral_congr_ae hae, integral_const, smul_zero]

@[simp]
theorem invWeightedL2NormSq_zero_right (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    invWeightedL2NormSq (Ω := Ω) w 0 = 0 := by
  rw [invWeightedL2NormSq_def]
  let z : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := 0
  have hae : (fun x ↦ (w x)⁻¹ * (z x) ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero, mul_zero]
  rw [integral_congr_ae hae, integral_const, smul_zero]

/-- Nonnegativity of `weightedStrainNormSq w u` for an almost-everywhere nonnegative weight `w`. -/
theorem weightedStrainNormSq_nonneg {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ w x)
    (u : SobolevH1Vec Ω) :
    0 ≤ weightedStrainNormSq w u := by
  rw [weightedStrainNormSq_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hw] with x hx
  exact mul_nonneg hx (strainNormSq_nonneg u x)

/-- Nonnegativity of `weightedDivNormSq w u` for an almost-everywhere nonnegative weight `w`. -/
theorem weightedDivNormSq_nonneg {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ w x)
    (u : SobolevH1Vec Ω) :
    0 ≤ weightedDivNormSq w u := by
  rw [weightedDivNormSq_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hw] with x hx
  exact mul_nonneg hx (sq_nonneg _)

/-- Nonnegativity of `invWeightedL2NormSq w q` for an almost-everywhere nonnegative weight `w`. -/
theorem invWeightedL2NormSq_nonneg {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ w x)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ invWeightedL2NormSq w q := by
  rw [invWeightedL2NormSq_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hw] with x hx
  exact mul_nonneg (inv_nonneg.mpr hx) (sq_nonneg _)

private theorem integrable_lp_sq
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ (q x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp q).integrable_sq

private theorem integral_lp_sq_eq_norm_sq
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q x) ^ 2 = ‖q‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq q]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Integrability of `x ↦ w x * strainNormSq u x` on `Ω` for any measurable, essentially bounded
weight `w`. -/
theorem integrable_mul_strainNormSq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u : SobolevH1Vec Ω) :
    Integrable (fun x ↦ w x * strainNormSq u x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_strainNormSq u).bdd_mul hw_meas hw_bd

/-- Integrability of `x ↦ w x * (sobolevDivL u x)²` on `Ω` for any measurable, essentially bounded
weight `w`. -/
theorem integrable_mul_sobolevDivL_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u : SobolevH1Vec Ω) :
    Integrable (fun x ↦ w x * (sobolevDivL u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_lp_sq (sobolevDivL u)).bdd_mul hw_meas hw_bd

/-- Integrability of `x ↦ (w x)⁻¹ * (q x)²` on `Ω` when `w` is measurable and bounded below almost
everywhere by `m > 0`. -/
theorem integrable_inv_mul_lp_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ (w x)⁻¹ * (q x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hinv_meas : AEStronglyMeasurable (fun x ↦ (w x)⁻¹)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hw_meas.aemeasurable.inv.aestronglyMeasurable
  refine (integrable_lp_sq q).bdd_mul (c := m⁻¹) hinv_meas ?_
  filter_upwards [hw_lo] with x hx
  have hw_pos : 0 < w x := hm.trans_le hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
  exact inv_anti₀ hm hx

/-- Lower sandwich bound `m ‖Du‖² ≤ ‖w^{1/2} Du‖²` when `0 ≤ m` and `m ≤ w ≤ M` almost everywhere
on `Ω`. -/
theorem mul_norm_symmStrain_sq_le_weightedStrainNormSq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m M : ℝ} (hm : 0 ≤ m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    (u : SobolevH1Vec Ω) :
    m * ‖sobolevSymmStrainL u‖ ^ 2 ≤ weightedStrainNormSq w u := by
  have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ max M 0 := by
    filter_upwards [hw_lo, hw_hi] with x hlo hhi
    rw [Real.norm_of_nonneg (hm.trans hlo)]
    exact hhi.trans (le_max_left M 0)
  rw [← integral_strainNormSq_eq_norm_sq, ← integral_const_mul, weightedStrainNormSq_def]
  refine integral_mono_ae ((integrable_strainNormSq u).const_mul m)
    (integrable_mul_strainNormSq hw_meas hbd u) ?_
  filter_upwards [hw_lo] with x hlo
  exact mul_le_mul_of_nonneg_right hlo (strainNormSq_nonneg u x)

/-- Upper sandwich bound `‖w^{1/2} Du‖² ≤ M ‖Du‖²` when `0 ≤ w ≤ M` almost everywhere on `Ω`. -/
theorem weightedStrainNormSq_le_mul_norm_symmStrain_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ w x)
    {M : ℝ} (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    (u : SobolevH1Vec Ω) :
    weightedStrainNormSq w u ≤ M * ‖sobolevSymmStrainL u‖ ^ 2 := by
  have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ max M 0 := by
    filter_upwards [hw_nonneg, hw_hi] with x hnn hhi
    rw [Real.norm_of_nonneg hnn]
    exact hhi.trans (le_max_left M 0)
  rw [← integral_strainNormSq_eq_norm_sq, ← integral_const_mul, weightedStrainNormSq_def]
  refine integral_mono_ae (integrable_mul_strainNormSq hw_meas hbd u)
    ((integrable_strainNormSq u).const_mul M) ?_
  filter_upwards [hw_hi] with x hhi
  exact mul_le_mul_of_nonneg_right hhi (strainNormSq_nonneg u x)

/-- Lower sandwich bound `m ‖∇ · u‖² ≤ ‖w^{1/2} ∇ · u‖²` when `0 ≤ m` and `m ≤ w ≤ M` almost
everywhere on `Ω`. -/
theorem mul_norm_div_sq_le_weightedDivNormSq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m M : ℝ} (hm : 0 ≤ m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    (u : SobolevH1Vec Ω) :
    m * ‖sobolevDivL u‖ ^ 2 ≤ weightedDivNormSq w u := by
  have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ max M 0 := by
    filter_upwards [hw_lo, hw_hi] with x hlo hhi
    rw [Real.norm_of_nonneg (hm.trans hlo)]
    exact hhi.trans (le_max_left M 0)
  rw [← integral_lp_sq_eq_norm_sq (sobolevDivL u), ← integral_const_mul, weightedDivNormSq_def]
  refine integral_mono_ae ((integrable_lp_sq (sobolevDivL u)).const_mul m)
    (integrable_mul_sobolevDivL_sq hw_meas hbd u) ?_
  filter_upwards [hw_lo] with x hlo
  exact mul_le_mul_of_nonneg_right hlo (sq_nonneg _)

/-- Upper sandwich bound `‖w^{1/2} ∇ · u‖² ≤ M ‖∇ · u‖²` when `0 ≤ w ≤ M` almost everywhere on
`Ω`. -/
theorem weightedDivNormSq_le_mul_norm_div_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ w x)
    {M : ℝ} (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    (u : SobolevH1Vec Ω) :
    weightedDivNormSq w u ≤ M * ‖sobolevDivL u‖ ^ 2 := by
  have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ max M 0 := by
    filter_upwards [hw_nonneg, hw_hi] with x hnn hhi
    rw [Real.norm_of_nonneg hnn]
    exact hhi.trans (le_max_left M 0)
  rw [← integral_lp_sq_eq_norm_sq (sobolevDivL u), ← integral_const_mul, weightedDivNormSq_def]
  refine integral_mono_ae (integrable_mul_sobolevDivL_sq hw_meas hbd u)
    ((integrable_lp_sq (sobolevDivL u)).const_mul M) ?_
  filter_upwards [hw_hi] with x hhi
  exact mul_le_mul_of_nonneg_right hhi (sq_nonneg _)

/-- Lower sandwich bound `M⁻¹ ‖q‖² ≤ ‖w^{-1/2} q‖²` when `0 < m` and `m ≤ w ≤ M` almost everywhere
on `Ω`. -/
theorem inv_mul_norm_sq_le_invWeightedL2NormSq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m M : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    M⁻¹ * ‖q‖ ^ 2 ≤ invWeightedL2NormSq w q := by
  rw [← integral_lp_sq_eq_norm_sq q, ← integral_const_mul, invWeightedL2NormSq_def]
  refine integral_mono_ae ((integrable_lp_sq q).const_mul M⁻¹)
    (integrable_inv_mul_lp_sq hw_meas hm hw_lo q) ?_
  filter_upwards [hw_lo, hw_hi] with x hlo hhi
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (hm.trans_le hlo) hhi) (sq_nonneg _)

/-- Upper sandwich bound `‖w^{-1/2} q‖² ≤ m⁻¹ ‖q‖²` when `0 < m` and `m ≤ w` almost everywhere on
`Ω`. -/
theorem invWeightedL2NormSq_le_inv_mul_norm_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    invWeightedL2NormSq w q ≤ m⁻¹ * ‖q‖ ^ 2 := by
  rw [← integral_lp_sq_eq_norm_sq q, ← integral_const_mul, invWeightedL2NormSq_def]
  refine integral_mono_ae (integrable_inv_mul_lp_sq hw_meas hm hw_lo q)
    ((integrable_lp_sq q).const_mul m⁻¹) ?_
  filter_upwards [hw_lo] with x hlo
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hlo) (sq_nonneg _)

/-- Weighted Cauchy--Schwarz inequality `(∇ · u, q)_Ω² ≤ ‖w^{1/2} ∇ · u‖² ‖w^{-1/2} q‖²` for any
measurable weight `w` satisfying `0 < m ≤ w ≤ M` almost everywhere on `Ω`. -/
theorem sq_inner_sobolevDivL_le_weightedDivNormSq_mul_invWeightedL2NormSq
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m M : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    (u : SobolevH1Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪sobolevDivL u, q⟫_ℝ ^ 2 ≤ weightedDivNormSq w u * invWeightedL2NormSq w q := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hbd : ∀ᵐ x ∂μ, ‖w x‖ ≤ max M 0 := by
    filter_upwards [hw_lo, hw_hi] with x hlo hhi
    rw [Real.norm_of_nonneg (hm.le.trans hlo)]
    exact hhi.trans (le_max_left M 0)
  have hsqrt_meas : AEStronglyMeasurable (fun x ↦ Real.sqrt (w x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hw_meas
  have hinv_sqrt_meas : AEStronglyMeasurable (fun x ↦ (Real.sqrt (w x))⁻¹) μ :=
    hsqrt_meas.aemeasurable.inv.aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun x ↦ Real.sqrt (w x) * sobolevDivL u x) μ :=
    hsqrt_meas.mul (Lp.memLp (sobolevDivL u)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun x ↦ (Real.sqrt (w x))⁻¹ * q x) μ :=
    hinv_sqrt_meas.mul (Lp.memLp q).aestronglyMeasurable
  have hf_sq_ae : (fun x ↦ ‖Real.sqrt (w x) * sobolevDivL u x‖ ^ 2) =ᵐ[μ]
      fun x ↦ w x * (sobolevDivL u x) ^ 2 := by
    filter_upwards [hw_lo] with x hlo
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hm.le.trans hlo)]
  have hg_sq_ae : (fun x ↦ ‖(Real.sqrt (w x))⁻¹ * q x‖ ^ 2) =ᵐ[μ]
      fun x ↦ (w x)⁻¹ * (q x) ^ 2 := by
    filter_upwards [hw_lo] with x hlo
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hm.le.trans hlo)]
  have hf_mem : MemLp (fun x ↦ Real.sqrt (w x) * sobolevDivL u x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hf_meas).2
      ((integrable_mul_sobolevDivL_sq hw_meas hbd u).congr hf_sq_ae.symm)
  have hg_mem : MemLp (fun x ↦ (Real.sqrt (w x))⁻¹ * q x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hg_meas).2
      ((integrable_inv_mul_lp_sq hw_meas hm hw_lo q).congr hg_sq_ae.symm)
  let F : Lp ℝ 2 μ := hf_mem.toLp _
  let G : Lp ℝ 2 μ := hg_mem.toLp _
  have hinner_eq : ⟪sobolevDivL u, q⟫_ℝ = ⟪F, G⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw_lo, hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hlo hF hG
    have hsqrt_ne : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos_of_pos (hm.trans_le hlo)).ne'
    rw [hF, hG, Real.inner_apply, Real.inner_apply]
    calc sobolevDivL u x * q x
        = (sobolevDivL u x * q x) * (Real.sqrt (w x) * (Real.sqrt (w x))⁻¹) := by
          rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
      _ = (Real.sqrt (w x) * sobolevDivL u x) * ((Real.sqrt (w x))⁻¹ * q x) := by ring
  have hF_sq : ‖F‖ ^ 2 = weightedDivNormSq w u := by
    rw [← Lp.integral_norm_sq_eq_norm_sq F, weightedDivNormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, hf_sq_ae] with x hF hsq
    rw [hF]
    exact hsq
  have hG_sq : ‖G‖ ^ 2 = invWeightedL2NormSq w q := by
    rw [← Lp.integral_norm_sq_eq_norm_sq G, invWeightedL2NormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp, hg_sq_ae] with x hG hsq
    rw [hG]
    exact hsq
  calc ⟪sobolevDivL u, q⟫_ℝ ^ 2
      = |⟪F, G⟫_ℝ| ^ 2 := by rw [hinner_eq, sq_abs]
    _ ≤ (‖F‖ * ‖G‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm F G) 2
    _ = ‖F‖ ^ 2 * ‖G‖ ^ 2 := mul_pow ‖F‖ ‖G‖ 2
    _ = weightedDivNormSq w u * invWeightedL2NormSq w q := by rw [hF_sq, hG_sq]

end WeightedNorms

/-! ### Section 4: Zero-Boundary Strain--Divergence Identities, Weighted Divergence Bound, and
Sharpness -/

section StrainInequalities

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem w1pPartialDerivL_ofTestFunctionₗ_ae (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
        (∂_{EuclideanSpace.single j (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  filter_upwards [w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume Ω 2 φ),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx1 hx2
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have hgrad : ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ej⟫_ℝ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ej := by
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L ej)
      (toDual_gradient (f := (φ : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, ← TestFunction.lineDerivOp_apply_eq_fderiv]

private theorem integral_lineDerivOp_mul_testFunction
    (α β : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (∂_{v} α : 𝓓(Ω, ℝ)) x * β x = -∫ x, α x * (∂_{v} β : 𝓓(Ω, ℝ)) x := by
  have hweak := (hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn v
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul α
  have h1 : ∀ x, lineDeriv ℝ (α : EuclideanSpace ℝ (Fin d) → ℝ) x v • β x =
      (∂_{v} α : 𝓓(Ω, ℝ)) x * β x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have h2 : ∀ x, α x • innerSL ℝ (∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x) v =
      α x * (∂_{v} β : 𝓓(Ω, ℝ)) x := fun x ↦ by
    rw [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, innerSL_apply_apply]
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L v)
      (toDual_gradient (f := (β : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    have hgrad : ⟪∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ =
        fderiv ℝ (β : EuclideanSpace ℝ (Fin d) → ℝ) x v := by
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    rw [hgrad]
  simpa only [h1, h2] using hibp

/-- Integration-by-parts swap identity `⟪∂_j w₁, ∂_i w₂⟫_{L²(Ω)} = ⟪∂_i w₁, ∂_j w₂⟫_{L²(Ω)}` for
zero-boundary Sobolev functions `w₁, w₂ ∈ W^{1,2}_0(Ω)` on an arbitrary open set `Ω ⊆ ℝ^d`. -/
theorem inner_w1pPartialDerivL_swap_w1p0 (i j : Fin d)
    (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    ⟪w1pPartialDerivL j (w₁ : TauCeti.W1p volume Ω 2),
        w1pPartialDerivL i (w₂ : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ⟪w1pPartialDerivL i (w₁ : TauCeti.W1p volume Ω 2),
        w1pPartialDerivL j (w₂ : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  have htest (φ ψ : 𝓓(Ω, ℝ)) :
      ⟪w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 φ),
          w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ),
          w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hinner_eq (a b : Fin d) :
        ⟪w1pPartialDerivL a (W1p.ofTestFunctionₗ volume Ω 2 φ),
            w1pPartialDerivL b (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
          ∫ x, (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x *
            (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x := by
      rw [L2.inner_def]
      have hcongr :
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            inner ℝ (w1pPartialDerivL a (W1p.ofTestFunctionₗ volume Ω 2 φ) x)
              (w1pPartialDerivL b (W1p.ofTestFunctionₗ volume Ω 2 ψ) x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x *
              (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x := by
        refine integral_congr_ae ?_
        filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae a φ,
          w1pPartialDerivL_ofTestFunctionₗ_ae b ψ] with x hx1 hx2
        rw [hx1, hx2, Real.inner_apply]
      rw [hcongr]
      simpa only [smul_eq_mul] using
        setIntegral_smul_eq_integral_smul (μ := volume)
          (w := fun x ↦ (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x)
          (∂_{EuclideanSpace.single a (1 : ℝ)} φ)
    rw [hinner_eq j i, hinner_eq i j]
    calc ∫ x, (∂_{ej} φ : 𝓓(Ω, ℝ)) x * (∂_{ei} ψ : 𝓓(Ω, ℝ)) x
        = -∫ x, φ x * (∂_{ej} (∂_{ei} ψ) : 𝓓(Ω, ℝ)) x :=
          integral_lineDerivOp_mul_testFunction φ (∂_{ei} ψ) ej
      _ = -∫ x, φ x * (∂_{ei} (∂_{ej} ψ) : 𝓓(Ω, ℝ)) x := by
          rw [TestFunction.lineDerivOp_comm ψ ej ei]
      _ = ∫ x, (∂_{ei} φ : 𝓓(Ω, ℝ)) x * (∂_{ej} ψ : 𝓓(Ω, ℝ)) x :=
          (integral_lineDerivOp_mul_testFunction φ (∂_{ej} ψ) ei).symm
  have hstep1 (ψ : 𝓓(Ω, ℝ)) :
      ⟪w1pPartialDerivL j (w₁ : TauCeti.W1p volume Ω 2),
          w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (w₁ : TauCeti.W1p volume Ω 2),
          w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
    let s₁ : Set (TauCeti.W1p volume Ω 2) := {u₁ |
      ⟪w1pPartialDerivL j u₁, w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
      ⟪w1pPartialDerivL i u₁, w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ}
    have hs₁ : IsClosed s₁ :=
      isClosed_eq
        (Continuous.inner (w1pPartialDerivL j).continuous continuous_const)
        (Continuous.inner (w1pPartialDerivL i).continuous continuous_const)
    exact w1p0Submodule_subset_of_isClosed hs₁ (fun φ ↦ htest φ ψ) w₁.2
  let s₂ : Set (TauCeti.W1p volume Ω 2) := {u₂ |
    ⟪w1pPartialDerivL j (w₁ : TauCeti.W1p volume Ω 2), w1pPartialDerivL i u₂⟫_ℝ =
    ⟪w1pPartialDerivL i (w₁ : TauCeti.W1p volume Ω 2), w1pPartialDerivL j u₂⟫_ℝ}
  have hs₂ : IsClosed s₂ :=
    isClosed_eq
      (Continuous.inner continuous_const (w1pPartialDerivL i).continuous)
      (Continuous.inner continuous_const (w1pPartialDerivL j).continuous)
  exact w1p0Submodule_subset_of_isClosed hs₂ hstep1 w₂.2

private theorem two_mul_sum_symm_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Fin d → Fin d → H) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) +
        ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, A j i⟫_ℝ := by
  have hterm (i j : Fin d) :
      2 * ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖A i j‖ ^ 2 + ⟪A i j, A j i⟫_ℝ + (1 / 2 : ℝ) * ‖A j i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real]
    ring
  have h1 : 2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) * ‖A i j‖ ^ 2 + ⟪A i j, A j i⟫_ℝ + (1 / 2 : ℝ) * ‖A j i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  have hswap : ∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 :=
    Finset.sum_comm
  rw [h1]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]
  ring

private theorem two_mul_sum_symm_sq_eq_of_swap {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Fin d → Fin d → H)
    (hswap : ∀ i j : Fin d, ⟪A i j, A j i⟫_ℝ = ⟪A i i, A j j⟫_ℝ) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) + ‖∑ i : Fin d, A i i‖ ^ 2 := by
  rw [two_mul_sum_symm_sq, ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hswap i j

private theorem two_mul_norm_sobolevSymmStrainL_sq_eq_of_swap (v : SobolevH1Vec Ω)
    (hswap : ∀ i j : Fin d,
      ⟪w1pPartialDerivL j (v i), w1pPartialDerivL i (v j)⟫_ℝ =
        ⟪w1pPartialDerivL i (v i), w1pPartialDerivL j (v j)⟫_ℝ) :
    2 * ‖sobolevSymmStrainL v‖ ^ 2 = ‖sobolevGradL v‖ ^ 2 + ‖sobolevDivL v‖ ^ 2 := by
  have hL : ‖sobolevSymmStrainL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ‖(1 / 2 : ℝ) • (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevSymmStrainL_apply]
  have hR : ‖sobolevGradL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialDerivL j (v i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevGradL_apply]
  rw [hL, hR, sobolevDivL_apply]
  exact two_mul_sum_symm_sq_eq_of_swap (fun i j ↦ w1pPartialDerivL j (v i)) hswap

/-- Exact zero-boundary Korn--divergence identity `2 ‖Du‖² = ‖∇u‖² + ‖∇ · u‖²` for every
`u ∈ H¹₀(Ω; ℝ^d)` on an arbitrary open set `Ω ⊆ ℝ^d`. -/
theorem two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq (u : SobolevH10Vec Ω) :
    2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 =
      ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 + ‖sobolevDivH10L u‖ ^ 2 := by
  rw [sobolevDivH10L_apply]
  refine two_mul_norm_sobolevSymmStrainL_sq_eq_of_swap (sobolevH10VecInclL u) fun i j ↦ ?_
  have hi := sobolevH10VecInclL_apply u i
  have hj := sobolevH10VecInclL_apply u j
  exact (congrArg₂ (inner ℝ) (congrArg (w1pPartialDerivL j) hi)
    (congrArg (w1pPartialDerivL i) hj)).trans
    ((inner_w1pPartialDerivL_swap_w1p0 i j (u i) (u j)).trans
      (congrArg₂ (inner ℝ) (congrArg (w1pPartialDerivL i) hi)
        (congrArg (w1pPartialDerivL j) hj)).symm)

/-- On `H¹₀(Ω; ℝ^d)`, the `L²` norm of the weak divergence is bounded by the `L²` Frobenius norm
of the weak Jacobian gradient: `‖∇ · u‖ ≤ ‖∇u‖`. -/
theorem norm_sobolevDivH10L_le_norm_sobolevGradL (u : SobolevH10Vec Ω) :
    ‖sobolevDivH10L u‖ ≤ ‖sobolevGradL (sobolevH10VecInclL u)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hid := two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq u
  have hsym := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sobolevSymmStrainL_le_norm_sobolevGradL (sobolevH10VecInclL u)) 2
  linarith

/-- On `H¹₀(Ω; ℝ^d)`, the `L²` norm of the weak divergence is bounded by the `L²` Frobenius norm
of the symmetric strain-rate tensor: `‖∇ · u‖ ≤ ‖Du‖`. -/
theorem norm_div_le_norm_symmStrain (u : SobolevH10Vec Ω) :
    ‖sobolevDivH10L u‖ ≤ ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hid := two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq u
  have hdiv := pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevDivH10L_le_norm_sobolevGradL u) 2
  linarith

/-- On `H¹₀(Ω; ℝ^d)`, the `L²` Frobenius norm of the symmetric strain-rate tensor is bounded by
that of the full weak Jacobian gradient: `‖Du‖ ≤ ‖∇u‖`. -/
theorem norm_symmStrain_le_norm_grad (u : SobolevH10Vec Ω) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ≤ ‖sobolevGradL (sobolevH10VecInclL u)‖ :=
  norm_sobolevSymmStrainL_le_norm_sobolevGradL (sobolevH10VecInclL u)

/-- Combined zero-boundary divergence--strain--gradient norm chain `‖∇ · u‖ ≤ ‖Du‖ ≤ ‖∇u‖` for
every `u ∈ H¹₀(Ω; ℝ^d)`. -/
theorem norm_div_le_and_norm_symmStrain_le_norm_grad (u : SobolevH10Vec Ω) :
    ‖sobolevDivH10L u‖ ≤ ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ∧
      ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ≤ ‖sobolevGradL (sobolevH10VecInclL u)‖ :=
  ⟨norm_div_le_norm_symmStrain u, norm_symmStrain_le_norm_grad u⟩

/-- Zero-boundary Korn first inequality `‖∇u‖² ≤ 2 ‖Du‖²` on `H¹₀(Ω; ℝ^d)` for any open set
`Ω ⊆ ℝ^d`. -/
theorem norm_grad_sq_le_two_mul_norm_symmStrain_sq (u : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 ≤
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 := by
  linarith [two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq u, sq_nonneg ‖sobolevDivH10L u‖]

/-- On a bounded open set `Ω ⊆ ℝ^d`, a zero-boundary field `u ∈ H¹₀(Ω; ℝ^d)` with vanishing weak
gradient vanishes identically. -/
theorem eq_zero_of_sobolevGradL_eq_zero
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : SobolevH10Vec Ω} (h : sobolevGradL (sobolevH10VecInclL u) = 0) :
    u = 0 := by
  obtain ⟨C, hC, hP⟩ := poincare_sobolevH10Vec hb
  have hle := hP u
  rw [h, norm_zero, zero_pow two_ne_zero] at hle
  have hsq : ‖u‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg ‖u‖)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- On a bounded open set `Ω ⊆ ℝ^d`, a zero-boundary field `u ∈ H¹₀(Ω; ℝ^d)` with vanishing
symmetric strain-rate tensor vanishes identically. -/
theorem eq_zero_of_sobolevSymmStrainL_eq_zero
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : SobolevH10Vec Ω} (h : sobolevSymmStrainL (sobolevH10VecInclL u) = 0) :
    u = 0 := by
  obtain ⟨C, hC, hP⟩ := poincare_sobolevH10Vec hb
  have hle := (hP u).trans (norm_grad_sq_le_two_mul_norm_symmStrain_sq u)
  rw [h, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  have hsq : ‖u‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg ‖u‖)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private theorem w1pPartialDerivL_mem_l2ZeroMeanSubmodule_of_w1p0
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (i : Fin d) (w : TauCeti.W1p0 volume Ω 2) :
    w1pPartialDerivL i (w : TauCeti.W1p volume Ω 2) ∈ l2ZeroMeanSubmodule Ω := by
  let s : Set (TauCeti.W1p volume Ω 2) :=
    (w1pPartialDerivL i) ⁻¹'
      (l2ZeroMeanSubmodule Ω :
        Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
  have hs : IsClosed s :=
    (isClosed_l2ZeroMeanSubmodule hfin).preimage (w1pPartialDerivL i).continuous
  refine w1p0Submodule_subset_of_isClosed hs (fun φ ↦ ?_) w.2
  simp only [s, Set.mem_preimage, SetLike.mem_coe,
    mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin]
  have hae := w1pPartialDerivL_ofTestFunctionₗ_ae i φ
  rw [integral_congr_ae hae]
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hset : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (∂_{ei} φ : 𝓓(Ω, ℝ)) x =
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ei • (1 : ℝ) := by
    have h1 := setIntegral_smul_eq_integral_smul (μ := volume)
      (w := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (∂_{ei} φ)
    simpa only [smul_eq_mul, mul_one, TestFunction.lineDerivOp_apply] using h1
  rw [hset, (hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := ei)
    (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φ]
  simp

/-- On an open domain `Ω ⊆ ℝ^d` of finite measure, every zero-boundary velocity field
`u ∈ H¹₀(Ω; ℝ^d)` has weak divergence in the zero-mean subspace `L²₀(Ω)`. -/
theorem sobolevDivH10L_mem_l2ZeroMeanSubmodule
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (u : SobolevH10Vec Ω) :
    sobolevDivH10L u ∈ l2ZeroMeanSubmodule Ω := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  refine Submodule.sum_mem (l2ZeroMeanSubmodule Ω) fun i _ ↦ ?_
  rw [sobolevH10VecInclL_apply]
  exact w1pPartialDerivL_mem_l2ZeroMeanSubmodule_of_w1p0 hfin i (u i)

private theorem inner_const_eq_zero_of_mem_l2ZeroMeanSubmodule
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp : p ∈ l2ZeroMeanSubmodule Ω) (c : ℝ) :
    ⟪p, Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c⟫_ℝ = 0 := by
  have hmem := (mem_l2ZeroMeanSubmodule_iff p).mp hp
  rw [L2.inner_def, ← mul_zero c, ← hmem.2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c] with x hx
  rw [hx, Function.const_apply, Real.inner_apply, mul_comm]

/-- On an open domain `Ω ⊆ ℝ^d` of finite measure, `sobolevDivH10L u` is `L²(Ω)`-orthogonal to
every constant pressure mode `c ∈ ℝ`. -/
theorem inner_sobolevDivH10L_const
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (u : SobolevH10Vec Ω) (c : ℝ) :
    ⟪sobolevDivH10L u,
        Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c⟫_ℝ = 0 := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
    simpa using measure_lt_top (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) Set.univ
  exact inner_const_eq_zero_of_mem_l2ZeroMeanSubmodule
    (sobolevDivH10L_mem_l2ZeroMeanSubmodule hfin u) c

/-- Pointwise almost-everywhere trace Cauchy--Schwarz bound `(∇ · u(x))² ≤ d |Du(x)|²` on `Ω` for
every `u ∈ H¹(Ω; ℝ^d)`. -/
theorem ae_sq_sobolevDivL_le_dim_mul_strainNormSq (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (sobolevDivL u x) ^ 2 ≤ (d : ℝ) * strainNormSq u x := by
  have hdiv_eq : sobolevDivL u = ∑ i : Fin d, sobolevSymmStrainL u i i := by
    rw [sobolevDivL_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (sobolevSymmStrainL_diag u i).symm
  rw [hdiv_eq]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin d ↦ sobolevSymmStrainL u i i)]
    with x hx
  rw [hx]
  have hcs : (∑ i : Fin d, sobolevSymmStrainL u i i x) ^ 2 ≤
      (d : ℝ) * ∑ i : Fin d, (sobolevSymmStrainL u i i x) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin d ↦ sobolevSymmStrainL u i i x)
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  rw [strainNormSq_apply]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.single_le_sum (f := fun j : Fin d ↦ (sobolevSymmStrainL u i j x) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Viscosity-weighted squared divergence bound `‖ν^{1/2} ∇ · u‖² ≤ d ‖ν^{1/2} Du‖²` for every
`u ∈ H¹(Ω; ℝ^d)` and every measurable, almost-everywhere nonnegative and bounded above weight `ν`.
-/
theorem weightedDivNormSq_le_dim_mul_weightedStrainNormSq
    {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν_meas : AEStronglyMeasurable ν
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hν_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ M)
    (u : SobolevH1Vec Ω) :
    weightedDivNormSq ν u ≤ (d : ℝ) * weightedStrainNormSq ν u := by
  obtain ⟨M, hM⟩ := hν_bdd
  have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ max M 0 := by
    filter_upwards [hν_nonneg, hM] with x hnn hhi
    rw [Real.norm_of_nonneg hnn]
    exact hhi.trans (le_max_left M 0)
  rw [weightedDivNormSq_def, weightedStrainNormSq_def, ← integral_const_mul]
  refine integral_mono_ae (integrable_mul_sobolevDivL_sq hν_meas hbd u)
    ((integrable_mul_strainNormSq hν_meas hbd u).const_mul (d : ℝ)) ?_
  filter_upwards [hν_nonneg, ae_sq_sobolevDivL_le_dim_mul_strainNormSq u] with x hnn hdiv
  calc ν x * (sobolevDivL u x) ^ 2
      ≤ ν x * ((d : ℝ) * strainNormSq u x) := mul_le_mul_of_nonneg_left hdiv hnn
    _ = (d : ℝ) * (ν x * strainNormSq u x) := by ring

/-- Viscosity-weighted divergence norm bound `‖ν^{1/2} ∇ · u‖ ≤ √d ‖ν^{1/2} Du‖` for every
`u ∈ H¹(Ω; ℝ^d)` and every measurable, almost-everywhere nonnegative and bounded above weight `ν`.
-/
theorem sqrt_weightedDivNormSq_le_sqrt_dim_mul_sqrt_weightedStrainNormSq
    {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν_meas : AEStronglyMeasurable ν
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hν_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ M)
    (u : SobolevH1Vec Ω) :
    Real.sqrt (weightedDivNormSq ν u) ≤
      Real.sqrt (d : ℝ) * Real.sqrt (weightedStrainNormSq ν u) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.sqrt_le_sqrt
    (weightedDivNormSq_le_dim_mul_weightedStrainNormSq hν_meas hν_nonneg hν_bdd u)

/-- In every spatial dimension `d ≥ 2`, the radial dilation field `x ↦ x` on the unit ball
`B(0, 1) ⊆ ℝ^d` defines an element `u ∈ H¹(B(0, 1); ℝ^d)` with bounded strain rate
`‖Du‖_{L^∞} = √d` satisfying `‖∇ · u‖² = d ‖Du‖²` and `‖Du‖ < ‖∇ · u‖`, showing simultaneously
that the homogeneous Dirichlet boundary hypothesis `u ∈ H¹₀(Ω; ℝ^d)` cannot be omitted from
`‖∇ · u‖ ≤ ‖Du‖` and that the dimensional factor `√d` on `H¹(Ω; ℝ^d)` is sharp. -/
theorem exists_h1_not_div_le_symmStrain (hd : 2 ≤ d) :
    ∃ u : SobolevH1Vec ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩,
      (∀ i : Fin d,
        W1p.value (u i) =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          fun x ↦ x i) ∧
      HasBoundedStrain u ∧
      strainLInftyNorm u = Real.sqrt (d : ℝ) ∧
      ‖sobolevDivL u‖ ^ 2 = (d : ℝ) * ‖sobolevSymmStrainL u‖ ^ 2 ∧
      ‖sobolevSymmStrainL u‖ < ‖sobolevDivL u‖ := by
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
  have hΩ₀_coe : (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := rfl
  have hcoord (i : Fin d) :
      ∃ v_i : TauCeti.W1p volume Ω₀ 2,
        W1p.value v_i =ᵐ[volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ x i) ∧
        W1p.gradient v_i =ᵐ[volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))]
          fun _ ↦ EuclideanSpace.single i (1 : ℝ) := by
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i (1 : ℝ))
    obtain ⟨v_i, hval, hgrad⟩ :=
      W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω₀) (p := 2)
        Metric.isBounded_ball ℓ
    refine ⟨v_i, ?_, ?_⟩
    · filter_upwards [hval] with x hx
      simpa only [ℓ, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
        one_mul, conj_trivial] using hx
    · filter_upwards [hgrad] with x hx
      simpa only [ℓ, LinearIsometryEquiv.symm_apply_apply] using hx
  choose v hv_val hv_grad using hcoord
  let u : SobolevH1Vec Ω₀ := WithLp.toLp 2 v
  have hpart_ae (i j : Fin d) :
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL j (u i) x = if i = j then (1 : ℝ) else 0 := by
    filter_upwards [w1pPartialDerivL_apply_ae j (u i), hv_grad i] with x hx1 hx2
    change w1pPartialDerivL j (v i) x = _
    rw [show w1pPartialDerivL j (v i) x =
        ⟪W1p.gradient (v i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ from hx1,
      hx2, EuclideanSpace.inner_single_left, conj_trivial, one_mul, PiLp.single_apply]
  have hsym_ae (i j : Fin d) :
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        sobolevSymmStrainL u i j x = if i = j then (1 : ℝ) else 0 := by
    rw [sobolevSymmStrainL_apply]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
        (w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j)),
      Lp.coeFn_add (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j)),
      hpart_ae i j, hpart_ae j i] with x hsmul hadd hij hji
    rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hij, hji, smul_eq_mul]
    by_cases h : i = j
    · subst h; norm_num
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  have hstrain_sq_ae :
      strainNormSq u =ᵐ[volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))]
        fun _ ↦ (d : ℝ) := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hsym_ae i)] with x hx
    rw [strainNormSq_apply]
    have hrow (i : Fin d) :
        (∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2) = 1 := by
      have h1 : (∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2) =
          ∑ j : Fin d, if i = j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hx i j]; split_ifs <;> norm_num
      rw [h1, Finset.sum_ite_eq Finset.univ i]
      simp
    simp_rw [hrow]
    simp
  have hfrob_ae :
      strainFrobNorm u =ᵐ[volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))]
        fun _ ↦ Real.sqrt (d : ℝ) := by
    filter_upwards [hstrain_sq_ae] with x hx
    rw [strainFrobNorm_apply, hx]
  have hB_pos : 0 < volume (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hΩ₀_coe]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hB_lt_top : volume (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
    rw [hΩ₀_coe]
    exact Metric.isBounded_ball.measure_lt_top
  have hB_real_pos : 0 < (volume (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
  have hμ_ne_zero : volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro h0
    have : volume (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      simpa using congrArg (fun μ : Measure _ ↦ μ Set.univ) h0
    exact hB_pos.ne' this
  have hbsd : HasBoundedStrain u := by
    rw [hasBoundedStrain_iff]
    exact (memLp_top_const (Real.sqrt (d : ℝ))).ae_eq hfrob_ae.symm
  have hlinf : strainLInftyNorm u = Real.sqrt (d : ℝ) := by
    rw [strainLInftyNorm_def, eLpNorm_congr_ae hfrob_ae,
      eLpNorm_const (Real.sqrt (d : ℝ)) ENNReal.top_ne_zero hμ_ne_zero]
    simp [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hdiv_ae :
      (sobolevDivL u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))]
        fun _ ↦ (d : ℝ) := by
    rw [sobolevDivL_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin d ↦ w1pPartialDerivL i (u i)),
      ae_all_iff.2 fun i : Fin d ↦ hpart_ae i i] with x hsum hdiag
    rw [hsum]
    have h1 : (∑ i : Fin d, w1pPartialDerivL i (u i) x) = ∑ _i : Fin d, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by simpa using hdiag i
    rw [h1]
    simp
  have hsym_norm_sq :
      ‖sobolevSymmStrainL u‖ ^ 2 =
        (d : ℝ) * (volume (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [← integral_strainNormSq_eq_norm_sq u, integral_congr_ae hstrain_sq_ae,
      setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hdiv_norm_sq :
      ‖sobolevDivL u‖ ^ 2 =
        (d : ℝ) ^ 2 * (volume (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevDivL u)]
    have hae : (fun x ↦ ‖sobolevDivL u x‖ ^ 2) =ᵐ[
        volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (d : ℝ) ^ 2 := by
      filter_upwards [hdiv_ae] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hratio : ‖sobolevDivL u‖ ^ 2 = (d : ℝ) * ‖sobolevSymmStrainL u‖ ^ 2 := by
    rw [hdiv_norm_sq, hsym_norm_sq]
    ring
  have hd_gt_one : (1 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hsym_pos : 0 < ‖sobolevSymmStrainL u‖ ^ 2 := by
    rw [hsym_norm_sq]
    positivity
  have hlt : ‖sobolevSymmStrainL u‖ < ‖sobolevDivL u‖ := by
    by_contra hnot
    push Not at hnot
    have hle_sq : ‖sobolevDivL u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnot 2
    nlinarith
  exact ⟨u, hv_val, hbsd, hlinf, hratio, hlt⟩

end StrainInequalities

end Papers.arxiv_2307_14688
