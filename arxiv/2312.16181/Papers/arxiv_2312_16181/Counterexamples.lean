module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "On generalized Li-Yau inequalities", arXiv:2312.16181,
https://arxiv.org/abs/2312.16181. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2312.16181/README.md. -/

public import Papers.arxiv_2312_16181.HeatDerivatives

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Counterexamples to Un-Repaired Claims in Theorem 2.2

This module constructs explicit Gaussian-initial-data counterexamples on `EuclideanSpace ℝ (Fin n)`
for the two un-repaired assertions in Theorem 2.2 of `arXiv:2312.16181v1`:

1. `counterexample_paper_rhs_dim_one`: at dimension `n = 1` with `k₁ = 1, k₂ = 0, k₃ = 0, k₄ = -1`,
   `x = 0`, `t = 1`, and shifted heat-kernel initial data `g(y) = K_{1/20}(y - √6 e₀)`, the
   left-hand side equals `-263700 / 194481`, strictly smaller than the paper's literal right-hand
   side `-5 / 4`.
2. `counterexample_paper_coeff_cond_dim_three`: at dimension `n = 3` with
   `k₁ = 3, k₂ = 0, k₃ = 0, k₄ = -1` (satisfying `k₁ ≥ -n k₄` with equality), `x = 0`, `t = 1`,
   and shifted heat-kernel initial data `g(y) = K₁(y - (10, 10, 10))`, the left-hand side equals
   `-5349 / 8`, strictly smaller than the paper's right-hand side `-231 / 4`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_16181

open MeasureTheory
open scoped Convolution InnerProductSpace ContDiff

/-! ## Semigroup Evaluation for Shifted Heat-Kernel Initial Data -/

/-- A shifted heat kernel `y ↦ K_s(y - y₀)` (`s > 0`) satisfies all standing assumptions of the
heat equation representation formula: continuity, global boundedness, nonnegativity, and
non-vanishing. -/
theorem shifted_heatKernel_admissible {n : ℕ} {s : ℝ} (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y ↦ TauCeti.heatKernel s (y - y₀)) ∧
      (∃ M, ∀ y, |TauCeti.heatKernel s (y - y₀)| ≤ M) ∧
      (∀ y, 0 ≤ TauCeti.heatKernel s (y - y₀)) ∧
      (∃ y₁, TauCeti.heatKernel s (y₁ - y₀) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
      (continuous_id.sub continuous_const)
  · refine ⟨(4 * Real.pi * s) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2),
      fun y ↦ ?_⟩
    rw [abs_of_pos (TauCeti.heatKernel_pos hs _)]
    exact TauCeti.heatKernel_le hs _
  · exact fun y ↦ (TauCeti.heatKernel_pos hs _).le
  · exact ⟨y₀, (TauCeti.heatKernel_pos hs _).ne'⟩

/-- Evaluating the heat representation formula on shifted heat-kernel initial data
`g(y) = K_s(y - y₀)` yields `K_{t + s}(x - y₀)` by the Chapman–Kolmogorov semigroup identity. -/
theorem heatRep_shifted_heatKernel {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y₀ x : EuclideanSpace ℝ (Fin n)) :
    heatRep (fun y ↦ TauCeti.heatKernel s (y - y₀)) x t =
      TauCeti.heatKernel (t + s) (x - y₀) := by
  rw [heatRep_apply, ← TauCeti.heatKernel_convolution_heatKernel ht hs]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_right_comm]

/-! ## Spatial Partial Derivatives of Shifted Heat Kernels -/

private theorem contDiff_partialDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (partialDeriv i f) := by
  rw [partialDeriv_def]
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private theorem partialDeriv_comp_sub_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ z : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f (z - y₀)) (i : Fin n) :
    partialDeriv i (fun w ↦ f (w - y₀)) z = partialDeriv i f (z - y₀) := by
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - y₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
    (hasFDerivAt_id z).sub_const y₀
  have hcomp : HasFDerivAt (fun w ↦ f (w - y₀))
      ((fderiv ℝ f (z - y₀)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z :=
    hf.hasFDerivAt.comp z hsub
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_id, partialDeriv_apply]

private theorem partialDeriv_two_comp_sub_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (y₀ z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    partialDeriv j (partialDeriv i (fun w ↦ f (w - y₀))) z =
      partialDeriv j (partialDeriv i f) (z - y₀) := by
  have h1 : partialDeriv i (fun w ↦ f (w - y₀)) = fun w ↦ partialDeriv i f (w - y₀) := by
    ext w
    exact partialDeriv_comp_sub_const ((hf.differentiable (by decide)) (w - y₀)) i
  rw [h1]
  exact partialDeriv_comp_sub_const
    (((contDiff_partialDeriv hf i).differentiable (by decide)) (z - y₀)) j

private theorem partialDeriv_four_comp_sub_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (y₀ z : EuclideanSpace ℝ (Fin n)) (i j k l : Fin n) :
    partialDeriv l (partialDeriv k (partialDeriv j (partialDeriv i (fun w ↦ f (w - y₀))))) z =
      partialDeriv l (partialDeriv k (partialDeriv j (partialDeriv i f))) (z - y₀) := by
  have h2 : partialDeriv j (partialDeriv i (fun w ↦ f (w - y₀))) =
      fun w ↦ partialDeriv j (partialDeriv i f) (w - y₀) := by
    ext w
    exact partialDeriv_two_comp_sub_const hf y₀ w i j
  rw [h2]
  exact partialDeriv_two_comp_sub_const
    (contDiff_partialDeriv (contDiff_partialDeriv hf i) j) y₀ z k l

private theorem hasFDerivAt_coord {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem proj_single {n : ℕ} (i j : Fin n) :
    EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  simp [PiLp.proj_apply]

private theorem hasFDerivAt_coord_sq {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i ^ 2)
      (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have hmul := (hasFDerivAt_coord i z).mul (hasFDerivAt_coord i z)
  convert hmul using 1
  · ext w
    simp only [Pi.mul_apply]
    ring
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

private theorem hasFDerivAt_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin n) → ℝ)
      ((-(1 / (2 * r)) * TauCeti.heatKernel r z) • innerSL ℝ z) z := by
  have hfn : (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun w ↦ (4 * Real.pi * r) ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * r)) := by
    ext w
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  rw [hfn]
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2)
      (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z :=
    (hasFDerivAt_id z).norm_sq
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -‖w‖ ^ 2 / (4 * r))
      ((-(1 / (2 * r))) • innerSL ℝ z) z := by
    have h1 := (hnorm.neg).mul_const (4 * r)⁻¹
    convert h1 using 1
    · ext w
      simp only [Pi.neg_apply]
      ring
    · ext v
      simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
      field_simp [hr.ne']
      ring
  have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / (4 * r)))
      (Real.exp (-‖z‖ ^ 2 / (4 * r)) • ((-(1 / (2 * r))) • innerSL ℝ z)) z :=
    harg.exp
  convert hexp.const_mul ((4 * Real.pi * r) ^ (-(n : ℝ) / 2)) using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem partialDeriv_mul_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    {P : EuclideanSpace ℝ (Fin n) → ℝ}
    {P' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hP : HasFDerivAt P P' z) (k : Fin n) :
    partialDeriv k (fun w ↦ P w * TauCeti.heatKernel r w) z =
      (P' (EuclideanSpace.single k 1) - P z * (z.ofLp k / (2 * r))) *
        TauCeti.heatKernel r z := by
  have hprod : HasFDerivAt (fun w ↦ P w * TauCeti.heatKernel r w)
      (P z • ((-(1 / (2 * r)) * TauCeti.heatKernel r z) • innerSL ℝ z) +
        TauCeti.heatKernel r z • P') z :=
    hP.mul (hasFDerivAt_heatKernel hr z)
  rw [partialDeriv_apply, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hinner : ⟪z, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = z.ofLp k := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hinner]
  ring

private theorem partialDeriv_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (TauCeti.heatKernel r) z =
      -(z.ofLp i / (2 * r)) * TauCeti.heatKernel r z := by
  have h1 : (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun w ↦ (1 : ℝ) * TauCeti.heatKernel r w := by
    ext w
    ring
  rw [h1, partialDeriv_mul_heatKernel hr (hasFDerivAt_const (1 : ℝ) z) i]
  simp

private theorem partialDeriv_two_diag_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (TauCeti.heatKernel r)) z =
      (-1 / (2 * r) + z.ofLp i ^ 2 / (4 * r ^ 2)) * TauCeti.heatKernel r z := by
  have h1 : partialDeriv i (TauCeti.heatKernel r) =
      fun w ↦ -(w.ofLp i * (2 * r)⁻¹) * TauCeti.heatKernel r w := by
    ext w
    rw [partialDeriv_heatKernel hr i w]
    ring
  have hP : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -(w.ofLp i * (2 * r)⁻¹))
      (-((2 * r)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    ((hasFDerivAt_coord i z).mul_const (2 * r)⁻¹).neg
  rw [h1, partialDeriv_mul_heatKernel hr hP i]
  simp only [neg_apply, smul_apply, smul_eq_mul, proj_single, ↓reduceIte]
  field_simp [hr.ne']
  ring

private theorem partialDeriv_two_offdiag_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    {i j : Fin n} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i (TauCeti.heatKernel r)) z =
      (z.ofLp i * z.ofLp j / (4 * r ^ 2)) * TauCeti.heatKernel r z := by
  have h1 : partialDeriv i (TauCeti.heatKernel r) =
      fun w ↦ -(w.ofLp i * (2 * r)⁻¹) * TauCeti.heatKernel r w := by
    ext w
    rw [partialDeriv_heatKernel hr i w]
    ring
  have hP : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -(w.ofLp i * (2 * r)⁻¹))
      (-((2 * r)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    ((hasFDerivAt_coord i z).mul_const (2 * r)⁻¹).neg
  rw [h1, partialDeriv_mul_heatKernel hr hP j]
  simp only [neg_apply, smul_apply, smul_eq_mul, proj_single, hij, ↓reduceIte]
  field_simp [hr.ne']
  ring

private theorem partialDeriv_three_diag_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (TauCeti.heatKernel r))) z =
      (z.ofLp i * (6 * r - z.ofLp i ^ 2) / (8 * r ^ 3)) * TauCeti.heatKernel r z := by
  have h2 : partialDeriv i (partialDeriv i (TauCeti.heatKernel r)) =
      fun w ↦ (-1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹) * TauCeti.heatKernel r w := by
    ext w
    rw [partialDeriv_two_diag_heatKernel hr i w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ -1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹)
      ((4 * r ^ 2)⁻¹ • (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    ((hasFDerivAt_coord_sq i z).mul_const (4 * r ^ 2)⁻¹).const_add (-1 / (2 * r))
  rw [h2, partialDeriv_mul_heatKernel hr hP i]
  simp only [smul_apply, smul_eq_mul, proj_single, ↓reduceIte]
  field_simp [hr.ne']
  ring

private theorem partialDeriv_four_diag_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i (TauCeti.heatKernel r)))) z =
      ((12 * r ^ 2 - 12 * r * z.ofLp i ^ 2 + z.ofLp i ^ 4) / (16 * r ^ 4)) *
        TauCeti.heatKernel r z := by
  have h3 : partialDeriv i (partialDeriv i (partialDeriv i (TauCeti.heatKernel r))) =
      fun w ↦ (w.ofLp i * (6 * r - w.ofLp i ^ 2) * (8 * r ^ 3)⁻¹) * TauCeti.heatKernel r w := by
    ext w
    rw [partialDeriv_three_diag_heatKernel hr i w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i * (6 * r - w.ofLp i ^ 2) * (8 * r ^ 3)⁻¹)
      ((8 * r ^ 3)⁻¹ • ((6 * r - 3 * z.ofLp i ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i)) z := by
    have hmul := (hasFDerivAt_coord i z).mul ((hasFDerivAt_coord_sq i z).const_sub (6 * r))
    convert hmul.mul_const (8 * r ^ 3)⁻¹ using 2
    ext v
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  rw [h3, partialDeriv_mul_heatKernel hr hP i]
  simp only [smul_apply, smul_eq_mul, proj_single, ↓reduceIte]
  field_simp [hr.ne']
  ring

private theorem partialDeriv_three_iij_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    {i j : Fin n} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i (partialDeriv i (TauCeti.heatKernel r))) z =
      ((-1 / (2 * r) + z.ofLp i ^ 2 / (4 * r ^ 2)) * (-(z.ofLp j / (2 * r)))) *
        TauCeti.heatKernel r z := by
  have h2 : partialDeriv i (partialDeriv i (TauCeti.heatKernel r)) =
      fun w ↦ (-1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹) * TauCeti.heatKernel r w := by
    ext w
    rw [partialDeriv_two_diag_heatKernel hr i w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ -1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹)
      ((4 * r ^ 2)⁻¹ • (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    ((hasFDerivAt_coord_sq i z).mul_const (4 * r ^ 2)⁻¹).const_add (-1 / (2 * r))
  rw [h2, partialDeriv_mul_heatKernel hr hP j]
  simp only [smul_apply, smul_eq_mul, proj_single, hij, ↓reduceIte]
  field_simp [hr.ne']
  ring

private theorem partialDeriv_four_iijj_heatKernel {n : ℕ} {r : ℝ} (hr : 0 < r)
    {i j : Fin n} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i (TauCeti.heatKernel r)))) z =
      (((z.ofLp i ^ 2 - 2 * r) * (z.ofLp j ^ 2 - 2 * r)) / (16 * r ^ 4)) *
        TauCeti.heatKernel r z := by
  have h3 : partialDeriv j (partialDeriv i (partialDeriv i (TauCeti.heatKernel r))) =
      fun w ↦
        ((-1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹) * (-(w.ofLp j * (2 * r)⁻¹))) *
          TauCeti.heatKernel r w := by
    ext w
    rw [partialDeriv_three_iij_heatKernel hr hij w]
    ring
  have hP1 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ -1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹)
      ((4 * r ^ 2)⁻¹ • (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    ((hasFDerivAt_coord_sq i z).mul_const (4 * r ^ 2)⁻¹).const_add (-1 / (2 * r))
  have hP2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -(w.ofLp j * (2 * r)⁻¹))
      (-((2 * r)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j)) z :=
    ((hasFDerivAt_coord j z).mul_const (2 * r)⁻¹).neg
  have hP12 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦
        (-1 / (2 * r) + w.ofLp i ^ 2 * (4 * r ^ 2)⁻¹) * -(w.ofLp j * (2 * r)⁻¹))
      ((-1 / (2 * r) + z.ofLp i ^ 2 * (4 * r ^ 2)⁻¹) •
          (-((2 * r)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j)) +
        (-(z.ofLp j * (2 * r)⁻¹)) •
          ((4 * r ^ 2)⁻¹ • (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i))) z :=
    hP1.mul hP2
  rw [h3, partialDeriv_mul_heatKernel hr hP12 j]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, proj_single, hij, ↓reduceIte]
  field_simp [hr.ne']
  ring

/-! ## Counterexample 1: Literal Right-Hand Side at Dimension `n = 1` -/

/-- Counterexample showing that the literal right-hand side of Theorem 2.2 in `arXiv:2312.16181v1`
fails already in dimension `n = 1`: for `k₁ = 1, k₂ = 0, k₃ = 0, k₄ = -1`, `x = 0`, `t = 1`, and
initial datum `g(y) = K_{1/20}(y - √6 e₀)`, the left-hand side equals `-263700 / 194481` while the
paper's literal right-hand side evaluates to `-5 / 4`. -/
theorem counterexample_paper_rhs_dim_one :
    -(1 / (1 : ℝ)) < (0 : ℝ) + 0 ∧
      -(1 : ℝ) * (-1) ≤ 1 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 0 ∧
      ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ,
        Continuous g ∧
        (∃ M, ∀ y, |g y| ≤ M) ∧
        (∀ y, 0 ≤ g y) ∧
        (∃ y₀, g y₀ ≠ 0) ∧
        (∑ i : Fin 1,
            partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
              (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) +
          (1 : ℝ) * (∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i,
            partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
              (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) +
          (0 : ℝ) * (gradNormSq (fun z ↦ heatRep g z 1) 0 / heatRep g 0 1 ^ 2) ^ 2 +
          (0 : ℝ) * (coordLaplacian (fun z ↦ heatRep g z 1) 0 / heatRep g 0 1) ^ 2 +
          (-1 : ℝ) * (∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i,
            partialDeriv j (partialDeriv i (fun z ↦ heatRep g z 1)) 0 /
              heatRep g 0 1) ^ 2 <
        (3 * (1 : ℝ) + 1 + (1 : ℝ) ^ 2 * 0 -
          (1 : ℝ) * (3 + ((1 : ℝ) - 1) * 1 + (1 : ℝ) * 0) ^ 2 /
            (1 + (1 : ℝ) * (0 + 0))) * (1 / (4 * (1 : ℝ) ^ 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.sqrt 6)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ TauCeti.heatKernel (1 / 20) (y - y₀)
  obtain ⟨hg_cont, hg_bdd, hg_nonneg, hg_ne⟩ :=
    shifted_heatKernel_admissible (s := 1 / 20) (by norm_num) y₀
  refine ⟨g, hg_cont, hg_bdd, hg_nonneg, hg_ne, ?_⟩
  have hu_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ heatRep g z 1) =
      fun z ↦ TauCeti.heatKernel (21 / 20) (z - y₀) := by
    ext z
    rw [heatRep_shifted_heatKernel (by norm_num) (by norm_num) y₀ z]
    norm_num
  have hu0 : heatRep g 0 1 = TauCeti.heatKernel (21 / 20) ((0 : EuclideanSpace ℝ (Fin 1)) - y₀) :=
    congr_fun hu_eq 0
  have hr : (0 : ℝ) < 21 / 20 := by norm_num
  have hK_ne : TauCeti.heatKernel (21 / 20) ((0 : EuclideanSpace ℝ (Fin 1)) - y₀) ≠ 0 :=
    (TauCeti.heatKernel_pos hr _).ne'
  have hw0 : ((0 : EuclideanSpace ℝ (Fin 1)) - y₀).ofLp 0 = -Real.sqrt 6 := by
    simp [y₀]
  have hw2 : ((0 : EuclideanSpace ℝ (Fin 1)) - y₀).ofLp 0 ^ 2 = 6 := by
    rw [hw0, neg_sq, Real.sq_sqrt (by norm_num)]
  have hw4 : ((0 : EuclideanSpace ℝ (Fin 1)) - y₀).ofLp 0 ^ 4 = 36 := by
    calc ((0 : EuclideanSpace ℝ (Fin 1)) - y₀).ofLp 0 ^ 4
        = (((0 : EuclideanSpace ℝ (Fin 1)) - y₀).ofLp 0 ^ 2) ^ 2 := by ring
      _ = 6 ^ 2 := by rw [hw2]
      _ = 36 := by norm_num
  have hdiag :
      (∑ i : Fin 1,
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) = -263700 / 194481 := by
    rw [Fin.sum_univ_one, hu_eq, hu0]
    rw [partialDeriv_four_comp_sub_const (TauCeti.contDiff_heatKernel (21 / 20)) y₀ 0 0 0 0 0,
      partialDeriv_four_diag_heatKernel hr 0 ((0 : EuclideanSpace ℝ (Fin 1)) - y₀),
      mul_div_cancel_right₀ _ hK_ne, hw2, hw4]
    norm_num
  have hoff1 :
      (∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) = 0 := by
    simp
  have hoff2 :
      (∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z 1)) 0 /
          heatRep g 0 1) = 0 := by
    simp
  rw [hdiag, hoff1, hoff2]
  norm_num

/-! ## Counterexample 2: Coefficient Condition `k₁ ≥ -n k₄` at Dimension `n = 3` -/

/-- Counterexample showing that the coefficient condition `k₁ ≥ -n k₄` in Theorem 2.2 of
`arXiv:2312.16181v1` is insufficient in dimension `n = 3`: for `k₁ = 3, k₂ = 0, k₃ = 0, k₄ = -1`,
`x = 0`, `t = 1`, and initial datum `g(y) = K₁(y - (10, 10, 10))`, the left-hand side equals
`-5349 / 8`, strictly smaller than the paper's right-hand side `-231 / 4`. -/
theorem counterexample_paper_coeff_cond_dim_three :
    -(1 / (3 : ℝ)) < (0 : ℝ) + 0 ∧
      -(3 : ℝ) * (-1) ≤ 3 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 0 ∧
      ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        Continuous g ∧
        (∃ M, ∀ y, |g y| ≤ M) ∧
        (∀ y, 0 ≤ g y) ∧
        (∃ y₀, g y₀ ≠ 0) ∧
        (∑ i : Fin 3,
            partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
              (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) +
          (3 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
              (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) +
          (0 : ℝ) * (gradNormSq (fun z ↦ heatRep g z 1) 0 / heatRep g 0 1 ^ 2) ^ 2 +
          (0 : ℝ) * (coordLaplacian (fun z ↦ heatRep g z 1) 0 / heatRep g 0 1) ^ 2 +
          (-1 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            partialDeriv j (partialDeriv i (fun z ↦ heatRep g z 1)) 0 /
              heatRep g 0 1) ^ 2 <
        (3 * (3 : ℝ) + 3 + (3 : ℝ) ^ 2 * 0 -
          (3 : ℝ) * (3 + ((3 : ℝ) - 1) * 3 + (3 : ℝ) * 0) ^ 2 /
            (1 + (3 : ℝ) * (0 + 0))) * (1 / (4 * (1 : ℝ) ^ 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (10 : ℝ))
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ TauCeti.heatKernel 1 (y - y₀)
  obtain ⟨hg_cont, hg_bdd, hg_nonneg, hg_ne⟩ :=
    shifted_heatKernel_admissible (s := 1) (by norm_num) y₀
  refine ⟨g, hg_cont, hg_bdd, hg_nonneg, hg_ne, ?_⟩
  have hu_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ heatRep g z 1) =
      fun z ↦ TauCeti.heatKernel 2 (z - y₀) := by
    ext z
    rw [heatRep_shifted_heatKernel (by norm_num) (by norm_num) y₀ z]
    norm_num
  have hu0 : heatRep g 0 1 = TauCeti.heatKernel 2 ((0 : EuclideanSpace ℝ (Fin 3)) - y₀) :=
    congr_fun hu_eq 0
  have hr : (0 : ℝ) < 2 := by norm_num
  have hK_ne : TauCeti.heatKernel 2 ((0 : EuclideanSpace ℝ (Fin 3)) - y₀) ≠ 0 :=
    (TauCeti.heatKernel_pos hr _).ne'
  have hwi (i : Fin 3) : ((0 : EuclideanSpace ℝ (Fin 3)) - y₀).ofLp i = -10 := by
    simp [y₀]
  have hdiag :
      (∑ i : Fin 3,
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) = 22944 / 256 := by
    have hterm (i : Fin 3) :
        partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1 = 7648 / 256 := by
      rw [hu_eq, hu0]
      rw [partialDeriv_four_comp_sub_const (TauCeti.contDiff_heatKernel 2) y₀ 0 i i i i,
        partialDeriv_four_diag_heatKernel hr i ((0 : EuclideanSpace ℝ (Fin 3)) - y₀),
        mul_div_cancel_right₀ _ hK_ne, hwi i]
      norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hoff4 :
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) = 55296 / 256 := by
    have hterm (i : Fin 3) (j : Fin 3) (hj : j ∈ Finset.univ.erase i) :
        partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
          (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1 = 9216 / 256 := by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [hu_eq, hu0]
      rw [partialDeriv_four_comp_sub_const (TauCeti.contDiff_heatKernel 2) y₀ 0 i i j j,
        partialDeriv_four_iijj_heatKernel hr hij ((0 : EuclideanSpace ℝ (Fin 3)) - y₀),
        mul_div_cancel_right₀ _ hK_ne, hwi i, hwi j]
      norm_num
    have hinner (i : Fin 3) :
        (∑ j ∈ Finset.univ.erase i,
          partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
            (fun z ↦ heatRep g z 1)))) 0 / heatRep g 0 1) = 2 * (9216 / 256) := by
      rw [Finset.sum_congr rfl (hterm i), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hoff2 :
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z 1)) 0 /
          heatRep g 0 1) = 600 / 16 := by
    have hterm (i : Fin 3) (j : Fin 3) (hj : j ∈ Finset.univ.erase i) :
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z 1)) 0 /
          heatRep g 0 1 = 100 / 16 := by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [hu_eq, hu0]
      rw [partialDeriv_two_comp_sub_const (TauCeti.contDiff_heatKernel 2) y₀ 0 i j,
        partialDeriv_two_offdiag_heatKernel hr hij ((0 : EuclideanSpace ℝ (Fin 3)) - y₀),
        mul_div_cancel_right₀ _ hK_ne, hwi i, hwi j]
      norm_num
    have hinner (i : Fin 3) :
        (∑ j ∈ Finset.univ.erase i,
          partialDeriv j (partialDeriv i (fun z ↦ heatRep g z 1)) 0 /
            heatRep g 0 1) = 2 * (100 / 16) := by
      rw [Finset.sum_congr rfl (hterm i), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hdiag, hoff4, hoff2]
  norm_num

end Papers.arxiv_2312_16181
